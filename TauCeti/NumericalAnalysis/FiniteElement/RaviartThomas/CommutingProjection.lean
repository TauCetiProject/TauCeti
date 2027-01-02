/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Field
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Space
import TauCeti.Analysis.Normed.Operator.ObliqueProjection
import TauCeti.LinearAlgebra.Submodule.Relation.Projective
import TauCeti.NumericalAnalysis.FiniteElement.HDivConformity

/-!
# Correction of commuting approximations in the Raviart–Thomas spaces

A bounded approximation into a discrete space need not fix that space. Invert its
restriction on the discrete space to obtain a projection. For a commuting pair of
approximations, the two inverses must also respect the divergence.

Here the discrete divergence is recorded by its graph in the product of the ambient
L² spaces, using the formal polynomial divergence on each cell. Preservation of this
graph by the approximations suffices for the correction. For *any* input pair the
corrected output lies in the graph if and only if the original output does. This
transfers commutation on fields with a weak divergence without requiring divergence
to be defined on all of L².

For a continuous lift of a broken pressure, the commuting relation gives a discrete
lift. Normalizing it in the graph norm yields an explicit inf-sup bound in cell integrals.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Theorem 23.12, p. 296 (bounded commuting projections).
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 51.10, p. 387 (lifting for the discrete inf-sup condition).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "μ" => volume.restrict (M.domainOpens : Set E)
local notation "V" => Lp E 2 μ
local notation "W" => Lp ℝ 2 μ

/-- The global Raviart–Thomas space realized as a subspace of L². -/
def rtFamiliesL2 (k : ℕ) : Submodule ℝ V :=
  (M.rtFamilies k).map M.brokenPolyFieldToL2

theorem rtFamiliesL2_def (k : ℕ) :
    M.rtFamiliesL2 k = (M.rtFamilies k).map M.brokenPolyFieldToL2 := (rfl)

instance (k : ℕ) : Module.Finite ℝ (M.rtFamiliesL2 k) := by
  rw [rtFamiliesL2_def]
  infer_instance

variable {k : ℕ} {v : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}

/-- Membership is equivalent to having a conforming polynomial representative. -/
theorem mem_rtFamiliesL2_iff {u : V} :
    u ∈ M.rtFamiliesL2 k ↔ ∃ v ∈ M.rtFamilies k, M.brokenPolyFieldToL2 v = u := by
  rw [rtFamiliesL2_def, Submodule.mem_map]

/-- Assembly reflects both the local shape condition and normal continuity. -/
@[simp] theorem brokenPolyFieldToL2_mem_rtFamiliesL2 :
    M.brokenPolyFieldToL2 v ∈ M.rtFamiliesL2 k ↔ v ∈ M.rtFamilies k := by
  simp [mem_rtFamiliesL2_iff, M.brokenPolyFieldToL2_injective.eq_iff]

/-- The graph in L² × L² of cellwise polynomial divergence on the global
Raviart–Thomas space. -/
def rtDivergenceGraph (k : ℕ) : Submodule ℝ (V × W) :=
  (M.rtFamilies k).map (M.brokenPolyFieldToL2.prod
    ((M.brokenPolyToLp 2).comp (LinearMap.piMap fun _ ↦ polyDivergence)))

theorem rtDivergenceGraph_def (k : ℕ) :
    M.rtDivergenceGraph k = (M.rtFamilies k).map (M.brokenPolyFieldToL2.prod
      ((M.brokenPolyToLp 2).comp (LinearMap.piMap fun _ ↦ polyDivergence))) := (rfl)

/-- The divergence graph is a linear image of the finite-dimensional flux space. -/
instance (k : ℕ) : Module.Finite ℝ (M.rtDivergenceGraph k) := by
  rw [rtDivergenceGraph_def]
  infer_instance

/-- A graph pair consists of a single conforming field and its assembled divergence. -/
theorem mem_rtDivergenceGraph_iff {u : V} {g : W} :
    (u, g) ∈ M.rtDivergenceGraph k ↔ ∃ v ∈ M.rtFamilies k,
      M.brokenPolyFieldToL2 v = u ∧ M.brokenPolyToLp 2 (fun i ↦ polyDivergence (v i)) = g := by
  simp only [rtDivergenceGraph_def, Submodule.mem_map, LinearMap.prod_apply, Function.prod,
    Prod.mk.injEq, LinearMap.comp_apply, LinearMap.coe_piMap]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [funext (Pi.map_apply (fun _ ↦ ⇑polyDivergence) v)]

/-- The divergence of an assembled field is determined uniquely, even as a broken
polynomial, since assembly is injective. -/
@[simp] theorem brokenPolyFieldToL2_mem_rtDivergenceGraph {g : W} :
    (M.brokenPolyFieldToL2 v, g) ∈ M.rtDivergenceGraph k ↔
      v ∈ M.rtFamilies k ∧ M.brokenPolyToLp 2 (fun i ↦ polyDivergence (v i)) = g := by
  simp [mem_rtDivergenceGraph_iff, M.brokenPolyFieldToL2_injective.eq_iff]

/-- A field admits a discrete divergence precisely when it belongs to the flux space. -/
theorem exists_mem_rtDivergenceGraph_iff {u : V} :
    (∃ g, (u, g) ∈ M.rtDivergenceGraph k) ↔ u ∈ M.rtFamiliesL2 k := by
  rw [mem_rtFamiliesL2_iff]
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨v, hv, he, -⟩ := M.mem_rtDivergenceGraph_iff.mp h
    exact ⟨v, hv, he⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr ⟨hv, rfl⟩⟩

/-- The flux component of the divergence graph determines its pressure component. -/
theorem eq_of_mem_rtDivergenceGraph {u : V} {g g' : W}
    (h : (u, g) ∈ M.rtDivergenceGraph k) (h' : (u, g') ∈ M.rtDivergenceGraph k) :
    g = g' := by
  obtain ⟨v, _, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp h
  exact (M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mp h').2

/-- The two components of the graph belong to the discrete flux and pressure spaces. -/
theorem rtDivergenceGraph_le_prod (k : ℕ) :
    M.rtDivergenceGraph k ≤ (M.rtFamiliesL2 k).prod (M.brokenPolyLp 2 k) := by
  rintro ⟨u, g⟩ h
  obtain ⟨v, hv, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp h
  exact ⟨M.brokenPolyFieldToL2_mem_rtFamiliesL2.mpr hv, M.brokenPolyToLp_mem_brokenPolyLp.mpr
    (M.polyDivergence_mem_brokenPoly (M.mem_rtFamilies.mp hv).1)⟩

/-- The discrete divergence graph is contained in the weak divergence graph. -/
theorem hasWeakDivergenceOn_of_mem_rtDivergenceGraph {v : V} {g : W}
    (h : (v, g) ∈ M.rtDivergenceGraph k) : HasWeakDivergenceOn volume M.domainOpens v g := by
  obtain ⟨w, hw, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp h
  exact M.hasWeakDivergenceOn_of_mem_rtFamilies hw (M.coeFn_brokenPolyFieldToL2 w)
    (M.coeFn_brokenPolyToLp 2 _)

/-- A discrete flux paired with its weak divergence belongs to the discrete divergence graph. -/
theorem mem_rtDivergenceGraph_of_hasWeakDivergenceOn {u : V} {g : W}
    (hu : u ∈ M.rtFamiliesL2 k) (hd : HasWeakDivergenceOn volume M.domainOpens u g) :
    (u, g) ∈ M.rtDivergenceGraph k := by
  obtain ⟨q, hq⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr hu
  rwa [Lp.ext (hd.ae_eq (M.hasWeakDivergenceOn_of_mem_rtDivergenceGraph hq))]

/-- The formal divergence of discrete fields is bounded in L² for each fixed mesh.
Its operator norm need not be bounded under refinement. -/
theorem exists_continuousLinearMap_rtDivergence (k : ℕ) :
    ∃ D : (M.rtFamiliesL2 k) →L[ℝ] W,
      ∀ v : M.rtFamiliesL2 k, ((v : V), D v) ∈ M.rtDivergenceGraph k := by
  obtain ⟨D, hD⟩ := (M.rtDivergenceGraph k).relInv.exists_linearMap_of_mem_relImage
    (U := ⊤) (M.rtFamiliesL2 k).subtype (fun v ↦ by
      obtain ⟨g, hg⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr v.property
      exact Submodule.mem_relImage.mpr ⟨g, Submodule.mem_top, Submodule.mem_relInv.mpr hg⟩)
  exact ⟨D.toContinuousLinearMap, fun v ↦ Submodule.mem_relInv.mp (hD v).2⟩

/-- **Commuting projection correction.** Given approximations into the flux and
pressure spaces with positive lower bounds there, which preserve the discrete
divergence graph, there are commuting projections. Their norms
are controlled by the approximation norms and lower bounds alone. In particular a
relative error at most `δ < 1` on each discrete space allows `a = b = 1 - δ`.

For any field and scalar datum, the projected pair satisfies the discrete divergence
identity exactly when the original approximations do. -/
theorem exists_commutingProjection_of_mul_norm_le (T : V →L[ℝ] V) (U : W →L[ℝ] W)
    (hT : ∀ u, T u ∈ M.rtFamiliesL2 k) (hU : ∀ g, U g ∈ M.brokenPolyLp 2 k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlT : ∀ u ∈ M.rtFamiliesL2 k, a * ‖u‖ ≤ ‖T u‖)
    (hlU : ∀ g ∈ M.brokenPolyLp 2 k, b * ‖g‖ ≤ ‖U g‖)
    (hcomm : ∀ u g, (u, g) ∈ M.rtDivergenceGraph k → (T u, U g) ∈ M.rtDivergenceGraph k) :
    ∃ J : V →L[ℝ] V, ∃ Jb : W →L[ℝ] W,
      LinearMap.IsProj (M.rtFamiliesL2 k) J ∧ LinearMap.IsProj (M.brokenPolyLp 2 k) Jb ∧
      ‖J‖ ≤ ‖T‖ / a ∧ ‖Jb‖ ≤ ‖U‖ / b ∧
      ∀ u g, (J u, Jb g) ∈ M.rtDivergenceGraph k ↔ (T u, U g) ∈ M.rtDivergenceGraph k := by
  apply T.exists_commutingProjection_of_mul_norm_le U hT hU ha hb hlT hlU _
    (fun _ _ _ ↦ M.eq_of_mem_rtDivergenceGraph) hcomm
  intro u hu
  obtain ⟨g, hg⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr hu
  exact ⟨g, (M.rtDivergenceGraph_le_prod k hg).2, hg⟩

/-- Normalize a discrete lift of a broken pressure to obtain a conforming test with
graph norm at most `‖q‖` and formal divergence `β q`, where `β = 1 / √(1 + C²)`. -/
theorem raviartThomas_infSup_of_discreteLift {u : V} {q : Fin M.numCells → P}
    (hu : (u, M.brokenPolyToLp 2 q) ∈ M.rtDivergenceGraph k)
    {C : ℝ} (hC : ‖u‖ ≤ C * ‖M.brokenPolyToLp 2 q‖) :
    let β := (Real.sqrt (1 + C ^ 2))⁻¹
    ∃ v ∈ M.rtFamilies k, (fun i ↦ polyDivergence (v i)) = β • q ∧
      (∑ i, ∫ x in (M.cell i).closedInterior,
        ((∑ l, (polynomialEvalₗ (Fin d) (v i l) x) ^ 2) +
          (polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2)) ≤
        ∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2 ∧
      β * (∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2) =
        ∑ i, ∫ x in (M.cell i).closedInterior,
          polynomialEvalₗ (Fin d) (polyDivergence (v i)) x * polynomialEvalₗ (Fin d) (q i) x := by
  intro β
  obtain ⟨v, hv, he, hd⟩ := M.mem_rtDivergenceGraph_iff.mp
    ((M.rtDivergenceGraph k).smul_mem β hu)
  dsimp only at he hd
  rw [← map_smul] at hd
  have hdiv := M.brokenPolyToLp_injective 2 hd
  refine ⟨v, hv, hdiv, ?_, ?_⟩
  · rw [← M.norm_brokenPolyFieldToL2_sq_add_norm_polyDivergence_sq, he, hd,
      map_smul, norm_smul, norm_smul]
    rw [← M.norm_brokenPolyToLp_sq, mul_pow, mul_pow, ← mul_add]
    have hs : ‖β‖ ^ 2 = (1 + C ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
    rw [hs, inv_mul_le_iff₀ (by positivity : 0 < 1 + C ^ 2)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hC 2]
  · rw [← M.inner_eq_sum_setIntegral_mul (M.coeFn_brokenPolyToLp 2
      (fun i ↦ polyDivergence (v i))) (M.coeFn_brokenPolyToLp 2 q), hd, map_smul,
      real_inner_smul_left, real_inner_self_eq_norm_sq, M.norm_brokenPolyToLp_sq]

/-- **Discrete inf-sup test from a commuting projection.** Let `τ` lift the broken
pressure `q` through weak divergence, with projected norm at most `C ‖q‖`. If the
flux map commutes with divergence and the pressure map fixes discrete pressures,
there is a conforming test of graph norm at most `‖q‖` attaining the pairing
`β ‖q‖²`, where `β = 1 / √(1 + C²)`. In fact its formal divergence is exactly `β q`.

One can take `C` to be a uniform bound on the flux operator norm times a uniform
lifting constant. Neither linearity of the lift nor a pressure norm bound is needed. -/
theorem raviartThomas_infSup_of_commutingProjection
    {J : V → V} {Jb : W → W}
    (hfix : ∀ g ∈ M.brokenPolyLp 2 k, Jb g = g)
    (hcomm : ∀ (u : V) (g : W), HasWeakDivergenceOn volume M.domainOpens u g →
      (J u, Jb g) ∈ M.rtDivergenceGraph k)
    {q : Fin M.numCells → P} (hq : q ∈ M.brokenPoly k)
    {τ : V} (hτ : HasWeakDivergenceOn volume M.domainOpens τ (M.brokenPolyToLp 2 q))
    {C : ℝ} (hC : ‖J τ‖ ≤ C * ‖M.brokenPolyToLp 2 q‖) :
    let β := (Real.sqrt (1 + C ^ 2))⁻¹
    ∃ v ∈ M.rtFamilies k, (fun i ↦ polyDivergence (v i)) = β • q ∧
      (∑ i, ∫ x in (M.cell i).closedInterior,
        ((∑ l, (polynomialEvalₗ (Fin d) (v i l) x) ^ 2) +
          (polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2)) ≤
        ∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2 ∧
      β * (∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2) =
        ∑ i, ∫ x in (M.cell i).closedInterior,
          polynomialEvalₗ (Fin d) (polyDivergence (v i)) x * polynomialEvalₗ (Fin d) (q i) x := by
  have hg := hcomm _ _ hτ
  rw [hfix _ (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq)] at hg
  exact M.raviartThomas_infSup_of_discreteLift hg hC

end TauCeti.SimplicialMesh
