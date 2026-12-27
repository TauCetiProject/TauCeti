/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
public import TauCeti.MeasureTheory.Function.Lp.PiLp
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm

/-!
# Broken polynomial fields in L²

Assemble polynomial fields coordinatewise using `MeasureTheory.Lp.piLpEquiv` and
`TauCeti.SimplicialMesh.brokenPolyToLp`. This puts discrete fluxes in the ambient space
on which bounded commuting projections act, while retaining their formal polynomials
and hence their traces. No matching condition across facets is needed for assembly.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "μ" => volume.restrict (M.domainOpens : Set E)
local notation "coords" => Lp.piLpEquiv 2 ℝ (fun _ : ι ↦ ℝ) μ

/-- Assemble a family of vector polynomials into a single L² field on the mesh domain. -/
def brokenPolyFieldToL2 :
    (Fin M.numCells → ι → P) →ₗ[ℝ] Lp (EuclideanSpace ℝ ι) 2 μ :=
  (coords).symm.toLinearEquiv.toLinearMap.comp <|
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp <|
      LinearMap.pi fun l ↦ (M.brokenPolyToLp 2).comp <|
        LinearMap.pi fun i ↦ (LinearMap.proj l : (ι → P) →ₗ[ℝ] P).comp (LinearMap.proj i)

/-- Each coordinate of the assembled field is the assembly of that coordinate. -/
@[simp] theorem piLpEquiv_brokenPolyFieldToL2 (v : Fin M.numCells → ι → P) (l : ι) :
    coords (M.brokenPolyFieldToL2 v) l = M.brokenPolyToLp 2 (fun i ↦ v i l) := by
  simp only [brokenPolyFieldToL2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
    WithLp.coe_symm_linearEquiv, PiLp.toLp_apply, LinearMap.pi_apply]
  refine congrArg (M.brokenPolyToLp 2) (funext fun i ↦ ?_)
  simp

variable [NeZero d]

/-- The assembled field agrees simultaneously in all coordinates with the prescribed
polynomial field almost everywhere on each closed cell. -/
theorem coeFn_brokenPolyFieldToL2 (v : Fin M.numCells → ι → P) (i : Fin M.numCells) :
    ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior, ∀ l,
      M.brokenPolyFieldToL2 v x l = polynomialEvalₗ (Fin d) (v i l) x := by
  refine ae_all_iff.mpr fun l ↦ ?_
  have h := Lp.coeFn_piLpEquiv_apply (𝕜 := ℝ) (M.brokenPolyFieldToL2 v) l
  rw [piLpEquiv_brokenPolyFieldToL2] at h
  exact Filter.EventuallyEq.trans (M.ae_restrict_domainOpens_iff.mp h.symm i)
    (M.coeFn_brokenPolyToLp 2 (fun j ↦ v j l) i)

/-- An L² representative determines the assembly exactly by its coordinates on each cell. -/
theorem brokenPolyFieldToL2_eq_iff {v : Fin M.numCells → ι → P} {u : Lp (EuclideanSpace ℝ ι) 2 μ} :
    M.brokenPolyFieldToL2 v = u ↔ ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior,
      ∀ l, u x l = polynomialEvalₗ (Fin d) (v i l) x := by
  refine ⟨fun h ↦ h ▸ M.coeFn_brokenPolyFieldToL2 v, fun h ↦ ?_⟩
  refine Lp.ext (M.ae_restrict_domainOpens_iff.mpr fun i ↦ ?_)
  filter_upwards [M.coeFn_brokenPolyFieldToL2 v i, h i] with x hv hu
  exact PiLp.ext fun l ↦ (hv l).trans (hu l).symm

/-- Equality of the L² fields implies equality of every formal component polynomial. -/
theorem brokenPolyFieldToL2_injective :
    Function.Injective (M.brokenPolyFieldToL2 (ι := ι)) := by
  intro v w h
  funext i l
  have he := congrArg (fun u ↦ coords u l) h
  simp only [piLpEquiv_brokenPolyFieldToL2] at he
  exact congrFun (M.brokenPolyToLp_injective 2 he) i

open scoped RealInnerProductSpace in
/-- Pairing an L² field with a broken polynomial field amounts to integrating their
coordinate products on each closed cell. -/
theorem inner_brokenPolyFieldToL2 (g : Lp (EuclideanSpace ℝ ι) 2 μ)
    (v : Fin M.numCells → ι → P) :
    ⟪g, M.brokenPolyFieldToL2 v⟫ = ∑ i, ∫ x in (M.cell i).closedInterior,
      ∑ l, g x l * polynomialEvalₗ (Fin d) (v i l) x := by
  rw [← (coords).inner_map_map, PiLp.inner_apply]
  have h (l : ι) := M.inner_eq_sum_setIntegral_mul (u := fun _ x ↦ g x l)
    (M.ae_restrict_domainOpens_iff.mp (Lp.coeFn_piLpEquiv_apply (𝕜 := ℝ) g l))
    (M.coeFn_brokenPolyToLp 2 (fun i ↦ v i l))
  simp only [piLpEquiv_brokenPolyFieldToL2, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Eq.symm (integral_finsetSum _ fun l _ ↦ ?_)
  have hi := ((Lp.memLp g).eval_piLp l).integrable (by norm_num)
  simp only [M.restrict_domainOpens] at hi
  exact (M.integrableOn_domain_iff.mp hi i).mul_polynomialEvalₗ (v i l)

/-- The squared L² error of a broken polynomial field is the sum of the cell integrals
of the squared coordinate errors. -/
theorem norm_sub_brokenPolyFieldToL2_sq (g : Lp (EuclideanSpace ℝ ι) 2 μ)
    (v : Fin M.numCells → ι → P) :
    ‖g - M.brokenPolyFieldToL2 v‖ ^ 2 = ∑ i, ∫ x in (M.cell i).closedInterior,
      ∑ l, (g x l - polynomialEvalₗ (Fin d) (v i l) x) ^ 2 := by
  have h := M.ae_restrict_domainOpens_iff.mp (Lp.coeFn_normLp (g - M.brokenPolyFieldToL2 v))
  rw [← Lp.norm_normLp, ← real_inner_self_eq_norm_sq,
    M.inner_eq_sum_setIntegral_mul (fun _ ↦ .rfl) (fun _ ↦ .rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [h i, M.coeFn_brokenPolyFieldToL2 v i,
    M.ae_restrict_domainOpens_iff.mp (Lp.coeFn_sub g (M.brokenPolyFieldToL2 v)) i] with x hn hx he
  rw [← sq, hn, he, Pi.sub_apply, PiLp.norm_sq_eq_of_L2]
  simp [hx]

/-- The squared L² norm of a broken field is the sum of the cell integrals of the
squares of its components, with no contribution from shared facets. -/
theorem norm_brokenPolyFieldToL2_sq (v : Fin M.numCells → ι → P) :
    ‖M.brokenPolyFieldToL2 v‖ ^ 2 = ∑ i, ∫ x in (M.cell i).closedInterior,
      ∑ l, (polynomialEvalₗ (Fin d) (v i l) x) ^ 2 := by
  rw [← (coords).norm_map, PiLp.norm_sq_eq_of_L2]
  simp only [piLpEquiv_brokenPolyFieldToL2, norm_brokenPolyToLp_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Eq.symm (integral_finsetSum _ fun l _ ↦ ?_)
  exact ((v i l).contDiff_polynomialEvalₗ (n := 0)).continuous.pow 2
    |>.continuousOn.integrableOn_compact (M.cell i).isCompact_closedInterior

/-- The squared graph norm of a polynomial field, computed with its formal divergence.
On the global Raviart–Thomas space this is the norm used in the mixed flux problem. -/
theorem norm_brokenPolyFieldToL2_sq_add_norm_polyDivergence_sq
    (v : Fin M.numCells → Fin d → P) :
    ‖M.brokenPolyFieldToL2 v‖ ^ 2 + ‖M.brokenPolyToLp 2 (fun i ↦ polyDivergence (v i))‖ ^ 2 =
      ∑ i, ∫ x in (M.cell i).closedInterior,
        ((∑ l, (polynomialEvalₗ (Fin d) (v i l) x) ^ 2) +
          (polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2) := by
  rw [M.norm_brokenPolyFieldToL2_sq, M.norm_brokenPolyToLp_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc (p : P) : Continuous fun x ↦ (polynomialEvalₗ (Fin d) p x) ^ 2 :=
    (p.contDiff_polynomialEvalₗ (n := 0)).continuous.pow 2
  exact (integral_add
    ((continuous_finsetSum _ fun l _ ↦ hc (v i l)).continuousOn.integrableOn_compact
      (M.cell i).isCompact_closedInterior)
    ((hc _).continuousOn.integrableOn_compact (M.cell i).isCompact_closedInterior)).symm

end TauCeti.SimplicialMesh
