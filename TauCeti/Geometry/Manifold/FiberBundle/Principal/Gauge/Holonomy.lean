/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Comparison

/-!
# Connections with conjugate holonomies are gauge equivalent

Let `A` and `A'` be connection forms on a smooth principal `G`-bundle `P → B` over a connected
finite-dimensional base without boundary, and fix a point `x₀` of the total space over `b₀`. A
gauge function `u` changes the holonomy by conjugation with its value at `x₀`: the holonomy of
`u⁻¹ • A = Φ_u^* A`, where `Φ_u(x) = x · u(x)`, along a `C²` loop `γ` at `b₀` based at `x₀` is
`u(x₀)⁻¹ hol^A_(x₀)(γ) u(x₀)`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback_gaugeMap`). This file proves the
converse: if for some `g ∈ G`

`hol^(A')_(x₀)(γ) = g⁻¹ hol^A_(x₀)(γ) g` for every `C²` loop `γ` at `b₀`,

then `A' = u⁻¹ • A` for a gauge function `u` with `u(x₀) = g`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq`). So a
connection is determined up to gauge by its holonomies at one point, up to conjugation
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_iff`), and up to based
gauge transformations, those with `u(x₀) = 1`, by its holonomies at `x₀` themselves. No flatness
and no compactness of `G` or of the base is needed. For flat connections this identifies the
points of the moduli space of flat connections, and of its framed version, through their
holonomies (`TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_iff`,
`TauCeti.PrincipalBundle.framedFlatModuli_mk_eq_mk_iff`).

**The gauge transformation.** This is the case `P' = P`, `x₀' = x₀` of the comparison of
connections with conjugate holonomies on two bundles
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_diffeomorph_mpullback_eq_of_holonomy_eq`, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Comparison`). It gives an
equivariant diffeomorphism `Φ` of `P` over the identity of the base, with `Φ(x₀) = x₀ · g` and
`Φ^* A = A'`. Such a `Φ` is `Φ_u` for the gauge function `u` with `Φ(y) = y · u(y)`, read off the
fibre coordinates; it is smooth because `Φ` is, and it transforms under the right action as a gauge
function because `Φ` is equivariant.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq`:
  connections whose holonomies at `x₀` are conjugate by `g` differ by a gauge transformation with
  value `g` at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_iff`: the
  characterization of the pairs of connections related by a gauge transformation with value `g`
  at `x₀`.
* `TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_iff`: two flat connections define the same point of
  the moduli space of flat connections exactly when their holonomies at `x₀` are conjugate.
* `TauCeti.PrincipalBundle.framedFlatModuli_mk_eq_mk_iff`: two flat connections define the same
  point of the framed moduli space at `x₀` exactly when they have the same holonomies at `x₀`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3, 4 and 7 (parallel displacement, the holonomy group, and the holonomy bundle).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.7 (holonomy of principal connections).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (flat connections modulo gauge and their holonomies).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [PreconnectedSpace B]

/-! ### The gauge transformation -/

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {x₀ : ManifoldTotalSpace G P} {g : G}

variable (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
  (hhol : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
    holonomy A' γ s t x₀ = g⁻¹ * holonomy A γ s t x₀ * g)

include hA

omit [PreconnectedSpace B] in
/-- Gauge equivalence changes the holonomy by conjugation with the value of the gauge function. -/
private theorem holonomy_eq_of_inv_smul_eq {u : gaugeGroup G P IB IG}
    (hu : (u : ManifoldTotalSpace G P → G) x₀ = g) (huA : u⁻¹ • A = A') :
    ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
      holonomy A' γ s t x₀ = g⁻¹ * holonomy A γ s t x₀ * g := by
  intro γ s t hγ hs hts
  rw [← huA, inv_smul_eq_mpullback, hA.holonomy_mpullback_gaugeMap u.property hγ hs.symm hts, hu]

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

include hA' hhol in
/-- **Connections with conjugate holonomies are gauge equivalent.** Let `A` and `A'` be connection
forms over a connected finite-dimensional base without boundary, and `g ∈ G`. If, for every `C²`
loop `γ` at the base point of `x₀`, the holonomy of `A'` based at `x₀` is the conjugate
`g⁻¹ hol^A_(x₀)(γ) g` of the holonomy of `A`, then there is a gauge function `u` with `u(x₀) = g`
and `A' = u⁻¹ • A`, the pullback of `A` along `x ↦ x · u(x)`. -/
theorem IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq :
    ∃ u : gaugeGroup G P IB IG, (u : ManifoldTotalSpace G P → G) x₀ = g ∧ u⁻¹ • A = A' := by
  obtain ⟨Φ, hproj, hΦg, hΦx, hpull⟩ :=
    hA.exists_diffeomorph_mpullback_eq_of_holonomy_eq hA' rfl hhol
  -- The automorphism `Φ` of `P` is `y ↦ y · u(y)` for the element `u(y)` read off the fibre
  -- coordinates.
  set u : ManifoldTotalSpace G P → G := fun y ↦
    (ManifoldTotalSpace.fiberCoord G P (proj G P y) y)⁻¹ *
      ManifoldTotalSpace.fiberCoord G P (proj G P y) (Φ y)
  have hu (y : ManifoldTotalSpace G P) : op (u y) • y = Φ y :=
    op_inv_fiberCoord_mul_fiberCoord_smul (hproj y).symm (mem_baseSet_trivializationAt G P _)
  have hmem : u ∈ gaugeGroup G P IB IG := by
    refine mem_gaugeGroup_iff.2 ⟨fun y₀ ↦ ?_, fun h y ↦ ?_⟩
    · -- Near `y₀`, the gauge function is read in the fibre coordinates of the trivialization at
      -- the base point of `y₀`, in which `Φ` is smooth.
      set b₁ := proj G P y₀
      have hb₁ : b₁ ∈ (trivializationAt G P b₁).baseSet := mem_baseSet_trivializationAt G P b₁
      have hΦb₁ : proj G P (Φ y₀) ∈ (trivializationAt G P b₁).baseSet := by
        rw [hproj y₀]
        exact hb₁
      refine ((ManifoldTotalSpace.contMDiffAt_fiberCoord hb₁).inv.mul
        ((ManifoldTotalSpace.contMDiffAt_fiberCoord hΦb₁).comp y₀
          (Φ.contMDiff y₀))).congr_of_eventuallyEq ?_
      filter_upwards [(ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y₀).continuousAt.tendsto
        ((trivializationAt G P b₁).open_baseSet.mem_nhds hb₁)] with y hy
      rw [Pi.mul_apply, comp_apply, ← hu y, fiberCoord_op_smul hy, inv_mul_cancel_left]
    · -- `y · h · u(y · h) = Φ(y · h) = Φ(y) · h = y · u(y) · h`.
      have hyh := (hu (op h • y)).trans ((hΦg h y).trans (congrArg (op h • ·) (hu y).symm))
      rw [smul_smul, smul_smul, ← op_mul, ← op_mul, op_smul_eq_op_smul_iff] at hyh
      rw [mul_assoc, ← hyh, inv_mul_cancel_left]
  refine ⟨⟨u, hmem⟩, op_smul_eq_op_smul_iff.1 ((hu x₀).trans hΦx), ?_⟩
  rw [inv_smul_eq_mpullback, SmoothForm.mpullback_congr _ Φ.contMDiff
    (funext fun y ↦ (gaugeMap_apply _ y).trans (hu y)), hpull]

include hA' in
/-- **Gauge equivalence and holonomy.** Over a connected finite-dimensional base without boundary,
two connection forms satisfy `A' = u⁻¹ • A` for a gauge function `u` with `u(x₀) = g` exactly when,
for every `C²` loop `γ` at the base point of `x₀`, the holonomy of `A'` based at `x₀` is the
conjugate `g⁻¹ hol^A_(x₀)(γ) g` of the holonomy of `A`. -/
theorem IsConnectionForm.exists_apply_eq_and_inv_smul_eq_iff :
    (∃ u : gaugeGroup G P IB IG, (u : ManifoldTotalSpace G P → G) x₀ = g ∧ u⁻¹ • A = A') ↔
      ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
        holonomy A' γ s t x₀ = g⁻¹ * holonomy A γ s t x₀ * g :=
  ⟨fun ⟨_, hu, huA⟩ ↦ holonomy_eq_of_inv_smul_eq hA hu huA,
    fun hhol ↦ hA.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq hA' hhol⟩

/-! ### The moduli spaces of flat connections -/

omit hA

variable [FiniteDimensional ℝ EG] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **Points of the moduli space of flat connections through holonomy.** Over a connected
finite-dimensional base without boundary, two flat connections define the same point of the
moduli space of flat connections exactly when their holonomies based at a point `x₀` are
conjugate by one element of `G`, along every `C²` loop at the base point of `x₀`. -/
theorem flatModuli_mk_eq_mk_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) (A A' : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) = Quotient.mk'' A' ↔
      ∃ g : G, ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ →
        γ t = γ s →
          holonomy (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ =
            g⁻¹ * holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ *
              g := by
  have hA := ((mem_flatConnectionForms_iff hβ).mp A.property).1
  have hA' := ((mem_flatConnectionForms_iff hβ).mp A'.property).1
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u : ManifoldTotalSpace G P → G) x₀, (hA.exists_apply_eq_and_inv_smul_eq_iff hA').1
      ⟨u, rfl, ?_⟩⟩
    rw [← hu]
    exact (congrArg _ (SubMulAction.val_smul _ _)).trans (inv_smul_smul _ _)
  · rintro ⟨g, hg⟩
    obtain ⟨u, -, huA⟩ := hA.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq hA' hg
    exact ⟨u, Subtype.ext ((SubMulAction.val_smul _ _).trans (by rw [← huA, smul_inv_smul]))⟩

/-- **Points of the framed moduli space through holonomy.** Over a connected finite-dimensional
base without boundary, two flat connections define the same point of the framed moduli space at
`x₀`, flat connections modulo the gauge functions with `u(x₀) = 1`, exactly when they have the same
holonomies based at `x₀` along every `C²` loop at the base point of `x₀`. -/
theorem framedFlatModuli_mk_eq_mk_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) (A A' : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) = Quotient.mk'' A' ↔
      ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
        holonomy (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ =
          holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ := by
  have hA := ((mem_flatConnectionForms_iff hβ).mp A.property).1
  have hA' := ((mem_flatConnectionForms_iff hβ).mp A'.property).1
  have hiff := hA.exists_apply_eq_and_inv_smul_eq_iff hA' (x₀ := x₀) (g := 1)
  simp only [inv_one, one_mul, mul_one] at hiff
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, ← hiff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, mem_basedGaugeGroup_iff.mp u.property, ?_⟩
    rw [← hu]
    exact (congrArg _ (SubMulAction.val_smul _ _)).trans (inv_smul_smul _ _)
  · rintro ⟨u, hu1, huA⟩
    exact ⟨⟨u, mem_basedGaugeGroup_iff.mpr hu1⟩,
      Subtype.ext ((SubMulAction.val_smul _ _).trans (by rw [← huA, smul_inv_smul]))⟩

end PrincipalBundle

end TauCeti
