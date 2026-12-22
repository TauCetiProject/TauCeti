/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Incidence
public import TauCeti.RepresentationTheory.Automorphic.Regularization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Partial regularization over a closed face

In Arthur's parabolic splitting formula (17.8), the factor `c_M^Q` is the regularized
sum over chambers inside `Q`. Represent `Q` by a closed dual face `D`. A chamber with
free coordinates `t` on this face contributes the denominator for the complementary
coroots. Their span is the normal space of `D` in the relative height space.

`TauCeti.ArthurFamily.IsCorootFamily.restrict_dualFace` constructs the smaller family
directly from the original one. Crossing any wall containing the face stays among its
presentations. The members retain the full spectral parameter, including the directions
along the face. `TauCeti.ArthurFamily.IsCorootFamily.faceSum` regularizes this family
using a Haar measure on the normal space in the relative height space.
In the inner product coordinates used for the chamber expansion,
`TauCeti.ArthurFamily.IsCorootFamily.existsUnique_contDiff_sum_dualFace` gives
the unique smooth extension of the partial sum for scalar or operator families.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemmas 17.1 and 17.4, (17.8)–(17.9), pp. 93–98.
-/

public section

open Finset MeasureTheory Module Submodule TauCeti.ArthurFamily
open scoped ContDiff

variable {E F P : Type*} [NormedAddCommGroup E]

section Dual

variable [NormedSpace ℝ E] {V : Submodule ℝ E}

/-- Restricting a coroot family to the chambers presenting a fixed face gives a coroot
family on its normal space. The identification is by equality of closed faces, with
no choice of a point in the relative interior. -/
theorem TauCeti.ArthurFamily.IsCorootFamily.restrict_dualFace
    {ι : P → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : P → StrongDual ℝ E → F}
    (h : IsCorootFamily b τ c) (D : Set (Dual ℝ V)) :
    IsCorootFamily
      (fun u : Basis.DualFaceFiber b D ↦ (b u.val.1).dualFaceNormalBasis u.property)
      (Basis.dualFacePerm b D τ h.facet) (fun u ↦ c u.val.1) :=
  h.restrict_of_perm (fun u : Basis.DualFaceFiber b D ↦ u.val.1)
    (fun u ↦ ↑(u.val.2ᶜ)) _ (Basis.dualFacePerm_apply b D τ h.facet)
    (V.map_subtype_le _) _ (fun _ _ ↦ Subtype.ext (Basis.coe_dualFaceNormalBasis _ _ _))

namespace TauCeti.ArthurFamily.IsCorootFamily

local notation "N" D:max => Submodule.dualCoannihilator (span ℝ D)

variable [MeasurableSpace E] [BorelSpace E]
  {ι : P → Type*} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {c : P → StrongDual ℝ E → F}
  (hc : IsCorootFamily b τ c) (D : Set (Dual ℝ V))
  [Fintype (Basis.DualFaceFiber b D)] [FiniteDimensional ℝ (N D)]
  (ν : Measure (N D)) [ν.IsAddHaarMeasure]

/-- The partial regularized sum along `D`, normalized by a measure on its normal
space in `V`. The parameter still ranges over the full imaginary dual. -/
noncomputable def faceSum : StrongDual ℝ E → F :=
  (hc.restrict_dualFace D).regularizedSum
    (ν.map (equivMapOfInjective V.subtype V.subtype_injective (N D)))

include hc

/-- Express the partial sum as the regularization of the restricted family, with the
normal measure pushed into the ambient space. -/
theorem faceSum_def :
    hc.faceSum D ν = (hc.restrict_dualFace D).regularizedSum
      (ν.map (equivMapOfInjective V.subtype V.subtype_injective (N D))) := (rfl)

/-- Partial sums along a face are smooth, including on the walls of that face. -/
theorem contDiff_faceSum : ContDiff ℝ ∞ (hc.faceSum D ν) := by
  exact (hc.restrict_dualFace D).contDiff_regularizedSum _

/-- Off the walls of the normal system, each chamber presenting `D` contributes
its member divided by the denominator for the coroots normal to `D`. -/
theorem faceSum_eq (x : StrongDual ℝ E)
    (hx : ∀ u : Basis.DualFaceFiber b D, ∀ i ∈ u.val.2ᶜ, x (b u.val.1 i) ≠ 0) :
    let W := (N D).map V.subtype
    let e := equivMapOfInjective V.subtype V.subtype_injective (N D)
    hc.faceSum D ν x = ∑ u : Basis.DualFaceFiber b D,
      (((b u.val.1).dualFaceNormalBasis u.property).arthurTheta
        (ν.map e) (W.imaginaryRestriction x))⁻¹ • c u.val.1 x := by
  exact (hc.restrict_dualFace D).regularizedSum_eq _ x fun u i ↦ by
    simpa only [Basis.coe_dualFaceNormalBasis] using hx u i i.property

end TauCeti.ArthurFamily.IsCorootFamily

/-- A Haar measure on the span of the selected vectors is a Haar measure on the
normal space of the face they define. -/
theorem Module.Basis.isAddHaarMeasure_dualFaceNormal {ι M : Type*}
    [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [MeasurableSpace M]
    {U : Submodule ℝ M} (b : Basis ι ℝ U) {s : Set ι} {D : Set (Dual ℝ U)}
    (h : b.dualFace s = D) (μ : ∀ W : Submodule ℝ M, Measure W)
    [hμ : (μ (span ℝ (Set.range ((fun i ↦ (b i : M)) ∘
      (Subtype.val : s → ι))))).IsAddHaarMeasure] :
    (μ ((span ℝ D).dualCoannihilator.map U.subtype)).IsAddHaarMeasure := by
  rw [← b.span_range_eq_map_dualCoannihilator_of_dualFace_eq h]
  exact hμ

/-- The denominator on the common normal space agrees with the product used in the
chamber expansion. The normalization uses the same Haar measure on equal subspaces,
even when the coroot lattices presented by the chambers differ. -/
theorem Module.Basis.arthurTheta_dualFaceNormalBasis {ι : Type*}
    [MeasurableSpace E] [BorelSpace E] (b : Basis ι ℝ V)
    {s : Finset ι} {D : Set (Dual ℝ V)} (h : b.dualFace ↑s = D)
    (μ : ∀ U : Submodule ℝ E, Measure U)
    [hμ : (μ (span ℝ (Set.range ((fun i ↦ (b i : E)) ∘
      (Subtype.val : ↥s → ι))))).IsAddHaarMeasure] (x : StrongDual ℝ E) :
    let W := (span ℝ D).dualCoannihilator.map V.subtype
    let hW : (μ W).IsAddHaarMeasure := b.isAddHaarMeasure_dualFaceNormal h μ
    (b.dualFaceNormalBasis h).arthurTheta (μ W) (W.imaginaryRestriction x) =
      theta (fun i ↦ ContinuousLinearMap.apply ℝ ℝ (b i : E)) s
        ((b.linearIndependent_coe_basis.comp (Subtype.val : ↥s → ι)
          Subtype.val_injective).arthurNormalization (μ _)) x := by
  intro W hW
  have hr : Set.range (W.subtype ∘ b.dualFaceNormalBasis h) =
      (fun i ↦ (b i : E)) '' (s : Set ι) := by
    rw [← Set.range_domRestrict]
    exact congrArg Set.range (funext (b.coe_dualFaceNormalBasis h))
  rw [theta_def, LinearIndependent.arthurNormalization_eq_of_range μ _ _ hr,
    arthurTheta_eq_mul_prod_of_apply_eq_mul _ _ _ (a := fun _ ↦ Complex.I)
      (x := fun i ↦ (x (b i) : ℂ))]
  · simp
  · intro i
    simp only [imaginaryRestriction_apply, ContinuousLinearMap.coe_coe, b.coe_dualFaceNormalBasis h]

end Dual

namespace TauCeti.ArthurFamily.IsCorootFamily

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {V : Submodule ℝ E}
  {ι : P → Type*} [∀ p, Fintype (ι p)] {b : ∀ p, Basis (ι p) ℝ V}
  {τ : Equiv.Perm (Σ p, ι p)} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {c : P → StrongDual ℝ E → F} (h : IsCorootFamily b τ c)

include h

/-- In inner product coordinates the full sum off the walls uses the normalization
of the full set of coroots in each chamber expansion. -/
theorem regularizedSum_innerSL_eq [Fintype P] (μ : ∀ U : Submodule ℝ E, Measure U)
    [(μ V).IsAddLeftInvariant] [IsFiniteMeasureOnCompacts (μ V)]
    [hμ : ∀ p, (μ (span ℝ (Set.range ((fun i ↦ (b p i : E)) ∘
      (Subtype.val : ↥(univ : Finset (ι p)) → ι p))))).IsAddHaarMeasure]
    (x : E) (hx : ∀ p i, innerSL ℝ (b p i : E) x ≠ 0) :
    h.regularizedSum (μ V) (innerSL ℝ x) = ∑ p,
      (theta (fun i ↦ innerSL ℝ (b p i : E)) univ
        (((b p).linearIndependent_coe_basis.comp (Subtype.val : ↥(univ : Finset (ι p)) → ι p)
          Subtype.val_injective).arthurNormalization (μ _)) x)⁻¹ • c p (innerSL ℝ x) := by
  rw [h.regularizedSum_eq]
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [theta_def, (b p).arthurNormalization_univ μ, Basis.arthurTheta_eq_prod_div_covolume]
    simp [finrank_eq_card_basis (b p), real_inner_comm x, prod_mul_distrib, div_mul_eq_mul_div]
  · intro p i
    rw [innerSL_apply_apply, real_inner_comm]
    exact hx p i

variable [∀ p, DecidableEq (ι p)] (D : Set (Dual ℝ V)) [Fintype (Basis.DualFaceFiber b D)]
  (μ : ∀ U : Submodule ℝ E, Measure U)
  [hμ : ∀ u : Basis.DualFaceFiber b D, (μ (span ℝ (Set.range
    ((fun i ↦ (b u.val.1 i : E)) ∘ (Subtype.val : ↥(u.val.2ᶜ) → ι u.val.1))))).IsAddHaarMeasure]

/-- In inner product coordinates the regularization on a face agrees off its
normal walls with the sum using the partial denominators of the chamber expansion. -/
theorem regularizedSum_restrict_dualFace_innerSL_eq
    [(μ ((span ℝ D).dualCoannihilator.map V.subtype)).IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts (μ ((span ℝ D).dualCoannihilator.map V.subtype))]
    (x : E) (hx : ∀ u : Basis.DualFaceFiber b D, ∀ i ∈ u.val.2ᶜ,
      innerSL ℝ (b u.val.1 i : E) x ≠ 0) :
    let ℓ := fun p i ↦ innerSL ℝ (b p i : E)
    let a := fun u : Basis.DualFaceFiber b D ↦
      letI := hμ u
      ((b u.val.1).linearIndependent_coe_basis.comp (Subtype.val : ↥(u.val.2ᶜ) → ι u.val.1)
        Subtype.val_injective).arthurNormalization (μ _)
    (h.restrict_dualFace D).regularizedSum (μ ((span ℝ D).dualCoannihilator.map V.subtype))
      (innerSL ℝ x) = ∑ u : Basis.DualFaceFiber b D,
        (theta (ℓ u.val.1) u.val.2ᶜ (a u) x)⁻¹ • c u.val.1 (innerSL ℝ x) := by
  intro ℓ a
  rw [(h.restrict_dualFace D).regularizedSum_eq]
  · refine sum_congr rfl fun u _ ↦ ?_
    rw [(b u.val.1).arthurTheta_dualFaceNormalBasis u.property μ (hμ := hμ u)]
    simp only [theta_def, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
      real_inner_comm x, ℓ, a]
  · intro u i
    rw [innerSL_apply_apply, Basis.coe_dualFaceNormalBasis, real_inner_comm]
    exact hx u i i.property

/-- **Partial regularization in Arthur's splitting formula.** In the inner product
coordinates of the chamber expansion, sum over the presentations of `D` and divide
each member by the denominator for its vanishing coordinates. This determines one
smooth function on the full parameter space, including at zero. Only the common
normal space of the presentations of `D` needs a Haar measure. Regularity of the
parameter is required only for the factors occurring in this particular sum. -/
theorem existsUnique_contDiff_sum_dualFace :
    let ℓ := fun p i ↦ innerSL ℝ (b p i : E)
    let a := fun u : Basis.DualFaceFiber b D ↦
      letI := hμ u
      ((b u.val.1).linearIndependent_coe_basis.comp (Subtype.val : ↥(u.val.2ᶜ) → ι u.val.1)
        Subtype.val_injective).arthurNormalization (μ _)
    ∃! g : E → F, ContDiff ℝ ∞ g ∧ ∀ x,
      (∀ u : Basis.DualFaceFiber b D, ∀ i ∈ u.val.2ᶜ, ℓ u.val.1 i x ≠ 0) →
      g x = ∑ u : Basis.DualFaceFiber b D,
        (theta (ℓ u.val.1) u.val.2ᶜ (a u) x)⁻¹ • c u.val.1 (innerSL ℝ x) := by
  intro ℓ a
  apply existsUnique_of_exists_of_unique
  · cases isEmpty_or_nonempty (Basis.DualFaceFiber b D) with
    | inl he => exact ⟨0, contDiff_const, fun x _ ↦ by simp⟩
    | inr hn =>
      obtain ⟨v⟩ := hn
      let W := (span ℝ D).dualCoannihilator.map V.subtype
      have : (μ W).IsAddHaarMeasure :=
        (b v.val.1).isAddHaarMeasure_dualFaceNormal v.property μ (hμ := hμ v)
      have hd := h.restrict_dualFace D
      refine ⟨fun x ↦ hd.regularizedSum (μ W) (innerSL ℝ x),
        (hd.contDiff_regularizedSum (μ W)).comp (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).contDiff,
        fun x hx ↦ ?_⟩
      exact h.regularizedSum_restrict_dualFace_innerSL_eq D μ (hμ := hμ) x hx
  · rintro g k ⟨hg, eg⟩ ⟨hk, ek⟩
    let L := fun u : Σ v : Basis.DualFaceFiber b D, ↥(v.val.2ᶜ) ↦ ℓ u.1.val.1 u.2
    have hd : Dense {x | ∀ u, L u x ≠ 0} := by
      refine ContinuousLinearMap.dense_setOf_forall_apply_ne_zero fun u hu ↦ ?_
      have hz := DFunLike.congr_fun hu (b u.1.val.1 u.2 : E)
      exact (b u.1.val.1).ne_zero u.2 (Subtype.ext (inner_self_eq_zero.mp hz))
    refine Continuous.ext_on hd hg.continuous hk.continuous fun x hx ↦ ?_
    have hr (u) (i) (hi : i ∈ u.val.2ᶜ) := hx ⟨u, i, hi⟩
    rw [eg x hr, ek x hr]

end TauCeti.ArthurFamily.IsCorootFamily
