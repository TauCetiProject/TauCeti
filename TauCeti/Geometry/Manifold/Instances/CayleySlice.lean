/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Analysis.Normed.Algebra.CayleyChart
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Geometry.Manifold.ContMDiff.Submodule

/-!
# Banach manifolds of square roots of `-1`

Let `A` be a real Banach algebra and `j ∈ A` with `j² = -1`. The Cayley coordinate
`J ↦ (j - J)(j + J)⁻¹` identifies the square roots `J` of `-1` with `j + J` invertible with the
elements `η` anticommuting with `j` such that `1 + η` is invertible, with inverse
`η ↦ (1 + η)⁻¹ j (1 + η)`. A *Cayley slice* is a space `T` with an embedding `ι : T → A` whose image
is a relatively open part of the square roots `J` of `-1` with `j + J` invertible and Cayley
coordinate in a closed subspace `W` of the elements anticommuting with `j`
(`TauCeti.IsCayleySlice`). The Cayley coordinate is then a homeomorphism from `T` onto an open
subset of `W`, and makes `T` an analytic manifold modelled on the Banach space `W`.

The smooth structure only depends on `ι`, and the tangent space at a point `t` which is itself the
base of a Cayley slice on `W₁`, with `W₁` stable under left multiplication by `ι t`, is `W₁`.

The intended example is the space of almost complex structures of class `C^k` that are tamed by, or
compatible with, a symplectic form, in the Banach algebra of `C^k` tangent endomorphism fields.

## Main definitions

* `TauCeti.IsCayleySlice`: Cayley slices.
* `TauCeti.IsCayleySlice.coord`: the Cayley coordinate, a global chart.
* `TauCeti.IsCayleySlice.chartedSpace`: the charted space structure given by this chart.
* `TauCeti.IsCayleySlice.diffeomorph`: two base points give the same smooth structure.
* `TauCeti.IsCayleySlice.mfderiv`: the derivative of the inclusion.

## Main results

* `TauCeti.IsCayleySlice.restrict`, `TauCeti.IsCayleySlice.restrict_subtype`: a closed linear
  condition on the coordinate gives a Cayley slice.
* `TauCeti.IsCayleySlice.isOpenEmbedding_coord`: the chart is an open embedding.
* `TauCeti.IsCayleySlice.isManifold`, `TauCeti.IsCayleySlice.contMDiff`: the manifold and its
  inclusion in `A` are analytic.
* `TauCeti.IsCayleySlice.contMDiff_iff`: a map into a Cayley slice is `C^m` exactly when it is
  `C^m` as a map into `A`.
* `TauCeti.IsCayleySlice.mfderiv_eq`: `TauCeti.IsCayleySlice.mfderiv` is the manifold derivative
  `mfderiv` of the inclusion.
* `TauCeti.IsCayleySlice.mfderiv_injective`, `TauCeti.IsCayleySlice.range_mfderiv`: the tangent
  space, as a subspace of `A`.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {T : Type*} [TopologicalSpace T]

/-- **Cayley slices.** An embedding `ι : T → A` into a real normed algebra is a Cayley slice at `j`,
modelled on the closed subspace `W` of elements anticommuting with `j`, if `j` is in its image and
the image is relatively open in the set of square roots `J` of `-1` such that `j + J` is invertible
and the Cayley coordinate `(j - J)(j + J)⁻¹` lies in `W`. -/
structure IsCayleySlice (j : A) (W : Submodule ℝ A) (ι : T → A) : Prop where
  /-- The map is an embedding. -/
  isEmbedding : IsEmbedding ι
  /-- The model is closed. -/
  isClosed : IsClosed (W : Set A)
  /-- The base point belongs to the slice. -/
  base_mem : j ∈ range ι
  /-- The points of the slice are square roots of `-1`. -/
  mul_self (t : T) : ι t * ι t = -1
  /-- The points of the slice are in the domain of the Cayley coordinate. -/
  isUnit_add (t : T) : IsUnit (j + ι t)
  /-- The model consists of elements anticommuting with the base point. -/
  mul_eq_neg_mul {η : A} : η ∈ W → η * j = -(j * η)
  /-- The Cayley coordinate takes values in the model. -/
  cayleyCoord_mem (t : T) : cayleyCoord j (ι t) ∈ W
  /-- The slice is relatively open among the square roots of `-1` with coordinate in the model. -/
  exists_isOpen : ∃ O : Set A, IsOpen O ∧ range ι ⊆ O ∧
    ∀ J ∈ O, J * J = -1 → IsUnit (j + J) → cayleyCoord j J ∈ W → J ∈ range ι

namespace IsCayleySlice

variable {j : A} {W : Submodule ℝ A} {ι : T → A}

private theorem isUnit_two : IsUnit (2 : A) := IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit

/-- The base point is a square root of `-1`. -/
theorem base_mul_self (h : IsCayleySlice j W ι) : j * j = -1 := by
  obtain ⟨t, rfl⟩ := h.base_mem
  exact h.mul_self t

/-- A Cayley slice contains its base point. -/
theorem nonempty (h : IsCayleySlice j W ι) : Nonempty T := h.base_mem.nonempty.elim fun t ↦ ⟨t⟩

/-- The Cayley coordinate `(j - J)(j + J)⁻¹` of the points of a Cayley slice, as a map to its
model. -/
def coord (h : IsCayleySlice j W ι) (t : T) : W := ⟨cayleyCoord j (ι t), h.cayleyCoord_mem t⟩

/-- The coordinate of a Cayley slice is the Cayley coordinate. -/
@[simp]
theorem coe_coord (h : IsCayleySlice j W ι) (t : T) : (h.coord t : A) = cayleyCoord j (ι t) :=
  (rfl)

/-- The coordinates lie in the domain of the Cayley parametrization. -/
theorem isUnit_one_add_coord (h : IsCayleySlice j W ι) (t : T) : IsUnit (1 + (h.coord t : A)) :=
  isUnit_one_add_cayleyCoord (ι t) isUnit_two (isUnit_of_mul_self_eq_neg_one h.base_mul_self)

/-- The Cayley parametrization inverts the coordinate. -/
theorem cayleyParam_coord (h : IsCayleySlice j W ι) (t : T) : cayleyParam j (h.coord t) = ι t :=
  cayleyParam_cayleyCoord isUnit_two h.base_mul_self (h.mul_self t) (h.isUnit_add t)

/-- **Slices with a linear constraint on the coordinate.** The points of a Cayley slice at `j`
whose Cayley coordinate lies in a closed subspace `W'` form a Cayley slice modelled on
`W ⊓ W'`. -/
theorem restrict (h : IsCayleySlice j W ι) {W' : Submodule ℝ A} (hW' : IsClosed (W' : Set A))
    {T' : Type*} [TopologicalSpace T'] {ι' : T' → A} (hι' : IsEmbedding ι')
    (hrange : range ι' = {a ∈ range ι | cayleyCoord j a ∈ W'}) :
    IsCayleySlice j (W ⊓ W') ι' := by
  have hmem (t : T') : ι' t ∈ {a ∈ range ι | cayleyCoord j a ∈ W'} := hrange ▸ mem_range_self t
  refine ⟨hι', h.isClosed.inter hW', ?_, fun t ↦ ?_, fun t ↦ ?_, fun hη ↦ h.mul_eq_neg_mul hη.1,
    fun t ↦ ⟨?_, (hmem t).2⟩, ?_⟩
  · rw [hrange]
    exact ⟨h.base_mem, by rw [cayleyCoord_self]; exact W'.zero_mem⟩
  · obtain ⟨s, hs⟩ := (hmem t).1
    exact hs ▸ h.mul_self s
  · obtain ⟨s, hs⟩ := (hmem t).1
    exact hs ▸ h.isUnit_add s
  · obtain ⟨s, hs⟩ := (hmem t).1
    exact hs ▸ h.cayleyCoord_mem s
  · obtain ⟨O, hO, hιO, hO'⟩ := h.exists_isOpen
    refine ⟨O, hO, ?_, fun J hJO hJJ hJ hJW ↦ ?_⟩
    · rw [hrange]
      exact fun a ha ↦ hιO ha.1
    · rw [hrange]
      exact ⟨hO' J hJO hJJ hJ hJW.1, hJW.2⟩

/-- **Subtypes cut out by a linear constraint on the coordinate.** If the points `x` satisfying `Q`
form a Cayley slice at `j` through `f`, and `P x` holds exactly when `Q x` holds and the Cayley
coordinate of `f x` lies in a closed subspace `W'`, then the points satisfying `P` form a Cayley
slice modelled on `W ⊓ W'`. -/
theorem restrict_subtype {X : Type*} [TopologicalSpace X] {f : X → A} {Q P : X → Prop}
    (h : IsCayleySlice j W fun x : {x // Q x} ↦ f x) {W' : Submodule ℝ A}
    (hW' : IsClosed (W' : Set A)) (hP : ∀ x, P x ↔ Q x ∧ cayleyCoord j (f x) ∈ W') :
    IsCayleySlice j (W ⊓ W') fun x : {x // P x} ↦ f x := by
  refine h.restrict hW' (h.isEmbedding.comp <| (IsEmbedding.inclusion
    (s := {x | P x}) (t := {x | Q x}) fun x hx ↦ ((hP x).1 hx).1)) ?_
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨⟨x, ((hP x).1 x.property).1⟩, rfl⟩, ((hP x).1 x.property).2⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x, (hP x).2 ⟨x.property, hx⟩⟩, rfl⟩

variable [CompleteSpace A]

/-- The model of a Cayley slice in a Banach algebra is a Banach space. -/
theorem completeSpace_model (h : IsCayleySlice j W ι) : CompleteSpace W :=
  h.isClosed.completeSpace_coe

/-- **The Cayley chart**: the coordinate is a homeomorphism from a Cayley slice onto an open subset
of its model. -/
theorem isOpenEmbedding_coord (h : IsCayleySlice j W ι) : IsOpenEmbedding h.coord := by
  obtain ⟨O, hO, hιO, hrange⟩ := h.exists_isOpen
  -- The coordinate is the Cayley homeomorphism `cayleyHomeomorph`, restricted to the slice.
  let e := cayleyHomeomorph j isUnit_two h.base_mul_self
  have he (t : T) : (e.symm ⟨ι t, h.mul_self t, h.isUnit_add t⟩ : A) = cayleyCoord j (ι t) :=
    coe_cayleyHomeomorph_symm_apply _ _ _
  have hemb : IsEmbedding fun t ↦ (e.symm ⟨ι t, h.mul_self t, h.isUnit_add t⟩ : A) :=
    IsEmbedding.subtypeVal.comp <| e.symm.isEmbedding.comp <|
      h.isEmbedding.codRestrict {J | J * J = -1 ∧ IsUnit (j + J)} fun t ↦
        ⟨h.mul_self t, h.isUnit_add t⟩
  have hcoord : h.coord = codRestrict (fun t ↦ (e.symm ⟨ι t, h.mul_self t, h.isUnit_add t⟩ : A)) W
      fun t ↦ by rw [he]; exact h.cayleyCoord_mem t :=
    funext fun t ↦ Subtype.ext (he t).symm
  have hunit : IsOpen {η : A | IsUnit (1 + η)} :=
    Units.isOpen.preimage (continuous_const.add continuous_id)
  -- The range of the chart is the preimage of `O` under the Cayley parametrization.
  have hrange_eq : range h.coord =
      Subtype.val ⁻¹' ({η : A | IsUnit (1 + η)} ∩ cayleyParam j ⁻¹' O) := by
    ext η
    refine ⟨?_, fun ⟨hη, hηO⟩ ↦ ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨h.isUnit_one_add_coord t, by
        simpa only [mem_preimage, h.cayleyParam_coord] using hιO (mem_range_self t)⟩
    · have hanti := h.mul_eq_neg_mul η.property
      have hj := isUnit_of_mul_self_eq_neg_one h.base_mul_self
      have hcc := cayleyCoord_cayleyParam isUnit_two hj hanti hη
      obtain ⟨t, ht⟩ := hrange _ hηO (cayleyParam_mul_self h.base_mul_self hη)
        (isUnit_add_cayleyParam isUnit_two hj hanti)
        (by rw [hcc]; exact η.property)
      exact ⟨t, Subtype.ext <| by rw [h.coe_coord, ht, hcc]⟩
  refine ⟨hcoord ▸ hemb.codRestrict _ _, ?_⟩
  rw [hrange_eq]
  exact (continuousOn_cayleyParam.isOpen_inter_preimage hunit hO).preimage continuous_subtypeVal

/-- The charted space structure of a Cayley slice, with the Cayley coordinate as only chart. -/
@[instance_reducible]
def chartedSpace (h : IsCayleySlice j W ι) : ChartedSpace W T :=
  haveI := h.nonempty
  h.isOpenEmbedding_coord.singletonChartedSpace

/-- The extended chart of a Cayley slice is the Cayley coordinate. -/
theorem extChartAt_apply (h : IsCayleySlice j W ι) (t s : T) :
    letI := h.chartedSpace
    extChartAt 𝓘(ℝ, W) t s = h.coord s := by
  let _ := h.chartedSpace
  have := h.nonempty
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact congrFun h.isOpenEmbedding_coord.singletonChartedSpace_chartAt_eq s

/-- The inverse of the extended chart of a Cayley slice inverts the Cayley coordinate. -/
theorem extChartAt_symm_coord (h : IsCayleySlice j W ι) (t s : T) :
    letI := h.chartedSpace
    (extChartAt 𝓘(ℝ, W) t).symm (h.coord s) = s := by
  let _ := h.chartedSpace
  have := h.nonempty
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  exact h.isOpenEmbedding_coord.toOpenPartialHomeomorph_left_inv

/-- **A Cayley slice is an analytic Banach manifold.** -/
theorem isManifold (h : IsCayleySlice j W ι) :
    letI := h.chartedSpace
    IsManifold 𝓘(ℝ, W) ω T :=
  haveI := h.nonempty
  h.isOpenEmbedding_coord.isManifold_singleton

/-- The coordinate is analytic. -/
theorem contMDiff_coord (h : IsCayleySlice j W ι) :
    letI := h.chartedSpace
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ω h.coord :=
  haveI := h.nonempty
  contMDiff_isOpenEmbedding h.isOpenEmbedding_coord

/-- **The inclusion of a Cayley slice in the algebra is analytic.** -/
theorem contMDiff (h : IsCayleySlice j W ι) :
    letI := h.chartedSpace
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, A) ω ι := by
  let _ := h.chartedSpace
  intro t
  have h1 : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, A) ω (cayleyParam j) (h.coord t : A) :=
    (analyticAt_cayleyParam (h.isUnit_one_add_coord t)).contDiffAt.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, A) ω (fun s ↦ (h.coord s : A)) t :=
    W.subtypeL.contMDiff.contMDiffAt.comp t (h.contMDiff_coord t)
  exact (h1.comp t h2).congr_of_eventuallyEq
    (.of_forall fun s ↦ (h.cayleyParam_coord s).symm)

section Iff

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {m : ℕ∞} {f : N → T}

/-- The coordinate of a map that is `C^m` into the algebra is `C^m`. -/
theorem contMDiffAt_coord_comp (h : IsCayleySlice j W ι) {x : N}
    (hf : ContMDiffAt I' 𝓘(ℝ, A) m (ι ∘ f) x) :
    ContMDiffAt I' 𝓘(ℝ, W) m (h.coord ∘ f) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, A) m (cayleyCoord j) ((ι ∘ f) x) :=
    (analyticAt_cayleyCoord (𝕜 := ℝ) (h.isUnit_add (f x))).contDiffAt.contMDiffAt
  exact ContMDiffAt.of_subtypeVal_comp h.isClosed (h1.comp x hf)

/-- A map into a Cayley slice is `C^m` at a point exactly when it is so as a map into the
algebra. -/
theorem contMDiffAt_iff (h : IsCayleySlice j W ι) {x : N} :
    letI := h.chartedSpace
    ContMDiffAt I' 𝓘(ℝ, W) m f x ↔ ContMDiffAt I' 𝓘(ℝ, A) m (ι ∘ f) x := by
  let _ := h.chartedSpace
  have := h.nonempty
  refine ⟨fun hf ↦ (h.contMDiff.of_le le_top).contMDiffAt.comp x hf, fun hf ↦ ?_⟩
  -- Apply the inverse of the chart to the coordinate of `f`.
  have h3 := (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, W)) (n := m) h.isOpenEmbedding_coord)
    |>.contMDiffAt (h.isOpenEmbedding_coord.isOpen_range.mem_nhds (mem_range_self (f x)))
  exact (h3.comp x (h.contMDiffAt_coord_comp hf)).congr_of_eventuallyEq
    (.of_forall fun y ↦ (h.isOpenEmbedding_coord.toOpenPartialHomeomorph_left_inv _).symm)

/-- **A map into a Cayley slice is `C^m` exactly when it is `C^m` as a map into the algebra.** -/
theorem contMDiff_iff (h : IsCayleySlice j W ι) :
    letI := h.chartedSpace
    ContMDiff I' 𝓘(ℝ, W) m f ↔ ContMDiff I' 𝓘(ℝ, A) m (ι ∘ f) :=
  forall_congr' fun _ ↦ h.contMDiffAt_iff

end Iff

variable {j₁ : A} {W₁ : Submodule ℝ A}

/-- **The smooth structure does not depend on the base point.** If the same inclusion is a Cayley
slice at `j` and at `j₁`, the identity is a diffeomorphism between the two structures. -/
def diffeomorph (h : IsCayleySlice j W ι) (h₁ : IsCayleySlice j₁ W₁ ι) :
    @Diffeomorph ℝ _ W _ _ W₁ _ _ W _ W₁ _ 𝓘(ℝ, W) 𝓘(ℝ, W₁) T _ h.chartedSpace T _
      h₁.chartedSpace ∞ :=
  letI := h.chartedSpace
  letI := h₁.chartedSpace
  { Equiv.refl T with
    contMDiff_toFun := (h₁.contMDiff_iff (m := ⊤)).2 (h.contMDiff.of_le le_top)
    contMDiff_invFun := (h.contMDiff_iff (m := ⊤)).2 (h₁.contMDiff.of_le le_top) }

/-- The diffeomorphism between the structures of two base points is the identity. -/
@[simp]
theorem diffeomorph_apply (h : IsCayleySlice j W ι) (h₁ : IsCayleySlice j₁ W₁ ι) (t : T) :
    h.diffeomorph h₁ t = t :=
  (rfl)

/-- The inverse of the diffeomorphism between the structures of two base points is the
identity. -/
@[simp]
theorem diffeomorph_symm_apply (h : IsCayleySlice j W ι) (h₁ : IsCayleySlice j₁ W₁ ι) (t : T) :
    letI := h.chartedSpace
    letI := h₁.chartedSpace
    (h.diffeomorph h₁).symm t = t :=
  (rfl)

/-! ### The tangent spaces -/

/-- The derivative of the inclusion `ι` at `t`, read in the Cayley chart. -/
def mfderiv (h : IsCayleySlice j W ι) (t : T) : W →L[ℝ] A :=
  fderiv ℝ (cayleyParam j) (h.coord t : A) ∘L W.subtypeL

/-- The derivative of the inclusion is `ζ ↦ (1 + η)⁻¹ (j ζ - ζ J)`, at the point `J` with
coordinate `η`. -/
theorem mfderiv_apply (h : IsCayleySlice j W ι) (t : T) (ζ : W) :
    h.mfderiv t ζ = Ring.inverse (1 + (h.coord t : A)) * (j * ζ - ζ * ι t) := by
  rw [IsCayleySlice.mfderiv, ContinuousLinearMap.comp_apply,
    fderiv_cayleyParam_apply (h.isUnit_one_add_coord t), h.cayleyParam_coord,
    Submodule.subtypeL_apply]

private theorem hasFDerivAt_comp_subtypeL (h : IsCayleySlice j W ι) (t : T) :
    HasFDerivAt (fun η : W ↦ cayleyParam j η) (h.mfderiv t) (h.coord t) :=
  HasFDerivAt.comp (h.coord t) (analyticAt_cayleyParam (𝕜 := ℝ)
    (h.isUnit_one_add_coord t)).differentiableAt.hasFDerivAt W.subtypeL.hasFDerivAt

/-- The manifold derivative of the inclusion is `TauCeti.IsCayleySlice.mfderiv`. -/
theorem hasMFDerivAt (h : IsCayleySlice j W ι) (t : T) :
    letI := h.chartedSpace
    HasMFDerivAt 𝓘(ℝ, W) 𝓘(ℝ, A) ι t (h.mfderiv t) := by
  let _ := h.chartedSpace
  have := h.nonempty
  refine ⟨h.isEmbedding.continuous.continuousAt, ?_⟩
  rw [h.extChartAt_apply]
  refine ((h.hasFDerivAt_comp_subtypeL t).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [h.isOpenEmbedding_coord.isOpen_range.mem_nhds (mem_range_self t)] with η hη
  obtain ⟨s, rfl⟩ := hη
  simp only [writtenInExtChartAt, Function.comp_apply, h.extChartAt_symm_coord,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, h.cayleyParam_coord]

/-- Mathlib's manifold derivative of the inclusion is `TauCeti.IsCayleySlice.mfderiv`. -/
@[simp]
theorem mfderiv_eq (h : IsCayleySlice j W ι) (t : T) :
    letI := h.chartedSpace
    _root_.mfderiv 𝓘(ℝ, W) 𝓘(ℝ, A) ι t = h.mfderiv t := by
  let _ := h.chartedSpace
  exact (h.hasMFDerivAt t).mfderiv

/-- **The derivative of the inclusion is injective** at every point. -/
theorem mfderiv_injective (h : IsCayleySlice j W ι) (t : T) :
    Function.Injective (h.mfderiv t) := by
  -- The derivative of the Cayley coordinate is a left inverse of `h.mfderiv t` on `W`.
  have h1 : HasFDerivAt (fun η : W ↦ cayleyCoord j (cayleyParam j η))
      (fderiv ℝ (cayleyCoord j) (ι t) ∘L h.mfderiv t) (h.coord t) := by
    have := (analyticAt_cayleyCoord (𝕜 := ℝ) (h.isUnit_add t)).differentiableAt.hasFDerivAt
    rw [← h.cayleyParam_coord t] at this ⊢
    exact this.comp (h.coord t) (h.hasFDerivAt_comp_subtypeL t)
  have h2 : HasFDerivAt (fun η : W ↦ cayleyCoord j (cayleyParam j η)) W.subtypeL (h.coord t) := by
    refine W.subtypeL.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [h.isOpenEmbedding_coord.isOpen_range.mem_nhds (mem_range_self t)] with η hη
    obtain ⟨s, rfl⟩ := hη
    rw [h.cayleyParam_coord, ← h.coe_coord, Submodule.subtypeL_apply]
  refine Function.Injective.of_comp (f := fderiv ℝ (cayleyCoord j) (ι t)) ?_
  rw [← ContinuousLinearMap.coe_comp, h1.unique h2]
  exact Subtype.val_injective

private theorem range_mfderiv_le (h : IsCayleySlice j W ι) (h₁ : IsCayleySlice j₁ W₁ ι) (t : T) :
    (h.mfderiv t).range ≤ (h₁.mfderiv t).range := by
  let _ := h.chartedSpace
  -- The coordinate at `j₁` is differentiable for the structure of `j`.
  have hc : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W₁) h₁.coord t :=
    (h₁.contMDiffAt_coord_comp (f := id) (m := 1)
      ((h.contMDiff.of_le le_top).contMDiffAt)).mdifferentiableAt one_ne_zero
  have hd := (h₁.hasFDerivAt_comp_subtypeL t).hasMFDerivAt.comp t hc.hasMFDerivAt
  have hι : (fun η : W₁ ↦ cayleyParam j₁ η) ∘ h₁.coord = ι := funext h₁.cayleyParam_coord
  rw [hι] at hd
  rw [hasMFDerivAt_unique (h.hasMFDerivAt t) hd]
  exact LinearMap.range_comp_le_range _ _

/-- **The tangent spaces of a Cayley slice.** If the inclusion `ι` is also a Cayley slice at its
point `ι t`, with a model `W₁` stable under left multiplication by `ι t`, then the image of the
tangent space at `t` in the algebra is `W₁`. -/
theorem range_mfderiv (h : IsCayleySlice j W ι) {t : T} (h₁ : IsCayleySlice (ι t) W₁ ι)
    (hW₁ : ∀ ζ ∈ W₁, ι t * ζ ∈ W₁) : (h.mfderiv t).range = W₁ := by
  have h0 : h₁.coord t = 0 := Subtype.ext <| by simp
  have happ (ζ : W₁) : h₁.mfderiv t ζ = ι t * ζ + ι t * ζ := by
    rw [IsCayleySlice.mfderiv, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h0,
      ZeroMemClass.coe_zero, fderiv_cayleyParam_zero_apply (h₁.mul_eq_neg_mul ζ.property),
      two_mul]
  refine (le_antisymm (h.range_mfderiv_le h₁ t) (h₁.range_mfderiv_le h t)).trans ?_
  ext Y
  refine ⟨?_, fun hY ↦ ⟨⟨-(1 / 2 : ℝ) • (ι t * Y), W₁.smul_mem _ (hW₁ Y hY)⟩, ?_⟩⟩
  · rintro ⟨ζ, rfl⟩
    exact happ ζ ▸ W₁.add_mem (hW₁ ζ ζ.property) (hW₁ ζ ζ.property)
  · refine (happ _).trans ?_
    rw [mul_smul_comm, ← mul_assoc, h.mul_self, neg_one_mul]
    module

end IsCayleySlice

end TauCeti
