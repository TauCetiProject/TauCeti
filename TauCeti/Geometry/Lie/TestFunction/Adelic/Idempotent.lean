/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Convolution
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator

/-!
# Finite idempotents acting on adelic test functions

Let `J` be a compact open subgroup of `Gf` of invertible volume and `e_J = ν(J)⁻¹ 1_J` its
normalized indicator. Convolution with `e_J` in the finite variable, on the left or on the right,
is a projection of `C_c^∞(G) ⊗ C_c^∞(Gf)` onto the test functions that are left, respectively
right, `J`-invariant in the finite variable. These operators are defined on the tensor product and
not as convolutions by an element of it: when `G` has positive dimension there is no function on
`G` that is a unit for convolution, so `1 ⊗ e_J` is not an adelic test function.

## Main definitions

* `TauCeti.AdelicTestFunction.finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight`: `F ↦ e_J * F` and `F ↦ F * e_J`.

## Main results

* `TauCeti.AdelicTestFunction.finiteIdempotentLeft_eq_self_iff`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight_eq_self_iff`: the fixed vectors are the
  `J`-invariant functions.
* `TauCeti.AdelicTestFunction.finiteIdempotentLeft_finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight_finiteIdempotentRight`: idempotence.
* `TauCeti.AdelicTestFunction.convolution_finiteIdempotentRight_left`:
  `(F * e_J) * F' = F * (e_J * F')`.
* `TauCeti.AdelicTestFunction.exists_finiteIdempotent_eq_self`: every adelic test function is fixed
  by the two projections of some `J`.
-/

public section

noncomputable section

open Function LocallyConstant MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf]

section Idempotent

variable [IsTopologicalGroup Gf] [T2Space Gf] {ν : HaarMeasureWithValues ℂ Gf}
  {J : OpenSubgroup Gf} {hJ : IsCompact (J : Set Gf)}
  (hν : IsUnit (ν (J.toCompactOpens hJ)))

/-- Left convolution `F ↦ e_J * F` by the normalized indicator of `J` in the finite variable. -/
def finiteIdempotentLeft : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  (ν.convolution (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported).lTensor _

/-- Right convolution `F ↦ F * e_J` by the normalized indicator of `J` in the finite variable. -/
def finiteIdempotentRight : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  (ν.convolution.flip (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported).lTensor _

@[simp]
theorem finiteIdempotentLeft_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    finiteIdempotentLeft hν (a ⊗ₜ[ℂ] f) = a ⊗ₜ[ℂ]
      ν.convolution (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported f :=
  (rfl)

@[simp]
theorem finiteIdempotentRight_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    finiteIdempotentRight hν (a ⊗ₜ[ℂ] f) = a ⊗ₜ[ℂ]
      ν.convolution f (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported :=
  (rfl)

/-- The slices of `e_J * F` are the products of `e_J` with the slices of `F`. -/
@[simp]
theorem finiteSlice_finiteIdempotentLeft (g : G) (F : AdelicTestFunction I G Gf) :
    finiteSlice I Gf g (finiteIdempotentLeft hν F) = ν.convolution
      (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported (finiteSlice I Gf g F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp only [finiteIdempotentLeft_tmul, finiteSlice_tmul, map_smul]
  | add F F' h h' => simp only [map_add, h, h']

/-- The slices of `F * e_J` are the products of the slices of `F` with `e_J`. -/
@[simp]
theorem finiteSlice_finiteIdempotentRight (g : G) (F : AdelicTestFunction I G Gf) :
    finiteSlice I Gf g (finiteIdempotentRight hν F) = ν.convolution (finiteSlice I Gf g F)
      (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    simp only [finiteIdempotentRight_tmul, finiteSlice_tmul, map_smul, LinearMap.smul_apply]
  | add F F' h h' => simp only [map_add, LinearMap.add_apply, h, h']

/-- `e_J * F = F` exactly when `F` is left `J`-invariant in the finite variable. -/
theorem finiteIdempotentLeft_eq_self_iff (F : AdelicTestFunction I G Gf) :
    finiteIdempotentLeft hν F = F ↔
      ∀ u ∈ J, ∀ g h, toFunction I G Gf F (g, u * h) = toFunction I G Gf F (g, h) := by
  have key (g : G) := HeckeAlgebra.normalizedIndicator_mul_eq_iff hν
    (.ofCompactlySupported (finiteSlice I Gf g F))
  simp only [HeckeAlgebra.ext_iff, HeckeAlgebra.toCompactlySupported_mul] at key
  constructor
  · intro hF u hu g h
    simpa only [finiteSlice_apply] using
      (key g).1 (by rw [← finiteSlice_finiteIdempotentLeft, hF]) u hu h
  · intro hF
    refine ext_finiteSlice fun g ↦ ?_
    rw [finiteSlice_finiteIdempotentLeft]
    exact (key g).2 fun u hu h ↦ by simpa only [finiteSlice_apply] using hF u hu g h

/-- `F * e_J = F` exactly when `F` is right `J`-invariant in the finite variable. -/
theorem finiteIdempotentRight_eq_self_iff (F : AdelicTestFunction I G Gf) :
    finiteIdempotentRight hν F = F ↔
      ∀ u ∈ J, ∀ g h, toFunction I G Gf F (g, h * u) = toFunction I G Gf F (g, h) := by
  have key (g : G) := HeckeAlgebra.mul_normalizedIndicator_eq_iff hν
    (.ofCompactlySupported (finiteSlice I Gf g F))
  simp only [HeckeAlgebra.ext_iff, HeckeAlgebra.toCompactlySupported_mul] at key
  constructor
  · intro hF u hu g h
    simpa only [finiteSlice_apply] using
      (key g).1 (by rw [← finiteSlice_finiteIdempotentRight, hF]) u hu h
  · intro hF
    refine ext_finiteSlice fun g ↦ ?_
    rw [finiteSlice_finiteIdempotentRight]
    exact (key g).2 fun u hu h ↦ by simpa only [finiteSlice_apply] using hF u hu g h

/-- `e_J * e_J = e_J` for the underlying functions. -/
private theorem convolution_normalizedIndicator_self :
    ν.convolution (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported
        (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported =
      (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported := by
  rw [← HeckeAlgebra.toCompactlySupported_mul,
    (HeckeAlgebra.isIdempotentElem_normalizedIndicator hν).eq]

/-- Left convolution by `e_J` is a projection. -/
@[simp]
theorem finiteIdempotentLeft_finiteIdempotentLeft (F : AdelicTestFunction I G Gf) :
    finiteIdempotentLeft hν (finiteIdempotentLeft hν F) = finiteIdempotentLeft hν F :=
  ext_finiteSlice fun g ↦ by
    simp only [finiteSlice_finiteIdempotentLeft]
    rw [← ν.convolution_assoc, convolution_normalizedIndicator_self]

/-- Right convolution by `e_J` is a projection. -/
@[simp]
theorem finiteIdempotentRight_finiteIdempotentRight (F : AdelicTestFunction I G Gf) :
    finiteIdempotentRight hν (finiteIdempotentRight hν F) = finiteIdempotentRight hν F :=
  ext_finiteSlice fun g ↦ by
    simp only [finiteSlice_finiteIdempotentRight]
    rw [ν.convolution_assoc, convolution_normalizedIndicator_self]

/-- Left and right convolution by finite idempotents commute: `e_J * (F * e_J') = (e_J * F) * e_J'`
for compact open subgroups `J` and `J'`. -/
theorem finiteIdempotentLeft_finiteIdempotentRight {J' : OpenSubgroup Gf}
    {hJ' : IsCompact (J' : Set Gf)} (hν' : IsUnit (ν (J'.toCompactOpens hJ')))
    (F : AdelicTestFunction I G Gf) :
    finiteIdempotentLeft hν (finiteIdempotentRight hν' F) =
      finiteIdempotentRight hν' (finiteIdempotentLeft hν F) :=
  ext_finiteSlice fun g ↦ by
    simp only [finiteSlice_finiteIdempotentLeft, finiteSlice_finiteIdempotentRight,
      ν.convolution_assoc]

/-! ### Finite idempotents and convolution -/

section Convolution

variable [Group G] [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- `e_J * (F * F') = (e_J * F) * F'`. -/
theorem finiteIdempotentLeft_convolution (F F' : AdelicTestFunction I G Gf) :
    finiteIdempotentLeft hν (convolution μ ν F F') =
      convolution μ ν (finiteIdempotentLeft hν F) F' := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b k =>
      simp only [convolution_tmul, finiteIdempotentLeft_tmul, ν.convolution_assoc]

/-- `(F * F') * e_J = F * (F' * e_J)`. -/
theorem finiteIdempotentRight_convolution (F F' : AdelicTestFunction I G Gf) :
    finiteIdempotentRight hν (convolution μ ν F F') =
      convolution μ ν F (finiteIdempotentRight hν F') := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b k =>
      simp only [convolution_tmul, finiteIdempotentRight_tmul, ν.convolution_assoc]

/-- `(F * e_J) * F' = F * (e_J * F')`. -/
theorem convolution_finiteIdempotentRight_left (F F' : AdelicTestFunction I G Gf) :
    convolution μ ν (finiteIdempotentRight hν F) F' =
      convolution μ ν F (finiteIdempotentLeft hν F') := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b k =>
      simp only [convolution_tmul, finiteIdempotentLeft_tmul, finiteIdempotentRight_tmul,
        ν.convolution_assoc]

/-- `(a ⊗ e_J) * (b ⊗ e_J) = (a * b) ⊗ e_J`. -/
theorem convolution_tmul_normalizedIndicator (a b : LieTestFunction I G) :
    convolution μ ν
        (a ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported)
        (b ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported) =
      LieTestFunction.convolution μ a b ⊗ₜ[ℂ]
        (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported := by
  rw [convolution_tmul, convolution_normalizedIndicator_self]

end Convolution

end Idempotent

/-- Every adelic test function is fixed by the left and right projections of some compact open
subgroup, when all compact open subgroups have invertible volume. -/
theorem exists_finiteIdempotent_eq_self [NonarchimedeanGroup Gf] [WeaklyLocallyCompactSpace Gf]
    [T2Space Gf] {ν : HaarMeasureWithValues ℂ Gf}
    (hν : ∀ (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf)), IsUnit (ν (J.toCompactOpens hJ)))
    (F : AdelicTestFunction I G Gf) :
    ∃ (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf)),
      finiteIdempotentLeft (hν J hJ) F = F ∧ finiteIdempotentRight (hν J hJ) F = F := by
  obtain ⟨J, hJ, h⟩ := exists_isCompact_openSubgroup_forall_toFunction_eq F
  exact ⟨J, hJ, (finiteIdempotentLeft_eq_self_iff _ F).2 fun u hu g x ↦ (h u hu g x).1,
    (finiteIdempotentRight_eq_self_iff _ F).2 fun u hu g x ↦ (h u hu g x).2⟩

end TauCeti.AdelicTestFunction
