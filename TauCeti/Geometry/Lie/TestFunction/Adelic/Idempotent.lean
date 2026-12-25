/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.FiniteConvolution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Involution
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator

/-!
# Finite idempotents acting on adelic test functions

Let `J` be a compact open subgroup of `Gf` of invertible volume and `e_J = ν(J)⁻¹ 1_J` its
normalized indicator. Convolution with `e_J` in the finite variable, on the left or on the right,
is a projection of `C_c^∞(G) ⊗ C_c^∞(Gf)` onto the test functions that are left, respectively
right, `J`-invariant in the finite variable. These operators are defined on the tensor product and
not as convolutions by an element of it: when `G` has positive dimension there is no function on
`G` that is a unit for convolution, so `1 ⊗ e_J` is not an adelic test function. They are the case
`k = e_J` of convolution by a test function `k` on `Gf`, whose compatibility with the convolution
of adelic test functions is proved in `TauCeti.Geometry.Lie.TestFunction.Adelic.FiniteConvolution`.

## Main definitions

* `TauCeti.AdelicTestFunction.finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight`: `F ↦ e_J * F` and `F ↦ F * e_J`.

## Main results

* `TauCeti.AdelicTestFunction.finiteIdempotentLeft_eq_self_iff`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight_eq_self_iff`: the fixed vectors are the
  `J`-invariant functions.
* `TauCeti.AdelicTestFunction.finiteIdempotentLeft_finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight_finiteIdempotentRight`: idempotence.
* `TauCeti.AdelicTestFunction.involution_finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.involution_finiteIdempotentRight`: `(e_J * F)^* = F^* * e_J` and
  `(F * e_J)^* = e_J * F^*`, if the volumes of the Haar measure on `Gf` are real.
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

/-- Left convolution `F ↦ e_J * F` by the normalized indicator of `J` in the finite variable, the
case `k = e_J` of `TauCeti.AdelicTestFunction.finiteConvolutionLeft`. -/
abbrev finiteIdempotentLeft : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  finiteConvolutionLeft ν (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported

/-- Right convolution `F ↦ F * e_J` by the normalized indicator of `J` in the finite variable, the
case `k = e_J` of `TauCeti.AdelicTestFunction.finiteConvolutionRight`. -/
abbrev finiteIdempotentRight : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  finiteConvolutionRight ν (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported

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
      (key g).1 (by rw [← finiteSlice_finiteConvolutionLeft, hF]) u hu h
  · intro hF
    refine ext_finiteSlice fun g ↦ ?_
    rw [finiteSlice_finiteConvolutionLeft]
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
      (key g).1 (by rw [← finiteSlice_finiteConvolutionRight, hF]) u hu h
  · intro hF
    refine ext_finiteSlice fun g ↦ ?_
    rw [finiteSlice_finiteConvolutionRight]
    exact (key g).2 fun u hu h ↦ by simpa only [finiteSlice_apply] using hF u hu g h

/-- Left convolution by `e_J` is a projection. -/
@[simp]
theorem finiteIdempotentLeft_finiteIdempotentLeft (F : AdelicTestFunction I G Gf) :
    finiteIdempotentLeft hν (finiteIdempotentLeft hν F) = finiteIdempotentLeft hν F := by
  rw [finiteConvolutionLeft_finiteConvolutionLeft,
    HeckeAlgebra.convolution_normalizedIndicator_self]

/-- Right convolution by `e_J` is a projection. -/
@[simp]
theorem finiteIdempotentRight_finiteIdempotentRight (F : AdelicTestFunction I G Gf) :
    finiteIdempotentRight hν (finiteIdempotentRight hν F) = finiteIdempotentRight hν F := by
  rw [finiteConvolutionRight_finiteConvolutionRight,
    HeckeAlgebra.convolution_normalizedIndicator_self]

section Involution

variable [Group G] [LieGroup I ∞ G] (hν' : ν.map (starRingEnd ℂ : ℂ →+ ℂ) = ν)

include hν'

/-- `(e_J * F)^* = F^* * e_J` for a Haar measure on `Gf` with real volumes. -/
theorem involution_finiteIdempotentLeft (F : AdelicTestFunction I G Gf) :
    involution I G Gf (finiteIdempotentLeft hν F) =
      finiteIdempotentRight hν (involution I G Gf F) := by
  rw [involution_finiteConvolutionLeft hν', HeckeAlgebra.involution_normalizedIndicator hν
    (by simpa [isSelfAdjoint_iff] using congrArg (· (J.toCompactOpens hJ)) hν')]

/-- `(F * e_J)^* = e_J * F^*` for a Haar measure on `Gf` with real volumes. -/
theorem involution_finiteIdempotentRight (F : AdelicTestFunction I G Gf) :
    involution I G Gf (finiteIdempotentRight hν F) =
      finiteIdempotentLeft hν (involution I G Gf F) := by
  rw [involution_finiteConvolutionRight hν', HeckeAlgebra.involution_normalizedIndicator hν
    (by simpa [isSelfAdjoint_iff] using congrArg (· (J.toCompactOpens hJ)) hν')]

end Involution

/-- `(a ⊗ e_J) * (b ⊗ e_J) = (a * b) ⊗ e_J`. -/
theorem convolution_tmul_normalizedIndicator [Group G] [LieGroup I ∞ G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (a b : LieTestFunction I G) :
    convolution μ ν
        (a ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported)
        (b ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported) =
      LieTestFunction.convolution μ a b ⊗ₜ[ℂ]
        (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported := by
  rw [convolution_tmul, HeckeAlgebra.convolution_normalizedIndicator_self]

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
