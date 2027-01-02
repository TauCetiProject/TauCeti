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

For a test function `a` on `G`, the tensor product `a ⊗ e_J` is an adelic test function. Integrating
a function that is right `J`-invariant in the finite variable against it is integrating against `a`
over `G`.

## Main definitions

* `TauCeti.AdelicTestFunction.finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight`: `F ↦ e_J * F` and `F ↦ F * e_J`.
* `TauCeti.AdelicTestFunction.levelTestFunction`: the adelic test function `a ⊗ e_J`.

## Main results

* `TauCeti.AdelicTestFunction.finiteIdempotentLeft_eq_self_iff`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight_eq_self_iff`: the fixed vectors are the
  `J`-invariant functions.
* `TauCeti.AdelicTestFunction.finiteIdempotentLeft_finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.finiteIdempotentRight_finiteIdempotentRight`: idempotence.
* `TauCeti.AdelicTestFunction.involution_finiteIdempotentLeft`,
  `TauCeti.AdelicTestFunction.involution_finiteIdempotentRight`: `(e_J * F)^* = F^* * e_J` and
  `(F * e_J)^* = e_J * F^*`, if the volumes of the Haar measure on `Gf` are real.
* `TauCeti.AdelicTestFunction.exists_finiteIdempotent_eq_self`: if `ν ≠ 0`, every adelic
  test function is fixed by the two projections of some `J`.
* `TauCeti.AdelicTestFunction.integral_levelTestFunction_smul`: the integral against `a ⊗ e_J` of a
  function on `G × Gf` that is constant on the sets `{g} × J`.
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

end Idempotent

/-- For a nonzero Haar measure on `Gf`, every adelic test function is fixed by the left and right
projections of some compact open subgroup. -/
theorem exists_finiteIdempotent_eq_self [NonarchimedeanGroup Gf] [WeaklyLocallyCompactSpace Gf]
    [T2Space Gf] {ν : HaarMeasureWithValues ℂ Gf} (hν : ν ≠ 0) (F : AdelicTestFunction I G Gf) :
    ∃ (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf)) (h : IsUnit (ν (J.toCompactOpens hJ))),
      finiteIdempotentLeft h F = F ∧ finiteIdempotentRight h F = F := by
  obtain ⟨J, hJ, h⟩ := exists_isCompact_openSubgroup_forall_toFunction_eq F
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  exact ⟨J, hJ, isUnit_iff_ne_zero.2
      (HaarMeasureWithValues.apply_toCompactOpens_ne_zero hJ (hasUnitProOrder_of_algebra ℚ) hν),
    (finiteIdempotentLeft_eq_self_iff _ F).2 fun u hu g x ↦ (h u hu g x).1,
    (finiteIdempotentRight_eq_self_iff _ F).2 fun u hu g x ↦ (h u hu g x).2⟩

/-! ### The test functions `a ⊗ e_J` -/

section LevelTestFunction

variable {J : OpenSubgroup Gf} {hJ : IsCompact (J : Set Gf)}

/-- The adelic test function `a ⊗ e_J`, for a test function `a` on `G` and the normalized indicator
`e_J` of a compact open subgroup `J` of `Gf`. -/
def levelTestFunction [SeparatelyContinuousMul Gf] {ν : HaarMeasureWithValues ℂ Gf}
    (hν : IsUnit (ν (J.toCompactOpens hJ))) (a : LieTestFunction I G) : AdelicTestFunction I G Gf :=
  a ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported

/-- `a ⊗ e_J` as a pure tensor. -/
theorem levelTestFunction_eq_tmul [SeparatelyContinuousMul Gf] {ν : HaarMeasureWithValues ℂ Gf}
    (hν : IsUnit (ν (J.toCompactOpens hJ))) (a : LieTestFunction I G) :
    levelTestFunction hν a =
      a ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported :=
  (rfl)

/-- The value of `a ⊗ e_J` at `(g, h)` is `a g * e_J h`. -/
@[simp]
theorem toFunction_levelTestFunction [SeparatelyContinuousMul Gf] {ν : HaarMeasureWithValues ℂ Gf}
    (hν : IsUnit (ν (J.toCompactOpens hJ))) (a : LieTestFunction I G) (p : G × Gf) :
    toFunction I G Gf (levelTestFunction hν a) p =
      a p.1 * (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported.val p.2 := by
  rw [levelTestFunction_eq_tmul, toFunction_tmul]

/-- **Integration against `a ⊗ e_J`.** If `Φ` is constant on the sets `{g} × J`, then its integral
against `a ⊗ e_J` over `G × Gf` is the integral of `Φ (·, 1)` against `a` over `G`. The normalized
indicator `e_J` is formed with the measure `m` on `Gf`. -/
theorem integral_levelTestFunction_smul [IsTopologicalGroup Gf] [T2Space Gf] [MeasurableSpace G]
    [MeasurableSpace Gf] [BorelSpace Gf] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] (μ : Measure G) [SFinite μ] {m : Measure Gf} [SFinite m]
    [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]
    (hm : IsUnit (HaarMeasureWithValues.ofMeasureRCLike ℂ m (J.toCompactOpens hJ)))
    (a : LieTestFunction I G) {Φ : G × Gf → V} (hΦ : ∀ g, ∀ u ∈ J, Φ (g, u) = Φ (g, 1)) :
    ∫ p, toFunction I G Gf (levelTestFunction hm a) p • Φ p ∂μ.prod m = ∫ g, a g • Φ (g, 1) ∂μ := by
  set e := (HeckeAlgebra.normalizedIndicator _ J hJ hm).toCompactlySupported
  have he : ∫ t, (e : LocallyConstant Gf ℂ) t ∂m = 1 := by
    rw [← HaarMeasureWithValues.integral_ofMeasureRCLike]
    exact HeckeAlgebra.integral_normalizedIndicator hm
  have hpt (p : Gf × G) : toFunction I G Gf (levelTestFunction hm a) p.swap • Φ p.swap =
      (e : LocallyConstant Gf ℂ) p.1 • a p.2 • Φ (p.2, 1) := by
    rw [toFunction_levelTestFunction, mul_comm, mul_smul, Prod.fst_swap, Prod.snd_swap]
    by_cases hp : p.1 ∈ J
    · rw [← hΦ _ _ hp, Prod.swap]
    · simp [e, hp]
  rw [← integral_prod_swap]
  simp_rw [hpt]
  rw [integral_prod_smul (fun t ↦ (e : LocallyConstant Gf ℂ) t) (fun g ↦ a g • Φ (g, 1)), he,
    one_smul]

end LevelTestFunction

end TauCeti.AdelicTestFunction
