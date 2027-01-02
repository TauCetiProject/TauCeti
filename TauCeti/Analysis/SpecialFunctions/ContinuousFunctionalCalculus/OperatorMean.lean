/-
Copyright (c) 2026 The Tau Ceti contributors and the QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, QICLean contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.Topology.LimUnder

/-!
# Operator means and the weighted geometric mean

For a real function `f`, a strictly positive element `a` and a self-adjoint element `b` of a
unital algebra carrying a continuous functional calculus, the *operator mean*

`opMean f a b = √a * f(√a⁻¹ * b * √a⁻¹) * √a`

is the element obtained by applying `f` through the functional calculus to the congruence of `b`
by the inverse square root of `a`, and congruencing back. For positive definite matrices this is
the formula mean `A^{1/2} f(A^{-1/2} B A^{-1/2}) A^{1/2}` of Kubo and Ando. The *weighted
geometric mean* `wgm t a b` is the operator mean of the power function `x ↦ x ^ t`; for
nonnegative `b`, at weight `1 / 2` it is the geometric mean `TauCeti.geometricMean a b`.

The definition is phrased through Mathlib's `CFC.conjSqrt`, like `TauCeti.geometricMean`.

## Main declarations

* `TauCeti.opMean`: the operator mean of two elements for a real function `f`.
* `TauCeti.opMean_eq_sqrt_mul_mul`: the explicit square-root formula.
* `TauCeti.opMean_eq_cfc_sqrt_mul_mul`: for strictly positive `a`, the same formula with the
  square root and the inverse square root of `a` written through the real functional calculus.
* `TauCeti.opMean_nonneg`, `TauCeti.isSelfAdjoint_opMean`, `TauCeti.isStrictlyPositive_opMean`:
  positivity, self-adjointness and strict positivity.
* `TauCeti.opMean_const`, `TauCeti.opMean_id`, `TauCeti.opMean_zero_fun`: the operator means of
  a constant, the identity and the zero function; `TauCeti.opMean_congr_nonneg`: only the values
  of `f` on `[0, ∞)` matter for nonnegative `b`; `TauCeti.opMean_le_opMean`,
  `TauCeti.opMean_add`, `TauCeti.opMean_const_mul`, `TauCeti.opMean_neg`: monotonicity and linearity
  in `f`.
* `TauCeti.opMean_self`, `TauCeti.opMean_zero_right`: `opMean f a a = f 1 • a` and
  `opMean f a 0 = f 0 • a`.
* `TauCeti.opMean_const_add_mul`, `TauCeti.opMean_inv_const_add_mul_inv`: the weighted arithmetic
  and harmonic means are the operator means of `x ↦ r + s * x` and `x ↦ (r + s * x⁻¹)⁻¹`.
* `TauCeti.opMean_eq_opMean_iff`: for strictly positive `a`, the operator mean determines `f` on
  the spectrum of `√a⁻¹ * b * √a⁻¹`.
* `TauCeti.opMean_le_opMean_of_isStrictlyPositive`: for strictly positive `a` and `b`, the operator
  mean is monotone in a function continuous on `(0, ∞)`.
* `TauCeti.opMean_nonneg_of_isStrictlyPositive`: for strictly positive `a` and `b`, the operator
  mean is nonnegative as soon as `f` is nonnegative on `(0, ∞)`.
* `TauCeti.opMean_of_not_isUnit`: for a nonnegative nonunit `a`, the value is `f 0 • a`;
  `TauCeti.opMean_congr_of_isStrictlyPositive`: for strictly positive `a` and `b` only the values of
  `f` on `(0, ∞)` matter.
* `TauCeti.opMean_star_left_conjugate`: equivariance under invertible congruences.
* `TauCeti.opMean_swap`: exchanging strictly positive arguments replaces `f` by its transpose
  `x ↦ x * f x⁻¹`; `TauCeti.opMean_one_right` is the case `b = 1`, and `TauCeti.opMean_comm` the
  symmetry of the mean when `f` is its own transpose.
* `TauCeti.opMean_div_one_add`: the operator mean of `x ↦ x / (1 + x)` is the parallel sum
  `(a⁻¹ + b⁻¹)⁻¹`.
* `TauCeti.opMean_sqrt`: the operator mean of the square root is the geometric mean.
* `TauCeti.opMeanPSD`: the regularized operator mean of nonnegative elements, the limit of
  `opMean f (a + ε • 1) (b + ε • 1)` as `ε > 0` tends to `0`; `Filter.Tendsto.opMeanPSD_eq`
  computes it from a known limit.
* `ContinuousOn.opMean`, `IsStrictlyPositive.opMeanPSD_eq_opMean`: in a complete normed algebra
  with continuous star and isometric real functional calculus, for `f` continuous on `[0, ∞)`,
  the formula mean is continuous and agrees with the regularized mean for strictly positive
  first and nonnegative second arguments.
* `Set.EqOn.opMeanPSD_congr`: for nonnegative `b` only the values of `f` on `(0, ∞)` matter;
  `TauCeti.opMeanPSD_swap`: exchanging nonnegative arguments replaces `f` by its transpose;
  `TauCeti.opMeanPSD_self`, `TauCeti.opMeanPSD_const`, `LE.le.opMeanPSD_id`: the diagonal,
  constant functions and the identity function, for nonnegative `a`, singular or not.
  `TauCeti.opMeanPSD_const_add_mul` evaluates every affine function.
* `TauCeti.tendsto_opMean_add_smul_one_of_not_nonneg`, `TauCeti.opMeanPSD_of_not_nonneg`: if `a` is
  not nonnegative, the regularized means tend to `0`.
* `TauCeti.wgm`: the weighted geometric mean `a #ₜ b`.
* `TauCeti.wgm_zero`, `TauCeti.wgm_one`, `TauCeti.wgm_self`: the endpoint weights and the
  diagonal; `TauCeti.zero_wgm`, `TauCeti.one_wgm`, `TauCeti.wgm_zero_right`: the arguments `0`
  and `1`; `TauCeti.isSelfAdjoint_wgm`, `TauCeti.isStrictlyPositive_wgm`.
* `TauCeti.wgm_half_eq_geometricMean`: for nonnegative `b`, at weight `1 / 2` the weighted
  geometric mean is `TauCeti.geometricMean`.

## References

* F. Kubo and T. Ando, *Means of positive linear operators*, Math. Ann. **246** (1980), 205--224.
* B. Simon, *Loewner's theorem on monotone matrix functions*, Springer, 2019, (36.9), Prop. 37.5,
  Theorem 36.3 (parallel sum), Theorem 37.7 (transpose).
* The proofs of `TauCeti.opMean_star_left_conjugate` and `TauCeti.opMean_swap` adapt the proofs of
  `geomMean_star_conj` and `geomMean_comm` from AxiomMath/AreaLaw2D at
  `7768136b2e90d736e5de25a6d857b2ea4fdea7b2`,
  `AreaLawForMathlib/Analysis/Matrix/WeightedGeometricMean.lean`. That file credits QICLean at
  `5f76b263e3a1c418645102d90f7bef6b92f04cf3`.
-/

public section

noncomputable section

open CFC Filter Ring Topology

namespace TauCeti

variable {A : Type*} [PartialOrder A] [Ring A] [StarRing A] [TopologicalSpace A]
  [StarOrderedRing A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

variable {f : ℝ → ℝ} {a b : A}

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul A]

/-- The operator mean `opMean f a b = √a * f(√a⁻¹ * b * √a⁻¹) * √a` of two elements for a real
function `f`, where `f` acts through the continuous functional calculus. The intended range of the
definition is `a` strictly positive and `b` nonnegative; the value is `0` whenever `a` fails to
be nonnegative. -/
def opMean (f : ℝ → ℝ) (a b : A) : A := conjSqrt a (cfc f (conjSqrt a⁻¹ʳ b))

theorem opMean_def (f : ℝ → ℝ) (a b : A) :
    opMean f a b = conjSqrt a (cfc f (conjSqrt a⁻¹ʳ b)) := (rfl)

/-- Outside the intended range, the operator mean takes the junk value `0`. -/
theorem opMean_of_not_nonneg (f : ℝ → ℝ) (ha : ¬0 ≤ a) (b : A) : opMean f a b = 0 := by
  rw [opMean_def, conjSqrt_of_not_nonneg ha]

@[simp]
theorem zero_opMean (f : ℝ → ℝ) (b : A) : opMean f 0 b = 0 := by
  simp [opMean_def, conjSqrt_apply]

@[simp]
theorem opMean_zero_fun (a b : A) : opMean 0 a b = 0 := by
  rw [opMean_def, cfc_zero, map_zero]

@[simp]
theorem opMean_const_zero (a b : A) : opMean (fun _ ↦ 0) a b = 0 := by
  rw [opMean_def, cfc_const_zero, map_zero]

/-- The operator mean is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_opMean (f : ℝ → ℝ) (a b : A) : IsSelfAdjoint (opMean f a b) :=
  isSelfAdjoint_conjSqrt a IsSelfAdjoint.cfc

/-- The spectrum of the congruence of a nonnegative element lies in `[0, ∞)`. -/
private theorem spectrum_conjSqrt_subset_Ici (c : A) (hb : 0 ≤ b) :
    spectrum ℝ (conjSqrt c b) ⊆ Set.Ici 0 :=
  fun _ hx ↦ spectrum_nonneg_of_nonneg (conjSqrt_nonneg _ hb) hx

/-- The operator mean of a nonnegative element for a function that is nonnegative on `[0, ∞)`
is nonnegative. -/
theorem opMean_nonneg (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hb : 0 ≤ b := by cfc_tac) :
    0 ≤ opMean f a b :=
  conjSqrt_nonneg _ <| cfc_nonneg fun _ hx ↦ hf _ <| spectrum_conjSqrt_subset_Ici _ hb hx

/-- For nonnegative `b`, the operator mean depends only on the values of `f` on `[0, ∞)`. -/
theorem opMean_congr_nonneg {g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ici 0))
    (hb : 0 ≤ b := by cfc_tac) : opMean f a b = opMean g a b := by
  rw [opMean_def, opMean_def, cfc_congr (hfg.mono (spectrum_conjSqrt_subset_Ici _ hb))]

/-- For nonnegative `b`, the operator mean is monotone in a function continuous on `[0, ∞)`. -/
theorem opMean_le_opMean {g : ℝ → ℝ} (hfg : ∀ x, 0 ≤ x → f x ≤ g x)
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hb : 0 ≤ b := by cfc_tac) : opMean f a b ≤ opMean g a b := by
  have hs := spectrum_conjSqrt_subset_Ici a⁻¹ʳ hb
  exact conjSqrt_le_conjSqrt (cfc_mono (fun x hx ↦ hfg x (hs hx)) (hf.mono hs) (hg.mono hs))

/-- For nonnegative `b`, the operator mean is additive in functions continuous on `[0, ∞)`. -/
theorem opMean_add {g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ici 0)) (hb : 0 ≤ b := by cfc_tac) :
    opMean (fun x ↦ f x + g x) a b = opMean f a b + opMean g a b := by
  have hs := spectrum_conjSqrt_subset_Ici a⁻¹ʳ hb
  rw [opMean_def, opMean_def, opMean_def, cfc_add _ f g (hf.mono hs) (hg.mono hs), map_add]

/-- The operator mean commutes with scaling the function, for every function `f`. -/
theorem opMean_const_mul (r : ℝ) : opMean (fun x ↦ r * f x) a b = r • opMean f a b := by
  rw [opMean_def, opMean_def, ← map_smul]
  congr 1
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  by_cases hf : ContinuousOn f (spectrum ℝ (conjSqrt a⁻¹ʳ b))
  · exact cfc_const_mul r f _ hf
  -- Scaling by `r ≠ 0` preserves discontinuity, so both sides take the junk value `0`.
  have hrf : ¬ContinuousOn (fun x ↦ r * f x) (spectrum ℝ (conjSqrt a⁻¹ʳ b)) := fun h ↦
    hf <| (continuousOn_const.mul h).congr fun x _ ↦ (inv_mul_cancel_left₀ hr (f x)).symm
  rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ hrf, smul_zero]

/-- The operator mean of `-f` is the negative of that of `f`, for every function `f`. -/
theorem opMean_neg (f : ℝ → ℝ) (a b : A) : opMean (fun x ↦ -f x) a b = -opMean f a b := by
  simpa using opMean_const_mul (f := f) (a := a) (b := b) (-1)

/-- The regularized operator mean `opMeanPSD f a b` of nonnegative elements: the limit of
`opMean f (a + ε • 1) (b + ε • 1)` as `ε > 0` tends to `0`. It is meant for `f` for which this limit
exists; otherwise the value is arbitrary. -/
def opMeanPSD (f : ℝ → ℝ) (a b : A) : A :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ opMean f (a + ε • 1) (b + ε • 1)

theorem opMeanPSD_def (f : ℝ → ℝ) (a b : A) :
    opMeanPSD f a b = limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ opMean f (a + ε • 1) (b + ε • 1) := (rfl)

/-- The regularized operator mean is the limit of the means of `a + ε • 1` and `b + ε • 1`, whenever
that limit exists. -/
theorem _root_.Filter.Tendsto.opMeanPSD_eq [T2Space A] {c : A}
    (h : Tendsto (fun ε : ℝ ↦ opMean f (a + ε • 1) (b + ε • 1)) (𝓝[>] 0) (𝓝 c)) :
    opMeanPSD f a b = c := by
  rw [opMeanPSD_def, h.limUnder_eq]

@[simp]
theorem opMeanPSD_zero_fun [T2Space A] (a b : A) : opMeanPSD 0 a b = 0 := by
  apply Filter.Tendsto.opMeanPSD_eq
  simp only [opMean_zero_fun]
  exact tendsto_const_nhds

@[simp]
theorem opMeanPSD_const_zero [T2Space A] (a b : A) : opMeanPSD (fun _ ↦ 0) a b = 0 :=
  opMeanPSD_zero_fun a b

/-- If `a` is not nonnegative, the means of `a + ε • 1` and `b + ε • 1` tend to the junk value `0`
as `ε > 0` tends to `0`: they vanish for small `ε`. -/
theorem tendsto_opMean_add_smul_one_of_not_nonneg (f : ℝ → ℝ) (ha : ¬0 ≤ a) (b : A) :
    Tendsto (fun ε : ℝ ↦ opMean f (a + ε • 1) (b + ε • 1)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  by_contra hcon
  -- Otherwise `0 ≤ a + ε • 1` for arbitrarily small `ε > 0`, so `a` is self-adjoint with spectrum
  -- in `[0, ∞)`.
  have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ a + ε • (1 : A) := by
    refine (not_eventually.1 hcon).mono fun ε hε ↦ ?_
    by_contra h
    exact hε (opMean_of_not_nonneg f h _).symm
  have : StarModule ℝ A := starModule_of_cfc (p := IsSelfAdjoint)
  obtain ⟨ε, hε⟩ := hfreq.exists
  have hsa : IsSelfAdjoint a := by
    simpa using hε.isSelfAdjoint.sub (IsSelfAdjoint.smul (.all ε) (.one A))
  refine ha ((StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) a hsa).2 fun x hx ↦ ?_)
  have hlim : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((continuous_const_add x).tendsto 0).mono_left nhdsWithin_le_nhds
  refine isClosed_Ici.mem_of_frequently_of_tendsto (hfreq.mono fun ε hε ↦ ?_) hlim
  refine spectrum_nonneg_of_nonneg (𝕜 := ℝ) hε ?_
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.add_singleton_eq]
  exact Set.add_mem_add hx rfl

/-- If `a` is not nonnegative, the regularized operator mean takes the junk value `0`. -/
theorem opMeanPSD_of_not_nonneg [T2Space A] (f : ℝ → ℝ) (ha : ¬0 ≤ a) (b : A) :
    opMeanPSD f a b = 0 :=
  (tendsto_opMean_add_smul_one_of_not_nonneg f ha b).opMeanPSD_eq

/-- The weighted geometric mean `wgm t a b = a #ₜ b = √a * (√a⁻¹ * b * √a⁻¹) ^ t * √a`, the
operator mean of the power function `x ↦ x ^ t`. The intended range of the definition is `a`
strictly positive and `b` nonnegative. -/
def wgm (t : ℝ) (a b : A) : A := opMean (fun x ↦ x ^ t) a b

theorem wgm_def (t : ℝ) (a b : A) : wgm t a b = opMean (fun x ↦ x ^ t) a b := (rfl)

@[simp]
theorem wgm_nonneg (t : ℝ) (hb : 0 ≤ b := by cfc_tac) : 0 ≤ wgm t a b :=
  opMean_nonneg (fun _ hx ↦ Real.rpow_nonneg hx t) hb

/-- The weighted geometric mean is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_wgm (t : ℝ) (a b : A) : IsSelfAdjoint (wgm t a b) :=
  isSelfAdjoint_opMean _ a b

/-- Outside the intended range, the weighted geometric mean takes the junk value `0`. -/
theorem wgm_of_not_nonneg (t : ℝ) (ha : ¬0 ≤ a) (b : A) : wgm t a b = 0 :=
  opMean_of_not_nonneg _ ha b

@[simp]
theorem zero_wgm (t : ℝ) (b : A) : wgm t 0 b = 0 :=
  zero_opMean _ b

end SeparatelyContinuousMul

variable [IsSemitopologicalRing A] [T2Space A]

/-- The operator mean written out through square roots rather than through `CFC.conjSqrt`. -/
theorem opMean_eq_sqrt_mul_mul (f : ℝ → ℝ) (a b : A) :
    opMean f a b = sqrt a * cfc f ((sqrt a)⁻¹ʳ * b * (sqrt a)⁻¹ʳ) * sqrt a := by
  rw [opMean_def, conjSqrt_apply, conjSqrt_apply, sqrt_ringInverse]

/-- For strictly positive `a`, the operator mean is
`√a * f(a^{-1/2} * b * a^{-1/2}) * √a` with the square root `√a` and the inverse square root
`a^{-1/2}` of `a` both taken in the real functional calculus. -/
theorem opMean_eq_cfc_sqrt_mul_mul (f : ℝ → ℝ) (b : A)
    (ha : IsStrictlyPositive a := by cfc_tac) :
    opMean f a b = cfc Real.sqrt a *
      cfc f (cfc (fun x ↦ (√x)⁻¹) a * b * cfc (fun x ↦ (√x)⁻¹) a) * cfc Real.sqrt a := by
  have hsqrt : sqrt a = cfc Real.sqrt a := by
    rw [sqrt_eq_real_sqrt a ha.nonneg, cfcₙ_eq_cfc]
  have hinv : cfc (fun x ↦ (√x)⁻¹) a = (cfc Real.sqrt a)⁻¹ʳ :=
    cfc_inv _ _ fun _ hx ↦ (Real.sqrt_pos.2 (ha.spectrum_pos hx)).ne'
  rw [opMean_eq_sqrt_mul_mul, hinv, hsqrt]

@[simp]
theorem one_opMean (f : ℝ → ℝ) (b : A) : opMean f 1 b = cfc f b := by
  simp [opMean_def, conjSqrt_apply]

/-- The operator mean for a constant function `r` is `r • a`. -/
theorem opMean_const (r : ℝ) (ha : 0 ≤ a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean (fun _ ↦ r) a b = r • a := by
  rw [opMean_def, cfc_const r _ (isSelfAdjoint_conjSqrt a⁻¹ʳ hb), conjSqrt_algebraMap ha]

/-- The operator mean for the identity function is `b`. -/
theorem opMean_id (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean (fun x ↦ x) a b = b := by
  rw [opMean_def, cfc_id' ℝ _ (isSelfAdjoint_conjSqrt a⁻¹ʳ hb),
    conjSqrt_conjSqrt_ringInverse a b ha]

/-- For strictly positive `a` and `b`, the operator mean depends only on the values of `f` on
`(0, ∞)`. -/
theorem opMean_congr_of_isStrictlyPositive {g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ioi 0))
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean f a b = opMean g a b := by
  rw [opMean_def, opMean_def, cfc_congr (hfg.mono (spectrum_conjSqrt_ringInverse_subset_Ioi ha hb))]

/-- For strictly positive `a` and `b`, the operator mean is monotone in a function continuous on
`(0, ∞)`. -/
theorem opMean_le_opMean_of_isStrictlyPositive {g : ℝ → ℝ} (hfg : ∀ x, 0 < x → f x ≤ g x)
    (hf : ContinuousOn f (Set.Ioi 0)) (hg : ContinuousOn g (Set.Ioi 0))
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean f a b ≤ opMean g a b := by
  have hs := spectrum_conjSqrt_ringInverse_subset_Ioi ha hb
  exact conjSqrt_le_conjSqrt (cfc_mono (fun x hx ↦ hfg x (hs hx)) (hf.mono hs) (hg.mono hs))

/-- The operator mean of an affine function `x ↦ r + s * x` is `r • a + s • b`. At `r = 1 - t`,
`s = t` this is the weighted arithmetic mean. -/
theorem opMean_const_add_mul (r s : ℝ) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean (fun x ↦ r + s * x) a b = r • a + s • b := by
  have hX := isSelfAdjoint_conjSqrt a⁻¹ʳ hb
  rw [opMean_def, cfc_const_add r (fun x ↦ s * x) _ (by fun_prop) hX, cfc_const_mul_id s _ hX,
    map_add, map_smul, conjSqrt_algebraMap ha.nonneg, conjSqrt_conjSqrt_ringInverse a b ha]

/-- The operator mean of `x ↦ (r + s * x⁻¹)⁻¹`, for nonnegative weights `r` and `s`, is the
weighted harmonic mean `(r • a⁻¹ + s • b⁻¹)⁻¹` of strictly positive `a` and `b`. -/
theorem opMean_inv_const_add_mul_inv {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean (fun x ↦ (r + s * x⁻¹)⁻¹) a b = (r • a⁻¹ʳ + s • b⁻¹ʳ)⁻¹ʳ := by
  rcases (add_nonneg hr hs).eq_or_lt with hrs | hrs
  · -- both weights vanish, and so do both sides
    obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg_left hr hs).1 hrs.symm
    simp
  set X := conjSqrt a⁻¹ʳ b with hX_def
  have hX : IsStrictlyPositive X := isStrictlyPositive_conjSqrt_ringInverse ha hb
  have hinv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ X) :=
    continuousOn_inv₀.mono fun _ hx ↦ (hX.spectrum_pos hx).ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ s * x⁻¹) (spectrum ℝ X) := continuousOn_const.mul hinv
  have hne : ∀ x ∈ spectrum ℝ X, r + s * x⁻¹ ≠ 0 := fun x hx ↦ by
    have hx := inv_pos.2 (hX.spectrum_pos hx)
    rcases hr.eq_or_lt with rfl | hr
    · simpa using (mul_pos (by simpa using hrs) hx).ne'
    · exact (add_pos_of_pos_of_nonneg hr (mul_nonneg hs hx.le)).ne'
  have hcfc : cfc (fun x ↦ (r + s * x⁻¹)⁻¹) X = (algebraMap ℝ A r + s • X⁻¹ʳ)⁻¹ʳ := by
    rw [cfc_inv _ _ hne (continuousOn_const.add hcont) hX.isSelfAdjoint,
      cfc_const_add r _ _ hcont hX.isSelfAdjoint, cfc_const_mul s _ _ hinv,
      cfc_ringInverse_id X hX.isUnit hX.isSelfAdjoint]
  -- `X⁻¹ = √a * b⁻¹ * √a`, so conjugating it back by `√a⁻¹` gives `b⁻¹`
  have hback : conjSqrt a⁻¹ʳ (algebraMap ℝ A r + s • X⁻¹ʳ) = r • a⁻¹ʳ + s • b⁻¹ʳ := by
    rw [map_add, map_smul, hX_def, ringInverse_conjSqrt_ringInverse b ha,
      conjSqrt_algebraMap ha.ringInverse.nonneg, conjSqrt_ringInverse_conjSqrt a _ ha]
  rw [opMean_def, ← hX_def, hcfc, ← ringInverse_conjSqrt_ringInverse _ ha, hback]

/-- For strictly positive `a`, two functions continuous on the spectrum of `√a⁻¹ * b * √a⁻¹`
have the same operator mean iff they agree on that spectrum. -/
theorem opMean_eq_opMean_iff {g : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ (conjSqrt a⁻¹ʳ b)))
    (hg : ContinuousOn g (spectrum ℝ (conjSqrt a⁻¹ʳ b))) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsSelfAdjoint b := by cfc_tac) :
    opMean f a b = opMean g a b ↔ (spectrum ℝ (conjSqrt a⁻¹ʳ b)).EqOn f g := by
  refine ⟨fun h ↦ eqOn_of_cfc_eq_cfc ?_ hf hg (isSelfAdjoint_conjSqrt _ hb), fun h ↦ ?_⟩
  · simpa only [opMean_def, conjSqrt_ringInverse_conjSqrt a _ ha] using
      congrArg (conjSqrt a⁻¹ʳ) h
  · rw [opMean_def, opMean_def, cfc_congr h]

/-- The operator mean of a nonnegative element and `0` is `f 0 • a`. -/
@[simp]
theorem opMean_zero_right (f : ℝ → ℝ) (ha : 0 ≤ a := by cfc_tac) : opMean f a 0 = f 0 • a := by
  rw [opMean_def, map_zero, cfc_apply_zero, conjSqrt_algebraMap ha]

/-- The operator mean of a strictly positive element with itself is `f 1 • a`. -/
@[simp]
theorem opMean_self (f : ℝ → ℝ) (ha : IsStrictlyPositive a := by cfc_tac) :
    opMean f a a = f 1 • a := by
  rw [opMean_def, conjSqrt_ringInverse_self a ha, cfc_apply_one, conjSqrt_algebraMap ha.nonneg]

/-- The operator mean of the real square root is the geometric mean, for nonnegative `b`. -/
theorem opMean_sqrt (a : A) (hb : 0 ≤ b := by cfc_tac) :
    opMean Real.sqrt a b = geometricMean a b := by
  rw [opMean_def, geometricMean_def, sqrt_eq_real_sqrt _ (conjSqrt_nonneg _ hb), cfcₙ_eq_cfc]

/-- For a nonnegative nonunit first argument, the operator mean is that argument scaled by `f 0`,
independently of the second argument. -/
theorem opMean_of_not_isUnit (ha : ¬ IsUnit a) (hp : 0 ≤ a) (b : A) (f : ℝ → ℝ) :
    opMean f a b = f 0 • a := by
  rw [opMean_def, inverse_non_unit _ ha, conjSqrt_apply (c := (0 : A)), sqrt_zero,
    zero_mul, zero_mul, cfc_apply_zero, conjSqrt_algebraMap hp]

/-- For a nonnegative nonunit first argument, the weighted geometric mean is that argument
scaled by `0 ^ t`, independently of the second argument. -/
theorem wgm_of_not_isUnit (ha : ¬ IsUnit a) (hp : 0 ≤ a) (b : A) (t : ℝ) :
    wgm t a b = (0 : ℝ) ^ t • a :=
  opMean_of_not_isUnit ha hp b _

/-- An invertible congruence commutes with the operator mean, for every function `f`. The statement
also covers singular first arguments and the junk values of the functional calculus. -/
theorem opMean_star_left_conjugate (f : ℝ → ℝ) {x : A} (hx : IsUnit x) (a b : A) :
    opMean f (star x * a * x) (star x * b * x) = star x * opMean f a b * x := by
  set S := sqrt a with hS_def
  set T := sqrt (star x * a * x) with hT_def
  by_cases ha : IsStrictlyPositive a
  · obtain ⟨u, hpolar⟩ := hx.exists_unitary_mul_sqrt_star_left_conjugate ha
    have hwhite := hx.ringInverse_sqrt_mul_star_left_conjugate_mul_ringInverse_sqrt ha hpolar b
    rw [← hS_def, ← hT_def] at hpolar hwhite
    have hpolarStar : T * star (u : A) = star x * S := by
      simpa only [S, T, star_mul, star_sqrt] using congrArg star hpolar
    simp only [opMean_eq_sqrt_mul_mul, ← hS_def, ← hT_def, hwhite]
    let e := Unitary.conjStarAlgAut ℝ A (star u)
    rw [← Unitary.conjStarAlgAut_star_apply (S := ℝ) u]
    have he : Continuous (fun z : A => e z) := by
      simpa only [e, Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
        (continuous_mul_const (u : A)).comp (continuous_const_mul (star (u : A)))
    rw [cfc_eq_cfc_transfer (p := IsSelfAdjoint) (q := IsSelfAdjoint) e he
      (fun _ => (e.injective.isSelfAdjoint_apply_iff e).symm) f (e _), e.symm_apply_apply]
    simp only [e, Unitary.conjStarAlgAut_star_apply]
    calc
      _ = (T * star (u : A)) * cfc f (S⁻¹ʳ * b * S⁻¹ʳ) * ((u : A) * T) := by
        simp only [mul_assoc]
      _ = _ := by simp only [hpolar, hpolarStar, mul_assoc]
  · have hc : ¬ IsStrictlyPositive (star x * a * x) :=
      mt hx.isStrictlyPositive_star_left_conjugate_iff.1 ha
    by_cases ha₀ : 0 ≤ a
    · have hc₀ := star_left_conjugate_nonneg ha₀ x
      rw [opMean_of_not_isUnit (fun h => hc ⟨hc₀, h⟩) hc₀ _ _,
        opMean_of_not_isUnit (fun h => ha ⟨ha₀, h⟩) ha₀ _ _]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    · have hc₀ : ¬ 0 ≤ star x * a * x := mt hx.star_left_conjugate_nonneg_iff.1 ha₀
      rw [opMean_of_not_nonneg _ hc₀, opMean_of_not_nonneg _ ha₀, mul_zero, zero_mul]

/-- For strictly positive `a` and every function `f`, the operator mean of `a` and `1` is the
transpose `x ↦ x * f x⁻¹` applied to `a`. -/
theorem opMean_one_right (f : ℝ → ℝ) (ha : IsStrictlyPositive a := by cfc_tac) :
    opMean f a 1 = cfc (fun x ↦ x * f x⁻¹) a := by
  obtain ⟨u, rfl⟩ := ha.isUnit
  have hne : ∀ x ∈ spectrum ℝ (u : A), x ≠ 0 := fun x hx ↦ (ha.spectrum_pos hx).ne'
  have hinv : ContinuousOn (·⁻¹) (spectrum ℝ (u : A)) := continuousOn_inv₀.mono hne
  rw [opMean_def, conjSqrt_one _ ha.ringInverse.nonneg, Ring.inverse_unit]
  by_cases hf : ContinuousOn f ((·⁻¹) '' spectrum ℝ (u : A))
  · have hsqrt : ContinuousOn Real.sqrt (spectrum ℝ (u : A)) := by fun_prop
    have hfi : ContinuousOn (fun x ↦ f x⁻¹) (spectrum ℝ (u : A)) :=
      hf.comp hinv (Set.mapsTo_image _ _)
    rw [← cfc_comp_inv f u hf ha.isSelfAdjoint, conjSqrt_apply,
      sqrt_eq_real_sqrt _ ha.nonneg, cfcₙ_eq_cfc, ← cfc_mul _ _ _ hsqrt hfi,
      ← cfc_mul (fun x ↦ √x * f x⁻¹) _ _ (hsqrt.mul hfi) hsqrt]
    refine cfc_congr fun x hx ↦ ?_
    rw [mul_right_comm, Real.mul_self_sqrt (ha.spectrum_pos hx).le]
  -- The transpose is discontinuous as well, so both sides take the junk value `0`.
  have hsp : spectrum ℝ ((u⁻¹ : Aˣ) : A) = (·⁻¹) '' spectrum ℝ (u : A) := by
    rw [← spectrum.map_inv, Set.image_inv_eq_inv]
  have hg : ¬ContinuousOn (fun x ↦ x * f x⁻¹) (spectrum ℝ (u : A)) := fun hg ↦ hf <| by
    have hinv' : ContinuousOn (·⁻¹) ((·⁻¹) '' spectrum ℝ (u : A)) :=
      continuousOn_inv₀.mono <| Set.forall_mem_image.2 fun x hx ↦ inv_ne_zero (hne x hx)
    refine (continuousOn_id.mul (hg.comp hinv' ?_)).congr (Set.forall_mem_image.2 fun x hx ↦ ?_)
    · exact Set.mapsTo_image_iff.2 fun x hx ↦ by simpa using hx
    · simp [hne x hx]
  rw [cfc_apply_of_not_continuousOn _ hg, cfc_apply_of_not_continuousOn _ (hsp ▸ hf), map_zero]

/-- **The transpose of an operator mean.** For strictly positive `a` and `b` and every function `f`,
exchanging the arguments replaces `f` by its transpose `x ↦ x * f x⁻¹`. -/
theorem opMean_swap (f : ℝ → ℝ) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean f b a = opMean (fun x ↦ x * f x⁻¹) a b := by
  -- The congruence by `S = √a⁻¹` maps `a` to `1`, where `one_opMean` and `opMean_one_right` apply.
  set S := sqrt a⁻¹ʳ
  have hS : IsUnit S := ha.ringInverse.sqrt.isUnit
  have hs : star S = S := (sqrt_nonneg _).isSelfAdjoint.star_eq
  have hSa : star S * a * S = 1 := by
    simpa only [hs, S, conjSqrt_apply] using conjSqrt_ringInverse_self a ha
  have hc : IsStrictlyPositive (star S * b * S) :=
    hS.isStrictlyPositive_star_left_conjugate_iff.2 hb
  have h := opMean_one_right f hc
  rw [← one_opMean, ← hSa, opMean_star_left_conjugate f hS,
    opMean_star_left_conjugate _ hS] at h
  exact hS.star.mul_right_inj.mp (hS.mul_left_inj.mp h)

/-- The operator mean of a function equal to its own transpose on `(0, ∞)` is symmetric: if
`x * f x⁻¹ = f x` for all `x > 0`, then `opMean f a b = opMean f b a` for strictly positive `a`
and `b`. -/
theorem opMean_comm (hf : ∀ x, 0 < x → x * f x⁻¹ = f x)
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean f a b = opMean f b a := by
  rw [opMean_swap f ha hb]
  exact opMean_congr_of_isStrictlyPositive (fun x hx ↦ (hf x hx).symm) ha hb

/-- The operator mean of `x ↦ x / (1 + x)` is the parallel sum `(a⁻¹ + b⁻¹)⁻¹` of strictly positive
`a` and `b`. -/
theorem opMean_div_one_add (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) :
    opMean (fun x ↦ x / (1 + x)) a b = (a⁻¹ʳ + b⁻¹ʳ)⁻¹ʳ := by
  have h := opMean_inv_const_add_mul_inv zero_le_one zero_le_one ha hb
  rw [one_smul, one_smul] at h
  rw [← h]
  refine opMean_congr_of_isStrictlyPositive (fun x hx ↦ ?_) ha hb
  have hx : 0 < x := hx
  simp only [one_mul]
  field_simp
  exact add_comm x 1

/-- At weight `0` the weighted geometric mean of a nonnegative `a` and a self-adjoint `b` is
`a`. -/
@[simp]
theorem wgm_zero (ha : 0 ≤ a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    wgm 0 a b = a := by
  simp only [wgm_def, Real.rpow_zero, opMean_const 1 ha hb, one_smul]

/-- At weight `1` the weighted geometric mean of a strictly positive `a` and a self-adjoint `b`
is `b`. -/
@[simp]
theorem wgm_one (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    wgm 1 a b = b := by
  simp only [wgm_def, Real.rpow_one, opMean_id ha hb]

/-- The weighted geometric mean of `a` and `0` is `0`, at every nonzero weight. -/
@[simp]
theorem wgm_zero_right {t : ℝ} (ht : t ≠ 0) (a : A) : wgm t a 0 = 0 := by
  by_cases ha : 0 ≤ a
  · rw [wgm_def, opMean_zero_right _ ha, Real.zero_rpow ht, zero_smul]
  · exact wgm_of_not_nonneg t ha 0

@[simp]
theorem one_wgm (t : ℝ) (b : A) : wgm t 1 b = cfc (fun x : ℝ ↦ x ^ t) b :=
  one_opMean _ b

/-- The operator mean of strictly positive elements, for a function that is positive and
continuous on `(0, ∞)`, is strictly positive. -/
theorem isStrictlyPositive_opMean (hf : ∀ x, 0 < x → 0 < f x)
    (hfc : ContinuousOn f (Set.Ioi 0)) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) : IsStrictlyPositive (opMean f a b) := by
  have hc := isStrictlyPositive_conjSqrt_ringInverse ha hb
  rw [opMean_def, isStrictlyPositive_conjSqrt_iff a _ ha,
    cfc_isStrictlyPositive_iff _ _ (hfc.mono fun _ hx ↦ Set.mem_Ioi.2 (hc.spectrum_pos hx))
      hc.isSelfAdjoint]
  exact fun x hx ↦ hf x (hc.spectrum_pos hx)

/-- The operator mean of strictly positive elements, for a function that is nonnegative on `(0, ∞)`,
is nonnegative. -/
theorem opMean_nonneg_of_isStrictlyPositive (hf : ∀ x, 0 < x → 0 ≤ f x)
    (ha : IsStrictlyPositive a := by cfc_tac) (hb : IsStrictlyPositive b := by cfc_tac) :
    0 ≤ opMean f a b :=
  conjSqrt_nonneg _ <| cfc_nonneg fun x hx ↦
    hf x ((isStrictlyPositive_conjSqrt_ringInverse ha hb).spectrum_pos hx)

/-- The weighted geometric mean of strictly positive elements is strictly positive. -/
theorem isStrictlyPositive_wgm (t : ℝ) (ha : IsStrictlyPositive a := by cfc_tac)
    (hb : IsStrictlyPositive b := by cfc_tac) : IsStrictlyPositive (wgm t a b) :=
  isStrictlyPositive_opMean (fun _ hx ↦ Real.rpow_pos_of_pos hx t)
    (continuousOn_id.rpow_const fun _ hx ↦ .inl (Set.mem_Ioi.1 hx).ne') ha hb

/-- The weighted geometric mean of a strictly positive element with itself is that element, at
every weight. -/
@[simp]
theorem wgm_self (t : ℝ) (ha : IsStrictlyPositive a := by cfc_tac) : wgm t a a = a := by
  rw [wgm_def, opMean_self _ ha, Real.one_rpow, one_smul]

/-- At weight `1 / 2` the weighted geometric mean of `a` and a nonnegative `b` is the geometric
mean `TauCeti.geometricMean a b`. -/
theorem wgm_half_eq_geometricMean (a : A) (hb : 0 ≤ b := by cfc_tac) :
    wgm (1 / 2) a b = geometricMean a b := by
  have hf : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt := funext fun x ↦ (Real.sqrt_eq_rpow x).symm
  rw [wgm_def, hf, opMean_sqrt a hb]

/-! ### The regularized operator mean -/

/-- For nonnegative `b`, the regularized operator mean depends only on the values of `f` on
`(0, ∞)`. -/
theorem _root_.Set.EqOn.opMeanPSD_congr {g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Ioi 0))
    (hb : 0 ≤ b := by cfc_tac) : opMeanPSD f a b = opMeanPSD g a b := by
  by_cases ha : 0 ≤ a
  · rw [opMeanPSD_def, opMeanPSD_def]
    refine Filter.limUnder_congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact opMean_congr_of_isStrictlyPositive hfg (ha.isStrictlyPositive_add_smul_one hε)
      (hb.isStrictlyPositive_add_smul_one hε)
  · rw [opMeanPSD_of_not_nonneg f ha, opMeanPSD_of_not_nonneg g ha]

/-- For nonnegative `a` and `b` and every function `f`, exchanging the arguments of the regularized
operator mean replaces `f` by its transpose `x ↦ x * f x⁻¹`. -/
theorem opMeanPSD_swap (f : ℝ → ℝ) (ha : 0 ≤ a := by cfc_tac) (hb : 0 ≤ b := by cfc_tac) :
    opMeanPSD f b a = opMeanPSD (fun x ↦ x * f x⁻¹) a b := by
  rw [opMeanPSD_def, opMeanPSD_def]
  refine Filter.limUnder_congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact opMean_swap f (ha.isStrictlyPositive_add_smul_one hε)
    (hb.isStrictlyPositive_add_smul_one hε)

/-- The regularized operator mean of a nonnegative element with itself is `f 1 • a`. -/
@[simp]
theorem opMeanPSD_self (f : ℝ → ℝ) (ha : 0 ≤ a := by cfc_tac) : opMeanPSD f a a = f 1 • a := by
  refine Filter.Tendsto.opMeanPSD_eq (((tendsto_add_smul_one a).const_smul (f 1)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (opMean_self f (ha.isStrictlyPositive_add_smul_one hε)).symm

/-- The regularized operator mean for an affine function, including singular first arguments. -/
theorem opMeanPSD_const_add_mul (r s : ℝ) (ha : 0 ≤ a := by cfc_tac)
    (hb : IsSelfAdjoint b := by cfc_tac) :
    opMeanPSD (fun x ↦ r + s * x) a b = r • a + s • b := by
  have : StarModule ℝ A := starModule_of_cfc (p := IsSelfAdjoint)
  refine Filter.Tendsto.opMeanPSD_eq ((((tendsto_add_smul_one a).const_smul r).add
    ((tendsto_add_smul_one b).const_smul s)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (opMean_const_add_mul r s (ha.isStrictlyPositive_add_smul_one hε)
    (hb.add (.smul (.all ε) (.one A)))).symm

/-- The regularized operator mean for a constant function `r` is `r • a`. -/
theorem opMeanPSD_const (r : ℝ) (ha : 0 ≤ a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    opMeanPSD (fun _ ↦ r) a b = r • a := by
  simpa using opMeanPSD_const_add_mul r 0 ha hb

/-- The regularized operator mean for the identity function is `b`, also when `a` is singular. -/
theorem _root_.LE.le.opMeanPSD_id (ha : 0 ≤ a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) :
    opMeanPSD (fun x ↦ x) a b = b := by
  simpa using opMeanPSD_const_add_mul 0 1 ha hb

end TauCeti

section Continuity

open Set TauCeti

variable {A : Type*} [NormedRing A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
  [NormedAlgebra ℝ A] [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [ContinuousStar A] [CompleteSpace A] {f : ℝ → ℝ}

/-- For `f` continuous on `[0, ∞)`, the operator mean is jointly continuous in a strictly positive
first argument and a nonnegative second argument. -/
theorem ContinuousOn.opMean (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun p : A × A ↦ TauCeti.opMean f p.1 p.2)
      ({a | IsStrictlyPositive a} ×ˢ {b | 0 ≤ b}) := by
  let s : Set (A × A) := {a | IsStrictlyPositive a} ×ˢ {b | 0 ≤ b}
  have hs : ContinuousOn (fun p : A × A ↦ CFC.sqrt p.1) s :=
    continuousOn_sqrt.comp continuousOn_fst fun _ hp ↦ hp.1.nonneg
  have hi : ContinuousOn (fun p : A × A ↦ (CFC.sqrt p.1)⁻¹ʳ) s :=
    NormedRing.continuousOn_inverse.comp hs fun _ hp ↦ hp.1.sqrt.isUnit
  have hx : ContinuousOn (fun p : A × A ↦ conjSqrt p.1⁻¹ʳ p.2) s := by
    simp only [conjSqrt_apply, sqrt_ringInverse]
    exact (hi.mul continuousOn_snd).mul hi
  -- Extend across zero so the function is continuous on a neighborhood of every spectrum.
  have hg : Continuous fun x ↦ f (max 0 x) :=
    hf.comp_continuous (by fun_prop) fun x ↦ le_max_left 0 x
  have hc := hx.cfc_of_mem_nhdsSet (fun x ↦ f (max 0 x)) univ_mem
    (fun p hp ↦ (conjSqrt_nonneg _ hp.2).isSelfAdjoint) hg.continuousOn
  refine ((hs.mul hc).mul hs).congr fun p hp ↦ ?_
  have hfg : EqOn f (fun x ↦ f (max 0 x)) (Ici 0) := fun x hx ↦ by
    simp only [max_eq_right (mem_Ici.1 hx)]
  rw [opMean_congr_nonneg hfg hp.2, opMean_def, conjSqrt_apply, Pi.mul_apply, Pi.mul_apply]

/-- For a strictly positive first argument and a nonnegative second argument, regularization
preserves the operator mean of a function continuous on `[0, ∞)`. -/
theorem IsStrictlyPositive.opMeanPSD_eq_opMean {a b : A} (ha : IsStrictlyPositive a)
    (hb : 0 ≤ b) (hf : ContinuousOn f (Ici 0)) : opMeanPSD f a b = opMean f a b := by
  apply Filter.Tendsto.opMeanPSD_eq
  refine (hf.opMean (a, b) ⟨ha, hb⟩).tendsto.comp
    (f := fun ε : ℝ ↦ (a + ε • 1, b + ε • 1)) ?_
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_add_smul_one a).prodMk_nhds
    (tendsto_add_smul_one b), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ⟨ha.nonneg.isStrictlyPositive_add_smul_one hε,
    (hb.isStrictlyPositive_add_smul_one hε).nonneg⟩

end Continuity
