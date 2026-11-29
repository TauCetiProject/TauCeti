/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
import TauCeti.MeasureTheory.Integral.Bochner.Orbit

/-!
# Weak integrability and the weak set integrals of Dunford and Gelfand

A function `f : S → X` into a normed space is *weakly integrable* (`TauCeti.WeaklyIntegrable`)
when every scalar test `s ↦ x' (f s)`, for `x'` a continuous linear functional, is integrable. No
measurability of `f` itself is assumed. Weak integrability is the starting point of Pettis
integration: it already produces, for every set `A`, a functional on the dual, and the question
studied by Pettis integration is when this functional comes from a vector of `X`.

More generally, let a Banach space `Y` of tests act on `X` through
`ι : Y →L[𝕜] StrongDual 𝕜 X`, and assume that every scalar test `s ↦ ι y (f s)` is integrable.
The `τ(X, Y)`-set integral `TauCeti.weakSetIntegral f ι hf A : StrongDual 𝕜 Y` is the functional
`y ↦ ∫ s in A, ι y (f s) ∂μ`. Its boundedness is the closed graph theorem, packaged in the
scalar-evaluation operator `T_f = TauCeti.scalarEvalLp f ι _ : Y →L[𝕜] L¹(μ)`: the set integral
is the adjoint of `T_f` applied to the functional `u ↦ ∫ s in A, u s ∂μ` on scalar `L¹`
(`TauCeti.weakSetIntegral_eq_precomp`), and so its norm is at most `‖T_f‖`
(`TauCeti.norm_weakSetIntegral_le`). Two choices of tests are singled out:

* `Y = X*` with `ι` the identity gives the *Dunford set integral*
  `TauCeti.dunfordSetIntegral f hf A ∈ X**` of a weakly integrable function;
* for a function `g : S → Z*` into a dual space, `Y = Z` acting through the canonical embedding
  into the bidual gives the *weak-star set integral* `TauCeti.weakStarSetIntegral g hg A ∈ Z*`.

The file proves that the scalar tests determine the set integral uniquely
(`TauCeti.eq_weakSetIntegral_iff`), its linearity in `f`, its invariance under almost-everywhere
equality, its finite additivity and weak-star countable additivity in the set `A`, its behaviour
under restriction of the measure, under change of the tests along a bounded linear map
(in particular inclusion of a closed subspace of tests) and under bounded linear maps `T : X → W`
through the adjoint of the restricted adjoint of `T`. The Dunford and weak-star set integrals
inherit this API, with functoriality through the bidual map `T**` and through precomposition of
the values along `κ : V → Z` respectively. For an indicator `𝟙_B x` the value at `y`
is `μ(A ∩ B) ι y x`. For a Bochner integrable function the set integral is the functional induced
by the Bochner set integral (`TauCeti.weakSetIntegral_eq_flip_setIntegral`,
`TauCeti.dunfordSetIntegral_eq_inclusionInDoubleDual`,
`TauCeti.weakStarSetIntegral_eq_setIntegral`).

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Section 1.2.c and Examples 1.2.33–1.2.34.
* J. Diestel, J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter II, Section 3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝕜 S X W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {mS : MeasurableSpace S} {μ : Measure S} {f g : S → X}

section WeaklyIntegrable

variable (𝕜) in
/-- A function `f : S → X` is weakly integrable when every scalar test `s ↦ x' (f s)`, for
`x' ∈ X*`, is integrable. No measurability of `f` is required, and the exceptional sets of the
scalar tests may depend on the functional. -/
def WeaklyIntegrable (f : S → X) (μ : Measure S := by volume_tac) : Prop :=
  ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ

/-- Unfolding lemma for `TauCeti.WeaklyIntegrable`. -/
theorem weaklyIntegrable_def :
    WeaklyIntegrable 𝕜 f μ ↔ ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ :=
  Iff.rfl

/-- Each scalar test of a weakly integrable function is integrable. -/
theorem WeaklyIntegrable.integrable (hf : WeaklyIntegrable 𝕜 f μ) (x' : StrongDual 𝕜 X) :
    Integrable (fun s ↦ x' (f s)) μ :=
  hf x'

/-- A Bochner integrable function is weakly integrable. -/
theorem _root_.MeasureTheory.Integrable.weaklyIntegrable (hf : Integrable f μ) :
    WeaklyIntegrable 𝕜 f μ :=
  fun x' ↦ x'.integrable_comp hf

@[simp]
theorem weaklyIntegrable_zero : WeaklyIntegrable 𝕜 (0 : S → X) μ :=
  (integrable_zero S X μ).weaklyIntegrable

theorem WeaklyIntegrable.add (hf : WeaklyIntegrable 𝕜 f μ) (hg : WeaklyIntegrable 𝕜 g μ) :
    WeaklyIntegrable 𝕜 (f + g) μ :=
  fun x' ↦ ((hf x').add (hg x')).congr (.of_forall fun s ↦ by simp)

theorem WeaklyIntegrable.neg (hf : WeaklyIntegrable 𝕜 f μ) : WeaklyIntegrable 𝕜 (-f) μ :=
  fun x' ↦ by simpa using (hf x').neg

theorem WeaklyIntegrable.sub (hf : WeaklyIntegrable 𝕜 f μ) (hg : WeaklyIntegrable 𝕜 g μ) :
    WeaklyIntegrable 𝕜 (f - g) μ :=
  fun x' ↦ ((hf x').sub (hg x')).congr (.of_forall fun s ↦ by simp)

theorem WeaklyIntegrable.const_smul (hf : WeaklyIntegrable 𝕜 f μ) (c : 𝕜) :
    WeaklyIntegrable 𝕜 (c • f) μ :=
  fun x' ↦ by simpa using (hf x').const_mul c

/-- Weak integrability is invariant under almost-everywhere equality. -/
theorem WeaklyIntegrable.congr (hf : WeaklyIntegrable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    WeaklyIntegrable 𝕜 g μ :=
  fun x' ↦ (hf x').congr (hfg.fun_comp x')

theorem WeaklyIntegrable.restrict (hf : WeaklyIntegrable 𝕜 f μ) (A : Set S) :
    WeaklyIntegrable 𝕜 f (μ.restrict A) :=
  fun x' ↦ (hf x').restrict

/-- The image of a weakly integrable function under a bounded linear map is weakly
integrable. -/
theorem WeaklyIntegrable.continuousLinearMap_comp (hf : WeaklyIntegrable 𝕜 f μ)
    (T : X →L[𝕜] W) : WeaklyIntegrable 𝕜 (fun s ↦ T (f s)) μ :=
  fun w' ↦ hf (w'.comp T)

end WeaklyIntegrable

section SetIntegral

variable {Y Z V : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
  {ι : Y →L[𝕜] StrongDual 𝕜 X} {A B : Set S}

/-- The `τ(X, Y)`-set integral of `f` over `A`: for a Banach space `Y` acting on `X` through
`ι : Y →L[𝕜] StrongDual 𝕜 X` such that every scalar test `s ↦ ι y (f s)` is integrable, the
bounded functional `y ↦ ∫ s in A, ι y (f s) ∂μ` on `Y` (`TauCeti.weakSetIntegral_apply`). It is
the orbitwise integral `TauCeti.orbitIntegralCLM` over `μ.restrict A` of the field
`s ↦ ι.flip (f s)`, and equals the adjoint of the scalar-evaluation operator
`TauCeti.scalarEvalLp` applied to integration over `A` on scalar `L¹`
(`TauCeti.weakSetIntegral_eq_precomp`). -/
def weakSetIntegral (f : S → X) (ι : Y →L[𝕜] StrongDual 𝕜 X)
    (hf : ∀ y, Integrable (fun s ↦ ι y (f s)) μ) (A : Set S) : StrongDual 𝕜 Y :=
  orbitIntegralCLM (μ := μ.restrict A) (fun s ↦ ι.flip (f s)) fun y ↦ by
    simpa using (hf y).restrict

variable {hf : ∀ y, Integrable (fun s ↦ ι y (f s)) μ}
  {hg : ∀ y, Integrable (fun s ↦ ι y (g s)) μ}

/-- The value of the `τ(X, Y)`-set integral at a test `y` is the scalar set integral of
`s ↦ ι y (f s)`. -/
@[simp]
theorem weakSetIntegral_apply (A : Set S) (y : Y) :
    weakSetIntegral f ι hf A y = ∫ s in A, ι y (f s) ∂μ := by
  simp only [weakSetIntegral, orbitIntegralCLM_apply, ContinuousLinearMap.flip_apply]

/-- The scalar tests determine the `τ(X, Y)`-set integral: a functional on `Y` is the set integral
exactly when its value at every test `y` is the scalar set integral of `s ↦ ι y (f s)`. -/
theorem eq_weakSetIntegral_iff {φ : StrongDual 𝕜 Y} :
    φ = weakSetIntegral f ι hf A ↔ ∀ y, φ y = ∫ s in A, ι y (f s) ∂μ := by
  rw [weakSetIntegral, eq_orbitIntegralCLM_iff]
  simp only [ContinuousLinearMap.flip_apply]

/-- The `τ(X, Y)`-set integral is the adjoint of the scalar-evaluation operator
`T_f : Y → L¹(μ)` applied to the functional `u ↦ ∫ s in A, u s ∂μ` on scalar `L¹`. -/
theorem weakSetIntegral_eq_precomp :
    weakSetIntegral f ι hf A =
      ContinuousLinearMap.precomp 𝕜
        (scalarEvalLp f ι fun y ↦ memLp_one_iff_integrable.2 (hf y))
        ((L1.integralCLM' 𝕜).comp (LpToLpRestrictCLM S 𝕜 𝕜 μ 1 A)) := by
  ext y
  rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, weakSetIntegral_apply, ← L1.integral_eq',
    L1.integral_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 A (scalarEvalLp f ι
      (fun y ↦ memLp_one_iff_integrable.2 (hf y)) y),
    ae_restrict_of_ae (coeFn_scalarEvalLp (hf := fun y ↦ memLp_one_iff_integrable.2 (hf y)) y)]
    with s h₁ h₂
  rw [h₁, h₂]

/-- The `τ(X, Y)`-set integral has norm at most the norm of the scalar-evaluation operator
`T_f : Y → L¹(μ)`. -/
theorem norm_weakSetIntegral_le :
    ‖weakSetIntegral f ι hf A‖ ≤
      ‖scalarEvalLp f ι fun y ↦ memLp_one_iff_integrable.2 (hf y)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  set T := scalarEvalLp f ι fun y ↦ memLp_one_iff_integrable.2 (hf y)
  calc ‖weakSetIntegral f ι hf A y‖ = ‖∫ s in A, T y s ∂μ‖ := by
        rw [weakSetIntegral_apply]
        exact congrArg _ (integral_congr_ae (ae_restrict_of_ae (coeFn_scalarEvalLp y).symm))
    _ ≤ ∫ s in A, ‖T y s‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖T y s‖ ∂μ := setIntegral_le_integral (L1.integrable_coeFn _).norm
        (.of_forall fun _ ↦ norm_nonneg _)
    _ = ‖T y‖ := (L1.norm_eq_integral_norm _).symm
    _ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y

/-- The `τ(X, Y)`-set integral only depends on the scalar tests up to almost-everywhere
equality. -/
theorem weakSetIntegral_congr (hfg : ∀ y, (fun s ↦ ι y (f s)) =ᵐ[μ] fun s ↦ ι y (g s)) :
    weakSetIntegral f ι hf A = weakSetIntegral g ι hg A :=
  orbitIntegralCLM_congr _ _ _ _ fun y ↦ ae_restrict_of_ae (hfg y)

/-- The `τ(X, Y)`-set integral is invariant under almost-everywhere equality of functions. -/
theorem weakSetIntegral_congr_ae (hfg : f =ᵐ[μ] g) :
    weakSetIntegral f ι hf A = weakSetIntegral g ι hg A :=
  weakSetIntegral_congr fun y ↦ hfg.fun_comp (ι y)

/-- The `τ(X, Y)`-set integral is additive in the function. -/
theorem weakSetIntegral_add :
    weakSetIntegral (f + g) ι (fun y ↦ ((hf y).add (hg y)).congr (.of_forall fun s ↦ by simp)) A =
      weakSetIntegral f ι hf A + weakSetIntegral g ι hg A := by
  ext y
  simp only [weakSetIntegral_apply, _root_.add_apply, Pi.add_apply, map_add]
  exact integral_add (hf y).integrableOn (hg y).integrableOn

/-- The `τ(X, Y)`-set integral commutes with negation of the function. -/
theorem weakSetIntegral_neg :
    weakSetIntegral (μ := μ) (-f) ι (fun y ↦ by simpa using (hf y).neg) A =
      -weakSetIntegral f ι hf A := by
  ext y
  simp only [weakSetIntegral_apply, _root_.neg_apply, Pi.neg_apply, map_neg]
  exact integral_neg _

/-- The `τ(X, Y)`-set integral is subtractive in the function. -/
theorem weakSetIntegral_sub :
    weakSetIntegral (f - g) ι (fun y ↦ ((hf y).sub (hg y)).congr (.of_forall fun s ↦ by simp)) A =
      weakSetIntegral f ι hf A - weakSetIntegral g ι hg A := by
  ext y
  simp only [weakSetIntegral_apply, _root_.sub_apply, Pi.sub_apply, map_sub]
  exact integral_sub (hf y).integrableOn (hg y).integrableOn

/-- The `τ(X, Y)`-set integral is homogeneous in the function. -/
theorem weakSetIntegral_smul (c : 𝕜) :
    weakSetIntegral (μ := μ) (c • f) ι (fun y ↦ by simpa using (hf y).const_mul c) A =
      c • weakSetIntegral f ι hf A := by
  ext y
  simp only [weakSetIntegral_apply, _root_.smul_apply, Pi.smul_apply, map_smul,
    smul_eq_mul]
  exact integral_const_mul c _

/-- The `τ(X, Y)`-set integral of the zero function vanishes. -/
@[simp]
theorem weakSetIntegral_zero :
    weakSetIntegral (μ := μ) (0 : S → X) ι (fun y ↦ by simp) A = 0 := by
  ext y
  simp

/-- The `τ(X, Y)`-set integral over the empty set vanishes. -/
@[simp]
theorem weakSetIntegral_empty : weakSetIntegral f ι hf ∅ = 0 := by
  ext y
  simp

/-- The `τ(X, Y)`-set integral is finitely additive in the set. -/
theorem weakSetIntegral_union (hAB : Disjoint A B) (hB : MeasurableSet B) :
    weakSetIntegral f ι hf (A ∪ B) = weakSetIntegral f ι hf A + weakSetIntegral f ι hf B := by
  ext y
  simp only [weakSetIntegral_apply, _root_.add_apply]
  exact setIntegral_union hAB hB (hf y).integrableOn (hf y).integrableOn

/-- The `τ(X, Y)`-set integral is countably additive in the set for the weak-star topology: its
values at a test `y` on a disjoint sequence of measurable sets sum to its value on the union. -/
theorem hasSum_weakSetIntegral_iUnion_apply {ι' : Type*} [Countable ι'] {A : ι' → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Function.onFun Disjoint A)) (y : Y) :
    HasSum (fun i ↦ weakSetIntegral f ι hf (A i) y) (weakSetIntegral f ι hf (⋃ i, A i) y) := by
  simp only [weakSetIntegral_apply]
  exact hasSum_integral_iUnion hA hAd (hf y).integrableOn

/-- Restricting the measure to a measurable set `B` replaces the set `A` of integration by
`A ∩ B`. -/
theorem weakSetIntegral_restrict (hB : MeasurableSet B) :
    weakSetIntegral f ι (fun y ↦ (hf y).restrict (s := B)) A = weakSetIntegral f ι hf (A ∩ B) := by
  ext y
  simp only [weakSetIntegral_apply, Measure.restrict_restrict' hB]

/-- For an indicator function `𝟙_B x` with `B` measurable, the value of the `τ(X, Y)`-set integral
over `A` at a test `y` is `μ(A ∩ B) ι y x`. -/
theorem weakSetIntegral_indicator_const_apply (hB : MeasurableSet B) (x : X)
    (hfx : ∀ y, Integrable (fun s ↦ ι y (B.indicator (fun _ ↦ x) s)) μ) (y : Y) :
    weakSetIntegral (B.indicator fun _ ↦ x) ι hfx A y = μ.real (A ∩ B) • ι y x := by
  have h : (fun s ↦ ι y (B.indicator (fun _ ↦ x) s)) = B.indicator fun _ ↦ ι y x := by
    ext s
    by_cases hs : s ∈ B <;> simp [hs]
  rw [weakSetIntegral_apply, h, integral_indicator_const _ hB, measureReal_restrict_apply hB,
    inter_comm]

/-- Changing the tests along a bounded linear map `κ : Z → Y` composes the `τ(X, Y)`-set integral
with `κ`. For `κ` the inclusion of a closed subspace of tests, this relates the two set integrals
by restriction of functionals. -/
theorem weakSetIntegral_comp (κ : Z →L[𝕜] Y) :
    weakSetIntegral (μ := μ) f (ι.comp κ) (fun z ↦ by simpa using hf (κ z)) A =
      (weakSetIntegral f ι hf A).comp κ := by
  ext z
  simp

/-- Functoriality along a bounded linear map `T : X → W`. Let `V` act on `W` through `ι'`, and
let `κ : V → Y` describe the adjoint of `T` on these tests, `ι (κ v) = ι' v ∘ T`. Then the
`τ(W, V)`-set integral of `T ∘ f` is the adjoint of `κ` applied to the `τ(X, Y)`-set integral
of `f`. -/
theorem weakSetIntegral_continuousLinearMap_comp (T : X →L[𝕜] W)
    (ι' : V →L[𝕜] StrongDual 𝕜 W) (κ : V →L[𝕜] Y) (hκ : ∀ v, ι (κ v) = (ι' v).comp T) :
    weakSetIntegral (μ := μ) (fun s ↦ T (f s)) ι' (fun v ↦ by simpa [hκ] using hf (κ v)) A =
      (weakSetIntegral f ι hf A).comp κ := by
  ext v
  simp [hκ]

/-- For a Bochner integrable function, the `τ(X, Y)`-set integral is the functional
`y ↦ ι y (∫ s in A, f s ∂μ)` induced by the Bochner set integral. -/
theorem weakSetIntegral_eq_flip_setIntegral [NormedSpace ℝ X] [CompleteSpace X]
    (hfi : Integrable f μ) : weakSetIntegral f ι hf A = ι.flip (∫ s in A, f s ∂μ) := by
  ext y
  rw [weakSetIntegral_apply, ContinuousLinearMap.flip_apply]
  exact (ι y).integral_comp_comm hfi.integrableOn

end SetIntegral

section Dunford

/-- The Dunford set integral of a weakly integrable function `f : S → X` over `A`: the functional
`x' ↦ ∫ s in A, x' (f s) ∂μ` in the bidual `X**`. It is the `τ(X, X*)`-set integral. -/
def dunfordSetIntegral (f : S → X) (hf : WeaklyIntegrable 𝕜 f μ) (A : Set S) :
    StrongDual 𝕜 (StrongDual 𝕜 X) :=
  weakSetIntegral f (.id 𝕜 (StrongDual 𝕜 X)) (fun x' ↦ by simpa using hf.integrable x') A

variable {hf : WeaklyIntegrable 𝕜 f μ} {A : Set S}

/-- The Dunford set integral is the `τ(X, X*)`-set integral, with the identity as tests. -/
theorem dunfordSetIntegral_eq_weakSetIntegral :
    dunfordSetIntegral f hf A =
      weakSetIntegral (μ := μ) f (.id 𝕜 (StrongDual 𝕜 X)) (fun x' ↦ by simpa using hf.integrable x')
        A :=
  (rfl)

/-- The value of the Dunford set integral at `x' ∈ X*` is the scalar set integral of
`s ↦ x' (f s)`. -/
@[simp]
theorem dunfordSetIntegral_apply (x' : StrongDual 𝕜 X) :
    dunfordSetIntegral f hf A x' = ∫ s in A, x' (f s) ∂μ := by
  simp [dunfordSetIntegral_eq_weakSetIntegral]

/-- The scalar tests determine the Dunford set integral: a functional on `X*` is the Dunford set
integral exactly when its value at every `x'` is the scalar set integral of `s ↦ x' (f s)`. -/
theorem eq_dunfordSetIntegral_iff {φ : StrongDual 𝕜 (StrongDual 𝕜 X)} :
    φ = dunfordSetIntegral f hf A ↔ ∀ x', φ x' = ∫ s in A, x' (f s) ∂μ :=
  eq_weakSetIntegral_iff

variable {hg : WeaklyIntegrable 𝕜 g μ} {B : Set S}

/-- The Dunford set integral only depends on the scalar tests up to almost-everywhere
equality. -/
theorem dunfordSetIntegral_congr
    (hfg : ∀ x' : StrongDual 𝕜 X, (fun s ↦ x' (f s)) =ᵐ[μ] fun s ↦ x' (g s)) :
    dunfordSetIntegral f hf A = dunfordSetIntegral g hg A :=
  weakSetIntegral_congr hfg

/-- The Dunford set integral is invariant under almost-everywhere equality of functions. -/
theorem dunfordSetIntegral_congr_ae (hfg : f =ᵐ[μ] g) :
    dunfordSetIntegral f hf A = dunfordSetIntegral g hg A :=
  weakSetIntegral_congr_ae hfg

/-- The Dunford set integral is additive in the function. -/
theorem dunfordSetIntegral_add :
    dunfordSetIntegral (f + g) (hf.add hg) A =
      dunfordSetIntegral f hf A + dunfordSetIntegral g hg A :=
  weakSetIntegral_add

/-- The Dunford set integral commutes with negation of the function. -/
theorem dunfordSetIntegral_neg : dunfordSetIntegral (-f) hf.neg A = -dunfordSetIntegral f hf A :=
  weakSetIntegral_neg

/-- The Dunford set integral is subtractive in the function. -/
theorem dunfordSetIntegral_sub :
    dunfordSetIntegral (f - g) (hf.sub hg) A =
      dunfordSetIntegral f hf A - dunfordSetIntegral g hg A :=
  weakSetIntegral_sub

/-- The Dunford set integral is homogeneous in the function. -/
theorem dunfordSetIntegral_smul (c : 𝕜) :
    dunfordSetIntegral (c • f) (hf.const_smul c) A = c • dunfordSetIntegral f hf A :=
  weakSetIntegral_smul c

/-- The Dunford set integral of the zero function vanishes. -/
@[simp]
theorem dunfordSetIntegral_zero :
    dunfordSetIntegral (μ := μ) (0 : S → X) (weaklyIntegrable_zero (𝕜 := 𝕜)) A = 0 :=
  weakSetIntegral_zero

/-- The Dunford set integral over the empty set vanishes. -/
@[simp]
theorem dunfordSetIntegral_empty : dunfordSetIntegral f hf ∅ = 0 :=
  weakSetIntegral_empty

/-- The Dunford set integral is finitely additive in the set. -/
theorem dunfordSetIntegral_union (hAB : Disjoint A B) (hB : MeasurableSet B) :
    dunfordSetIntegral f hf (A ∪ B) = dunfordSetIntegral f hf A + dunfordSetIntegral f hf B :=
  weakSetIntegral_union hAB hB

/-- The Dunford set integral is countably additive in the set for the weak-star topology of
`X**`: its values at `x'` on a disjoint sequence of measurable sets sum to its value on the
union. -/
theorem hasSum_dunfordSetIntegral_iUnion_apply {ι' : Type*} [Countable ι'] {A : ι' → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Function.onFun Disjoint A))
    (x' : StrongDual 𝕜 X) :
    HasSum (fun i ↦ dunfordSetIntegral f hf (A i) x') (dunfordSetIntegral f hf (⋃ i, A i) x') :=
  hasSum_weakSetIntegral_iUnion_apply hA hAd x'

/-- Restricting the measure to a measurable set `B` replaces the set `A` of integration by
`A ∩ B`. -/
theorem dunfordSetIntegral_restrict (hB : MeasurableSet B) :
    dunfordSetIntegral f (hf.restrict B) A = dunfordSetIntegral f hf (A ∩ B) :=
  weakSetIntegral_restrict hB

/-- Functoriality along a bounded linear map `T : X → W`: the Dunford set integral of `T ∘ f` is
the bidual map `T**` applied to the Dunford set integral of `f`, that is, its composition with
the adjoint `w' ↦ w' ∘ T`. -/
theorem dunfordSetIntegral_continuousLinearMap_comp (T : X →L[𝕜] W) :
    dunfordSetIntegral (fun s ↦ T (f s)) (hf.continuousLinearMap_comp T) A =
      (dunfordSetIntegral f hf A).comp (ContinuousLinearMap.precomp 𝕜 T) :=
  weakSetIntegral_continuousLinearMap_comp T _ _ fun _ ↦ rfl

/-- For a Bochner integrable function, the Dunford set integral is the image of the Bochner set
integral under the canonical embedding of `X` into its bidual. -/
theorem dunfordSetIntegral_eq_inclusionInDoubleDual [NormedSpace ℝ X] [CompleteSpace X]
    (hfi : Integrable f μ) :
    dunfordSetIntegral f hf A = NormedSpace.inclusionInDoubleDual 𝕜 X (∫ s in A, f s ∂μ) := by
  ext x'
  rw [dunfordSetIntegral_apply, NormedSpace.dual_def]
  exact x'.integral_comp_comm hfi.integrableOn

end Dunford

section WeakStar

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
  {G : S → StrongDual 𝕜 Z} {A : Set S}

/-- The weak-star set integral of `G : S → Z*` over `A`, for `G` whose evaluations `s ↦ G s z`
at every `z ∈ Z` are integrable: the functional `z ↦ ∫ s in A, G s z ∂μ` in `Z*`. It is the
`τ(Z*, Z)`-set integral, with `Z` acting on `Z*` through the canonical embedding into the
bidual. -/
def weakStarSetIntegral (G : S → StrongDual 𝕜 Z) (hG : ∀ z, Integrable (fun s ↦ G s z) μ)
    (A : Set S) : StrongDual 𝕜 Z :=
  weakSetIntegral (μ := μ) G (NormedSpace.inclusionInDoubleDual 𝕜 Z) (fun z ↦ by simpa using hG z) A

variable {hG : ∀ z, Integrable (fun s ↦ G s z) μ}

/-- The weak-star set integral is the `τ(Z*, Z)`-set integral. -/
theorem weakStarSetIntegral_eq_weakSetIntegral :
    weakStarSetIntegral G hG A =
      weakSetIntegral (μ := μ) G (NormedSpace.inclusionInDoubleDual 𝕜 Z)
        (fun z ↦ by simpa using hG z) A :=
  (rfl)

/-- The value of the weak-star set integral at `z ∈ Z` is the scalar set integral of
`s ↦ G s z`. -/
@[simp]
theorem weakStarSetIntegral_apply (z : Z) :
    weakStarSetIntegral G hG A z = ∫ s in A, G s z ∂μ := by
  simp [weakStarSetIntegral_eq_weakSetIntegral]

/-- The evaluations determine the weak-star set integral: a functional on `Z` is the weak-star
set integral exactly when its value at every `z` is the scalar set integral of `s ↦ G s z`. -/
theorem eq_weakStarSetIntegral_iff {φ : StrongDual 𝕜 Z} :
    φ = weakStarSetIntegral G hG A ↔ ∀ z, φ z = ∫ s in A, G s z ∂μ :=
  eq_weakSetIntegral_iff

variable {H : S → StrongDual 𝕜 Z} {hH : ∀ z, Integrable (fun s ↦ H s z) μ} {B : Set S}

/-- The weak-star set integral only depends on the evaluations up to almost-everywhere
equality. -/
theorem weakStarSetIntegral_congr (hGH : ∀ z, (fun s ↦ G s z) =ᵐ[μ] fun s ↦ H s z) :
    weakStarSetIntegral G hG A = weakStarSetIntegral H hH A :=
  weakSetIntegral_congr hGH

/-- The weak-star set integral is invariant under almost-everywhere equality of functions. -/
theorem weakStarSetIntegral_congr_ae (hGH : G =ᵐ[μ] H) :
    weakStarSetIntegral G hG A = weakStarSetIntegral H hH A :=
  weakSetIntegral_congr_ae hGH

/-- The weak-star set integral is additive in the function. -/
theorem weakStarSetIntegral_add :
    weakStarSetIntegral (G + H) (fun z ↦ (hG z).add (hH z)) A =
      weakStarSetIntegral G hG A + weakStarSetIntegral H hH A :=
  weakSetIntegral_add

/-- The weak-star set integral commutes with negation of the function. -/
theorem weakStarSetIntegral_neg :
    weakStarSetIntegral (-G) (fun z ↦ (hG z).neg) A = -weakStarSetIntegral G hG A :=
  weakSetIntegral_neg

/-- The weak-star set integral is subtractive in the function. -/
theorem weakStarSetIntegral_sub :
    weakStarSetIntegral (G - H) (fun z ↦ (hG z).sub (hH z)) A =
      weakStarSetIntegral G hG A - weakStarSetIntegral H hH A :=
  weakSetIntegral_sub

/-- The weak-star set integral is homogeneous in the function. -/
theorem weakStarSetIntegral_smul (c : 𝕜) :
    weakStarSetIntegral (c • G) (fun z ↦ (hG z).const_mul c) A =
      c • weakStarSetIntegral G hG A :=
  weakSetIntegral_smul c

/-- The weak-star set integral of the zero function vanishes. -/
@[simp]
theorem weakStarSetIntegral_zero :
    weakStarSetIntegral (μ := μ) (0 : S → StrongDual 𝕜 Z) (fun _ ↦ integrable_zero _ _ _) A = 0 :=
  weakSetIntegral_zero

/-- The weak-star set integral over the empty set vanishes. -/
@[simp]
theorem weakStarSetIntegral_empty : weakStarSetIntegral G hG ∅ = 0 :=
  weakSetIntegral_empty

/-- The weak-star set integral is finitely additive in the set. -/
theorem weakStarSetIntegral_union (hAB : Disjoint A B) (hB : MeasurableSet B) :
    weakStarSetIntegral G hG (A ∪ B) = weakStarSetIntegral G hG A + weakStarSetIntegral G hG B :=
  weakSetIntegral_union hAB hB

/-- The weak-star set integral is countably additive in the set for the weak-star topology of
`Z*`: its values at `z` on a disjoint sequence of measurable sets sum to its value on the
union. -/
theorem hasSum_weakStarSetIntegral_iUnion_apply {ι' : Type*} [Countable ι'] {A : ι' → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Function.onFun Disjoint A)) (z : Z) :
    HasSum (fun i ↦ weakStarSetIntegral G hG (A i) z) (weakStarSetIntegral G hG (⋃ i, A i) z) :=
  hasSum_weakSetIntegral_iUnion_apply hA hAd z

/-- Restricting the measure to a measurable set `B` replaces the set `A` of integration by
`A ∩ B`. -/
theorem weakStarSetIntegral_restrict (hB : MeasurableSet B) :
    weakStarSetIntegral G (fun z ↦ (hG z).restrict (s := B)) A = weakStarSetIntegral G hG (A ∩ B) :=
  weakSetIntegral_restrict hB

/-- Precomposing the values of `G` with a bounded linear map `κ : V → Z` precomposes the
weak-star set integral with `κ`. -/
theorem weakStarSetIntegral_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [CompleteSpace V] (κ : V →L[𝕜] Z) :
    weakStarSetIntegral (μ := μ) (fun s ↦ (G s).comp κ) (fun v ↦ by simpa using hG (κ v)) A =
      (weakStarSetIntegral G hG A).comp κ := by
  ext v
  simp

/-- For a Bochner integrable function into a dual space, the weak-star set integral is the
Bochner set integral. -/
theorem weakStarSetIntegral_eq_setIntegral (hGi : Integrable G μ) :
    weakStarSetIntegral G hG A = ∫ s in A, G s ∂μ := by
  ext z
  rw [weakStarSetIntegral_apply, ContinuousLinearMap.integral_apply hGi.integrableOn]

end WeakStar

end TauCeti
