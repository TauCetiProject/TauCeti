/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.AdditiveMartingale
public import TauCeti.Probability.BranchingRandomWalk.DerivativeMartingale
public import TauCeti.Probability.Moments.CenteredFiniteVariance
import TauCeti.Probability.ProductMeasure

/-!
# Normalizing a branching random walk to the boundary case

A measurable map `φ : ℝ → ℝ` acts on a family by replacing each displacement `x` by `φ x`, leaving
empty slots empty (`TauCeti.BranchingRandomWalk.mapFamily`), and on a realisation of the field by
doing so at every address (`TauCeti.BranchingRandomWalk.mapField`). This changes neither the
genealogy nor the number of children. The field law of the image family law is the image of the
field law, and the offspring intensity of the image law is the image of the offspring intensity.

For an affine map `φ z = t z + c`, a particle at position `x` in generation `n` is moved to
`t x + n c`. The Laplace transform of the image law is `m'(s) = e^{-sc} m(st)`, its tilted step
law is the image of `ν_{st}` under `φ`, and the weights correspond:
`w'ₙ(t x + n c) = w_{st, n}(x)`. Hence the additive martingale at the parameter `s` of the image
field is the additive martingale at `st` of the original one, realisation by realisation. When
`ν_{st}` has a first moment, the derivative martingale at `s` of the image field is likewise `t`
times the derivative martingale at `st` of the original one.

The *boundary case* (`TauCeti.BranchingRandomWalk.IsBoundaryCase`) of a branching random walk is
the normalization in which the mean number of children exceeds one, `m(1) = 1`, and the tilted
step law `ν₁` is centred with finite positive variance. In terms of the Laplace exponent
`ψ = log m`, the last two conditions say `ψ(1) = 0 = ψ'(1)`, where `ψ'(t) = -∫ x νₜ(dx)` is the
signed tilted moment.

Start instead from any supercritical family law, an admissible parameter `t` at which `νₜ` is
square integrable, and the critical relation `t ψ'(t) = ψ(t)`, that is
`t ∫ x νₜ(dx) + ψ(t) = 0`. Replacing every displacement `x` by `t x + ψ(t)` gives the
*normalized law* `TauCeti.BranchingRandomWalk.normalizedLaw L t`, which is in the boundary case
(`TauCeti.BranchingRandomWalk.isBoundaryCase_normalizedLaw`): the new expected weight is
`e^{-ψ(t)} m(t) = 1`, the new step is `t X + ψ(t)` for `X` of law `νₜ` and is centred by the
critical relation, and a zero variance would put every normalized displacement at zero, so that the
unit expected weight would be the mean number of children
(`TauCeti.BranchingRandomWalk.integral_sq_stepLaw_pos`). Moreover, unless the mean number of
children is one, the critical relation forces `t ≠ 0`
(`TauCeti.BranchingRandomWalk.ne_zero_of_mul_integral_stepLaw_add_logLaplace_eq_zero`): at `t = 0`
it would say that the mean number of children is one.

## Main definitions

* `TauCeti.BranchingRandomWalk.mapFamily φ f`, `TauCeti.BranchingRandomWalk.mapField φ ω`:
  apply `φ` to every displacement of a family, of a field.
* `TauCeti.BranchingRandomWalk.IsBoundaryCase L`: supercriticality, `m(1) = 1` and a centred tilted
  step law `ν₁` with finite positive variance.
* `TauCeti.BranchingRandomWalk.normalizedLaw L t`: the image of `L` under `x ↦ t x + ψ(t)` in
  every slot.

## Main statements

* `TauCeti.BranchingRandomWalk.fieldLaw_map_mapField`: the image of the field law is the field law
  of the image family law.
* `TauCeti.BranchingRandomWalk.childMeasure_mapFamily`: the point measure of the image family is
  the image of the point measure.
* `TauCeti.BranchingRandomWalk.intensity_map_mapFamily`: the offspring intensity of the image law
  is the image of the offspring intensity.
* `TauCeti.BranchingRandomWalk.position_mapField_affine`: after the affine change, a present
  particle of generation `n` at `x` sits at `t x + n c`.
* `TauCeti.BranchingRandomWalk.laplace_map_mapFamily_affine`,
  `TauCeti.BranchingRandomWalk.stepLaw_map_mapFamily_affine`: the Laplace transform and the tilted
  step law of the image law.
* `TauCeti.BranchingRandomWalk.additiveMartingale_mapField_affine`: the additive martingales of the
  two fields agree.
* `TauCeti.BranchingRandomWalk.derivativeMartingale_mapField_affine`: the derivative martingale at
  `s` of the image field is `t` times the original derivative martingale at `st`.
* `TauCeti.BranchingRandomWalk.isBoundaryCase_normalizedLaw`: the normalized law of a critical
  tilt is in the boundary case.
* `TauCeti.BranchingRandomWalk.stepLaw_normalizedLaw`,
  `TauCeti.BranchingRandomWalk.fieldLaw_normalizedLaw`,
  `TauCeti.BranchingRandomWalk.additiveMartingale_normalizedLaw`: its tilted step law is the image
  of `νₜ`, its field law is the image of the field law, and its additive martingale at one is the
  original additive martingale at `t`.
* `TauCeti.BranchingRandomWalk.derivativeMartingale_normalizedLaw`: its derivative martingale at
  one is `t` times the original derivative martingale at `t`.

## References

* J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*, Adv. in Appl.
  Probab. 36 (2004), §5.
* P. Boutaud and P. Maillard, *A revisited proof of the Seneta–Heyde norming for branching random
  walks under optimal assumptions*, arXiv:1902.05330v3, (1.1)–(1.2).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

/-! ### Changing the displacements -/

/-- The family obtained by replacing each displacement `x` by `φ x`; empty slots stay empty. -/
def mapFamily (φ : ℝ → ℝ) (f : Family) : Family := fun i ↦ (f i).map φ

/-- The field obtained by replacing each displacement `x` of the family at every address by
`φ x`. -/
def mapField (φ : ℝ → ℝ) (ω : Environment) : Environment := fun u ↦ mapFamily φ (ω u)

@[simp] theorem mapFamily_apply (φ : ℝ → ℝ) (f : Family) (i : ℕ) :
    mapFamily φ f i = (f i).map φ := (rfl)

@[simp] theorem mapField_apply (φ : ℝ → ℝ) (ω : Environment) (u : Address) :
    mapField φ ω u = mapFamily φ (ω u) := (rfl)

@[simp] theorem subtree_mapField (φ : ℝ → ℝ) (ω : Environment) (u : Address) :
    subtree (mapField φ ω) u = mapField φ (subtree ω u) := by
  ext v : 1
  simp

@[fun_prop]
theorem measurable_mapFamily {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable (mapFamily φ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have h : Measurable fun o : Option ℝ ↦ o.map φ :=
    Option.measurable_iff.2 (Option.measurable_some.comp hφ)
  exact h.comp (measurable_pi_apply i)

@[fun_prop]
theorem measurable_mapField {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable (mapField φ) :=
  measurable_pi_iff.2 fun u ↦ (measurable_mapFamily hφ).comp (measurable_pi_apply u)

/-- Changing the displacements does not change the number of children. -/
@[simp] theorem numChildren_mapFamily (φ : ℝ → ℝ) (f : Family) :
    numChildren (mapFamily φ f) = numChildren f := by
  simp [numChildren_def]

/-- Changing the displacements does not change which addresses are present. -/
@[simp] theorem present_mapField (φ : ℝ → ℝ) (ω : Environment) (u : Address) :
    Present (mapField φ ω) u ↔ Present ω u := by
  induction u generalizing ω with
  | nil => simp
  | cons i v ih => simp [ih]

@[simp] theorem generation_mapField (φ : ℝ → ℝ) (n : ℕ) (ω : Environment) :
    generation n (mapField φ ω) = generation n ω := by
  ext u
  simp

variable {L : Measure Family}

/-- **The field of the image law.** Changing the displacements of a field with law `fieldLaw L`
gives a field with the field law of the image family law. -/
theorem fieldLaw_map_mapField {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (fieldLaw L).map (mapField φ) = fieldLaw (L.map (mapFamily φ)) := by
  rw [fieldLaw_def, fieldLaw_def]
  exact TauCeti.MeasureTheory.Measure.infinitePi_map_pi' (fun _ : Address ↦ L)
    fun _ ↦ measurable_mapFamily hφ

/-- The mean number of children is unchanged by a change of the displacements. -/
theorem lintegral_numChildren_map_mapFamily {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L.map (mapFamily φ) = ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L := by
  rw [lintegral_map (by fun_prop) (measurable_mapFamily hφ)]
  simp

/-- The point measure of a family with changed displacements is the image of the point measure of
the original family. -/
theorem childMeasure_mapFamily {φ : ℝ → ℝ} (hφ : Measurable φ) (f : Family) :
    childMeasure (mapFamily φ f) = (childMeasure f).map φ := by
  refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
  rw [lintegral_map hG hφ, lintegral_childMeasure, lintegral_childMeasure]
  congr 1 with i
  cases h : f i <;> simp [h]

/-- Sums over the children of a family of the image law are sums of the composed function over the
children of a family of the original law. -/
theorem lintegral_tsum_elim_map_mapFamily {φ : ℝ → ℝ} (hφ : Measurable φ) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ f, ∑' i, (f i).elim 0 G ∂L.map (mapFamily φ) =
      ∫⁻ f, ∑' i, (f i).elim 0 (fun x ↦ G (φ x)) ∂L := by
  have hm : Measurable fun f : Family ↦ ∑' i, (f i).elim 0 G :=
    Measurable.tsum fun i ↦ (Option.measurable_elim 0 hG).comp (measurable_pi_apply i)
  rw [lintegral_map hm (measurable_mapFamily hφ)]
  congr 1 with f
  rw [← lintegral_childMeasure, ← lintegral_childMeasure, childMeasure_mapFamily hφ,
    lintegral_map hG hφ]

/-- **The offspring intensity of the image law** is the image of the offspring intensity. -/
theorem intensity_map_mapFamily {φ : ℝ → ℝ} (hφ : Measurable φ) :
    intensity (L.map (mapFamily φ)) = (intensity L).map φ := by
  refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
  rw [lintegral_intensity hG.aemeasurable, lintegral_tsum_elim_map_mapFamily hφ hG,
    lintegral_map hG hφ, lintegral_intensity (g := fun x ↦ G (φ x)) (hG.comp hφ).aemeasurable]

/-! ### Affine changes of the displacements -/

/-- After replacing every displacement `x` by `t x + c`, a present particle of generation `n` at
position `x` sits at `t x + n c`. -/
theorem position_mapField_affine (t c : ℝ) {ω : Environment} {u : Address} (hu : Present ω u) :
    position (mapField (fun z ↦ t * z + c) ω) u = t * position ω u + u.length * c := by
  induction u generalizing ω with
  | nil => simp
  | cons i v ih =>
    rw [present_cons] at hu
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hu.2.1
    rw [position_cons, position_cons, subtree_mapField, ih hu.2.2]
    simp only [mapField_apply, mapFamily_apply, hx, Option.map_some, Option.getD_some,
      List.length_cons]
    push_cast
    ring

/-- After replacing every displacement `x` by `t x + c`, the population of generation `n` is the
image of the original one under `x ↦ t x + n c`. -/
theorem population_mapField_affine (t c : ℝ) (n : ℕ) (ω : Environment) :
    population n (mapField (fun z ↦ t * z + c) ω) =
      (population n ω).map fun x ↦ t * x + n * c := by
  refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
  rw [lintegral_map hG (by fun_prop), lintegral_population, lintegral_population,
    generation_mapField]
  congr 1 with u
  by_cases hu : u ∈ generation n ω
  · simp only [indicator_of_mem hu]
    rw [position_mapField_affine t c (mem_generation.1 hu).2, (mem_generation.1 hu).1]
  · simp [indicator_of_notMem hu]

/-- The Laplace transform after the affine change `x ↦ t x + c` is `m'(s) = e^{-sc} m(st)`. -/
theorem laplace_map_mapFamily_affine (t c s : ℝ) :
    laplace (L.map (mapFamily fun z ↦ t * z + c)) s =
      ENNReal.ofReal (Real.exp (-s * c)) * laplace L (s * t) := by
  rw [laplace_def, intensity_map_mapFamily (by fun_prop), lintegral_map (by fun_prop)
    (by fun_prop), laplace_def, ← lintegral_const_mul _ (by fun_prop)]
  congr 1 with x
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

/-- After the affine change `x ↦ t x + c`, the weight at the parameter `s` of a particle of
generation `n` at `t x + n c` is the original weight at `st` of a particle at `x`. -/
theorem weight_map_mapFamily_affine (t c s : ℝ) (n : ℕ) (x : ℝ) :
    weight (L.map (mapFamily fun z ↦ t * z + c)) s n (t * x + n * c) = weight L (s * t) n x := by
  set a := ENNReal.ofReal (Real.exp (-s * c))
  have ha0 : a ^ n ≠ 0 := pow_ne_zero n (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hatop : a ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hexp : ENNReal.ofReal (Real.exp (-s * (t * x + n * c))) =
      a ^ n * ENNReal.ofReal (Real.exp (-(s * t) * x)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  rw [weight_def, weight_def, laplace_map_mapFamily_affine, hexp, mul_pow,
    ENNReal.mul_div_mul_left _ _ ha0 hatop]

/-- **The tilted step law after an affine change.** After replacing every displacement `x` by
`t x + c`, the tilted step law at the parameter `s` is the image of the original tilted step law at
`st` under `x ↦ t x + c`. -/
theorem stepLaw_map_mapFamily_affine (t c s : ℝ) :
    stepLaw (L.map (mapFamily fun z ↦ t * z + c)) s =
      (stepLaw L (s * t)).map fun z ↦ t * z + c := by
  refine Measure.ext_of_lintegral _ fun G hG ↦ ?_
  have hw := weight_map_mapFamily_affine (L := L) t c s 1
  simp only [Nat.cast_one, one_mul] at hw
  rw [lintegral_stepLaw s hG.aemeasurable,
    lintegral_tsum_elim_map_mapFamily (by fun_prop) (by fun_prop), lintegral_map hG (by fun_prop),
    lintegral_stepLaw _ (by fun_prop)]
  simp only [hw]

/-- The total weight at the parameter `s` of generation `n` after the affine change `x ↦ t x + c`
is the original total weight at `st`. -/
theorem totalWeight_mapField_affine (t c s : ℝ) (n : ℕ) (ω : Environment) :
    totalWeight (L.map (mapFamily fun z ↦ t * z + c)) s n (mapField (fun z ↦ t * z + c) ω) =
      totalWeight L (s * t) n ω := by
  rw [totalWeight_def, population_mapField_affine, lintegral_map (by fun_prop) (by fun_prop),
    totalWeight_def]
  simp only [weight_map_mapFamily_affine]

/-- **The additive martingale after an affine change.** After replacing every displacement `x`
by `t x + c`, in the law and in the field alike, the additive martingale at the parameter `s` is
the original additive martingale at `st`. -/
theorem additiveMartingale_mapField_affine (t c s : ℝ) (n : ℕ) (ω : Environment) :
    additiveMartingale (L.map (mapFamily fun z ↦ t * z + c)) s n
        (mapField (fun z ↦ t * z + c) ω) =
      additiveMartingale L (s * t) n ω := by
  simp only [additiveMartingale_def, totalWeight_mapField_affine]

/-- At a parameter `s` such that `st` is admissible and `ν_{st}` has a first moment, the tilted step
law at `s` after the affine change `x ↦ t x + c` has mean `t ∫ x ν_{st}(dx) + c`. -/
theorem integral_stepLaw_map_mapFamily_affine (t c s : ℝ) (ht : Admissible L (s * t))
    (hm : Integrable (fun y ↦ y) (stepLaw L (s * t))) :
    ∫ y, y ∂stepLaw (L.map (mapFamily fun z ↦ t * z + c)) s =
      t * ∫ y, y ∂stepLaw L (s * t) + c := by
  have : IsProbabilityMeasure (stepLaw L (s * t)) := isProbabilityMeasure_stepLaw ht
  rw [stepLaw_map_mapFamily_affine, integral_map (by fun_prop) (by fun_prop),
    integral_add (hm.const_mul t) (integrable_const _), integral_const_mul]
  simp

/-- After the affine change `x ↦ t x + c`, the derivative weight at the parameter `s` of a particle
of generation `n` at `t x + n c` is `t` times the original derivative weight at `st` of a particle
at `x`, provided `ν_{st}` has a first moment. Outside the admissible range both sides vanish from
generation one on. -/
theorem derivativeWeight_map_mapFamily_affine (t c s : ℝ)
    (hm : Integrable (fun y ↦ y) (stepLaw L (s * t))) (n : ℕ) (x : ℝ) :
    derivativeWeight (L.map (mapFamily fun z ↦ t * z + c)) s n (t * x + n * c) =
      t * derivativeWeight L (s * t) n x := by
  rw [derivativeWeight_def, derivativeWeight_def, weight_map_mapFamily_affine]
  by_cases ht : Admissible L (s * t)
  · rw [integral_stepLaw_map_mapFamily_affine t c s ht hm]
    ring
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, add_zero, sub_zero, mul_assoc]
  have hw : (weight L (s * t) n x).toReal = 0 := by
    rw [admissible_def, not_and_or, not_not, not_not] at ht
    rcases ht with h | h <;> simp [weight_def, h, hn.ne']
  rw [hw, mul_zero, mul_zero, mul_zero]

/-- **The derivative martingale after an affine change.** After replacing every displacement `x`
by `t x + c`, in the law and in the field alike, the derivative martingale at the parameter `s` is
`t` times the original derivative martingale at `st`, provided `ν_{st}` has a first moment. -/
theorem derivativeMartingale_mapField_affine (t c s : ℝ)
    (hm : Integrable (fun y ↦ y) (stepLaw L (s * t))) (n : ℕ) (ω : Environment) :
    derivativeMartingale (L.map (mapFamily fun z ↦ t * z + c)) s n
        (mapField (fun z ↦ t * z + c) ω) =
      t * derivativeMartingale L (s * t) n ω := by
  rw [derivativeMartingale_def, population_mapField_affine,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [derivativeWeight_map_mapFamily_affine t c s hm]
  rw [integral_const_mul, derivativeMartingale_def]

/-! ### The boundary case -/

/-- The *boundary case* of a branching random walk: the mean number of children exceeds one,
`m(1) = 1`, and the tilted step law `ν₁` is centred, square integrable and nondegenerate. With
`ψ = log m`, the conditions on `m` and `ν₁` are `ψ(1) = 0` and `ψ'(1) = -∫ x ν₁(dx) = 0`. This is
the case in which the derivative martingale is the signed sum `∑_{|u| = n} V(u) e^{-V(u)}`. -/
structure IsBoundaryCase (L : Measure Family) : Prop where
  /-- The mean number of children exceeds one. -/
  one_lt_lintegral_numChildren : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L
  /-- The expected sum of `e^{-Xᵢ}` over the children of a family is one. -/
  laplace_one : laplace L 1 = 1
  /-- The tilted step law `ν₁` is centred, with finite positive variance. -/
  centeredFiniteVariance : (stepLaw L 1).CenteredFiniteVariance

/-- In the boundary case the parameter one is admissible. -/
theorem IsBoundaryCase.admissible_one (hL : IsBoundaryCase L) : Admissible L 1 := by
  simp [admissible_def, hL.laplace_one]

/-- **Nondegeneracy of the tilted step law.** If `m(s)` is finite and is not the mean number of
children, a square integrable tilted step law `νₛ` has a positive second moment: a vanishing second
moment would put `νₛ`, hence the offspring intensity, at zero, and then `m(s)` would be the mean
number of children. -/
theorem integral_sq_stepLaw_pos {s : ℝ} (hs : laplace L s ≠ ∞) (hv : MemLp id 2 (stepLaw L s))
    (hN : laplace L s ≠ ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) : 0 < ∫ y, y ^ 2 ∂stepLaw L s := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ hN ?_
  have hzero : ∀ᵐ y ∂stepLaw L s, y = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hv.integrable_sq.congr (ae_of_all _ fun _ ↦ rfl))).1 h0.symm
    filter_upwards [this] with y hy
    simpa using hy
  rw [stepLaw_eq_withDensity, ae_withDensity_iff (measurable_weight s 1)] at hzero
  have hzero' : ∀ᵐ y ∂intensity L, y = 0 := by
    filter_upwards [hzero] with y hy
    exact hy (weight_pos hs 1 y).ne'
  rw [laplace_def, lintegral_congr_ae (g := fun _ ↦ 1) (hzero'.mono fun y hy ↦ by simp [hy]),
    lintegral_const, one_mul, intensity_univ]

variable (L) in
/-- The family law normalized at the parameter `t`: every displacement `x` of a family is replaced
by `t x + ψ(t)`, where `ψ(t) = log m(t)` is the Laplace exponent of the offspring intensity. -/
noncomputable def normalizedLaw (t : ℝ) : Measure Family :=
  L.map (mapFamily fun z ↦ t * z + logLaplace (intensity L) t)

theorem normalizedLaw_def (t : ℝ) :
    normalizedLaw L t = L.map (mapFamily fun z ↦ t * z + logLaplace (intensity L) t) := (rfl)

/-- The field law of the normalized law is the image of the field law under the normalization of
every displacement. -/
theorem fieldLaw_normalizedLaw (t : ℝ) :
    fieldLaw (normalizedLaw L t) =
      (fieldLaw L).map (mapField fun z ↦ t * z + logLaplace (intensity L) t) :=
  (fieldLaw_map_mapField (by fun_prop)).symm

/-- The tilted step law at one of the normalized law is the image of `νₜ` under
`x ↦ t x + ψ(t)`. -/
theorem stepLaw_normalizedLaw (t : ℝ) :
    stepLaw (normalizedLaw L t) 1 =
      (stepLaw L t).map fun z ↦ t * z + logLaplace (intensity L) t := by
  rw [normalizedLaw_def, stepLaw_map_mapFamily_affine, one_mul]

/-- The additive martingale at one of the normalized field is the additive martingale at `t` of the
original field. -/
theorem additiveMartingale_normalizedLaw (t : ℝ) (n : ℕ) (ω : Environment) :
    additiveMartingale (normalizedLaw L t) 1 n
        (mapField (fun z ↦ t * z + logLaplace (intensity L) t) ω) =
      additiveMartingale L t n ω := by
  rw [normalizedLaw_def, additiveMartingale_mapField_affine, one_mul]

/-- If `νₜ` has a first moment `μₜ`, the tilted step law at one of the normalized law has mean
`t μₜ + ψ(t)`. Outside the admissible range both tilted step laws vanish and `ψ(t) = 0`. -/
theorem integral_stepLaw_normalizedLaw {t : ℝ} (hm : Integrable (fun y ↦ y) (stepLaw L t)) :
    ∫ y, y ∂stepLaw (normalizedLaw L t) 1 =
      t * ∫ y, y ∂stepLaw L t + logLaplace (intensity L) t := by
  by_cases ht : Admissible L t
  · rw [← one_mul t] at ht hm
    rw [normalizedLaw_def, integral_stepLaw_map_mapFamily_affine _ _ _ ht hm, one_mul]
  rw [admissible_def, not_and_or, not_not, not_not] at ht
  have h0 : stepLaw L t = 0 := by
    rcases ht with h | h
    · simp [stepLaw_def, laplace_eq_zero_iff.1 h]
    · rw [stepLaw_def]
      exact tilted_of_not_integrable (mt integrable_exp_neg_mul_iff.1 (not_not.2 h))
  have hc : logLaplace (intensity L) t = 0 := by
    rcases ht with h | h <;> simp [logLaplace_intensity, h]
  simp [stepLaw_normalizedLaw, h0, hc]

/-- The derivative weights correspond under the normalization: a particle of generation `n` at
`t x + n ψ(t)` in the normalized field has `t` times the derivative weight at `t` of a particle at
`x` in the original field. -/
theorem derivativeWeight_normalizedLaw {t : ℝ} (hm : Integrable (fun y ↦ y) (stepLaw L t))
    (n : ℕ) (x : ℝ) :
    derivativeWeight (normalizedLaw L t) 1 n (t * x + n * logLaplace (intensity L) t) =
      t * derivativeWeight L t n x := by
  rw [← one_mul t] at hm
  rw [normalizedLaw_def, derivativeWeight_map_mapFamily_affine _ _ _ hm, one_mul]

/-- **The derivative martingale under the normalization.** If `νₜ` has a first moment, the
derivative martingale at one of the normalized field is `t` times the derivative martingale at `t`
of the original field. -/
theorem derivativeMartingale_normalizedLaw {t : ℝ} (hm : Integrable (fun y ↦ y) (stepLaw L t))
    (n : ℕ) (ω : Environment) :
    derivativeMartingale (normalizedLaw L t) 1 n
        (mapField (fun z ↦ t * z + logLaplace (intensity L) t) ω) =
      t * derivativeMartingale L t n ω := by
  rw [← one_mul t] at hm
  rw [normalizedLaw_def, derivativeMartingale_mapField_affine _ _ _ hm, one_mul]

/-- At an admissible parameter, the normalized law has `m(1) = e^{-ψ(t)} m(t) = 1`. -/
theorem laplace_normalizedLaw_one {t : ℝ} (ht : Admissible L t) :
    laplace (normalizedLaw L t) 1 = 1 := by
  rw [normalizedLaw_def, laplace_map_mapFamily_affine, one_mul, neg_one_mul, Real.exp_neg,
    ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ofReal_exp_logLaplace ht,
    ENNReal.inv_mul_cancel ht.laplace_ne_zero ht.laplace_ne_top]

/-- The mean number of children of the normalized law is the original one. -/
theorem lintegral_numChildren_normalizedLaw (t : ℝ) :
    ∫⁻ f, (numChildren f : ℝ≥0∞) ∂normalizedLaw L t = ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L :=
  lintegral_numChildren_map_mapFamily (by fun_prop)

/-- **A critical tilt is not zero.** If the mean number of children is not one and `t` is an
admissible parameter with `t ψ'(t) = ψ(t)`, written `t ∫ x νₜ(dx) + ψ(t) = 0`, then `t ≠ 0`: at
`t = 0` the relation would say `ψ(0) = 0`, that is, that the mean number of children is one. -/
theorem ne_zero_of_mul_integral_stepLaw_add_logLaplace_eq_zero
    (hN : ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L ≠ 1) {t : ℝ} (ht : Admissible L t)
    (hd : t * ∫ y, y ∂stepLaw L t + logLaplace (intensity L) t = 0) : t ≠ 0 := by
  rintro rfl
  rw [zero_mul, zero_add] at hd
  have h := exp_logLaplace ht
  rw [hd, Real.exp_zero, eq_comm, ENNReal.toReal_eq_one_iff, laplace_zero] at h
  exact hN h

/-- **Normalization to the boundary case.** Let the mean number of children exceed one, and let
`t` be an admissible parameter at which the tilted step law `νₜ` is square integrable and
`t ψ'(t) = ψ(t)`, written `t ∫ x νₜ(dx) + ψ(t) = 0`. Then replacing every displacement `x` by
`t x + ψ(t)` gives a family law in the boundary case. -/
theorem isBoundaryCase_normalizedLaw (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) {t : ℝ}
    (ht : Admissible L t) (hv : MemLp id 2 (stepLaw L t))
    (hd : t * ∫ y, y ∂stepLaw L t + logLaplace (intensity L) t = 0) :
    IsBoundaryCase (normalizedLaw L t) := by
  have : IsProbabilityMeasure (stepLaw L t) := isProbabilityMeasure_stepLaw ht
  set c := logLaplace (intensity L) t
  have hφ : Measurable fun z : ℝ ↦ t * z + c := by fun_prop
  have h1 := laplace_normalizedLaw_one ht
  have hmem : MemLp id 2 (stepLaw (normalizedLaw L t) 1) := by
    rw [stepLaw_normalizedLaw, memLp_map_measure_iff aestronglyMeasurable_id hφ.aemeasurable]
    exact (hv.const_mul t).add (memLp_const c)
  have hint : Integrable (fun y : ℝ ↦ y) (stepLaw L t) := hv.integrable one_le_two
  refine ⟨(lintegral_numChildren_normalizedLaw t).symm ▸ hN, h1, hmem, ?_, ?_⟩
  · rw [integral_stepLaw_normalizedLaw hint]
    exact hd
  · refine integral_sq_stepLaw_pos (h1 ▸ ENNReal.one_ne_top) hmem ?_
    rw [h1, lintegral_numChildren_normalizedLaw]
    exact hN.ne

end TauCeti.BranchingRandomWalk
