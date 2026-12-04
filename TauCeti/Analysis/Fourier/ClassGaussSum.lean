/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.ResidueClass
public import TauCeti.Topology.Algebra.Ring.Subring.ResidueClass
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Fourier.HermitianPhase
public import TauCeti.Analysis.Fourier.ResidueClass
import Mathlib.Tactic.NoncommRing

/-!
# Quadratic Gauss integrals over residue classes

For a subring `R` of a ring with a star operation, the class Gauss sum is
`∫_{x₀ + g R^ι} ψ(τ b (x* J x - α)) dx`, for a chosen product measure.
In a second countable Hausdorff topological ring with continuous star, for a
sigma-finite measure finite on compact sets, a compact subring and a continuous
character, the integrand is integrable and its integral varies continuously
with the frequency `b` and norm `α`.
Its absolute value is at most the `Measure.real` of the class, and its value at
frequency zero is exactly that real measure: the class volume when finite, and zero
when infinite. We also give conjugation and change-of-norm formulas.

The construction is useful for Fourier descriptions of local densities of hermitian
forms. The elementary API does not require `J` to be hermitian: that hypothesis
enters the differencing bound below and the density arguments built on it.

Weyl differencing bounds the Gauss sum itself. Writing `|G|²` as a double integral and
substituting `x' = x + d` with `d ∈ g R^ι`, the quadratic phase becomes, for hermitian `J` and
skew `b`, a constant times the linear character `x ↦ ψ(b (d* J) ⬝ᵥ x)`
(`AddChar.conj_mul_quadratic_add`). Its integral over the class vanishes as soon as it is
nontrivial on the lattice `g R^ι` (`Subring.setIntegral_addChar_dotProduct_residueClass_eq_zero`).
When `R` is self-dual for `ψ` and `J` has an inverse with entries in `R`, this nontriviality
holds unless `d` lies in the lattice `g w R^ι`, where `w` measures the denominators of
`g (star g) b`; hermitian invertibility of `J` alone does not suffice. Under these hypotheses,
those of `Subring.norm_setIntegral_addChar_quadratic_residueClass_sq_le`, the squared absolute
value of the class phase integral is at most the volume of `g w R^ι` times that of the class, for
any translation-invariant, sigma-finite measure on `ι → A` that is finite on compact sets. For the
product of normalized Haar measures this is `|G_J(g, x₀; α, b)|² ≤ |g|^#ι (|g| |w|)^#ι`
(`Subring.norm_classGaussSum_sq_le`).
Such bounds control the integrals over the frequencies that compute local densities of hermitian
forms.

## Main results

* `Subring.classGaussSum`: the quadratic Gauss integral over a class.
* `Subring.norm_setIntegral_addChar_quadratic_residueClass_sq_le`: the Weyl differencing bound
  for class phase integrals, by class volumes.
* `Subring.norm_classGaussSum_sq_le`: the Weyl differencing bound for normalized Haar measure.

## References

The corresponding finite-place integral is `New.Floors.IntegralPlace.classGaussSum`, and the
differencing bound is `New.Floors.IntegralPlace.enorm_classGaussSum_sq_le`, in
`grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC). The proof
of the bound here follows the same plan (expand `|G|²`, substitute `x' = x + d`, use the
vanishing of nontrivial character integrals), the classical Weyl differencing argument.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate Pointwise

namespace Subring

variable {A ι : Type*} [Ring A] [Star A] [Fintype ι]
  [MeasurableSpace A]

/-- The quadratic Gauss integral over `x₀ + g R^ι`, with phase
`ψ(τ b (x* J x - α))` and product measure. -/
noncomputable def classGaussSum (R : Subring A) (μ : Measure A) (ψ : AddChar A Circle)
    (τ : A) (J : Matrix ι ι A) (g : Aˣ) (x₀ : ι → A) (α b : A) : ℂ :=
  ∫ x in R.residueClass g x₀,
    (ψ (τ * b * (star x ⬝ᵥ J.mulVec x - α)) : ℂ) ∂Measure.pi (fun _ : ι ↦ μ)

/-- The defining integral of the class Gauss sum. -/
theorem classGaussSum_def (R : Subring A) (μ : Measure A) (ψ : AddChar A Circle)
    (τ : A) (J : Matrix ι ι A) (g : Aˣ) (x₀ : ι → A) (α b : A) :
    classGaussSum R μ ψ τ J g x₀ α b =
      ∫ x in R.residueClass g x₀,
        (ψ (τ * b * (star x ⬝ᵥ J.mulVec x - α)) : ℂ) ∂Measure.pi (fun _ : ι ↦ μ) := (rfl)

variable (R : Subring A) (μ : Measure A) (ψ : AddChar A Circle)
  (τ : A) (J : Matrix ι ι A) (g : Aˣ) (x₀ : ι → A) (α b : A)

/-- At frequency zero, the Gauss integral equals the `Measure.real` of its class:
the class volume when finite, and zero when infinite. -/
@[simp]
theorem classGaussSum_zero_frequency : classGaussSum R μ ψ τ J g x₀ α 0 =
    ((Measure.pi (fun _ : ι ↦ μ)).real (R.residueClass g x₀) : ℂ) := by
  simp [classGaussSum]

/-- The trivial character gives the `Measure.real` of the class:
the class volume when finite, and zero when infinite. -/
@[simp]
theorem classGaussSum_zero_character : classGaussSum R μ 0 τ J g x₀ α b =
    ((Measure.pi (fun _ : ι ↦ μ)).real (R.residueClass g x₀) : ℂ) := by
  simp [classGaussSum]

/-- A Gauss integral depends on the class, rather than its chosen centre. -/
theorem classGaussSum_eq_of_mem {x₁ : ι → A} (hx : x₁ ∈ R.residueClass g x₀) :
    classGaussSum R μ ψ τ J g x₁ α b = classGaussSum R μ ψ τ J g x₀ α b := by
  simp only [classGaussSum, R.residueClass_eq_of_mem g hx]

/-- Adding to the prescribed norm multiplies the integral by a character value. -/
theorem classGaussSum_add_target (a : A) :
    classGaussSum R μ ψ τ J g x₀ (α + a) b =
      (ψ (-(τ * b * a)) : ℂ) * classGaussSum R μ ψ τ J g x₀ α b := by
  have hphase (x : ι → A) : τ * b * (star x ⬝ᵥ J.mulVec x - (α + a)) =
      -(τ * b * a) + τ * b * (star x ⬝ᵥ J.mulVec x - α) := by noncomm_ring
  simp_rw [classGaussSum, hphase, ψ.map_add_eq_mul, Circle.coe_mul]
  exact integral_const_mul _ _

/-- The prescribed norm contributes only an explicit unit-modulus factor. -/
theorem classGaussSum_eq_mul_classGaussSum_zero_target :
    classGaussSum R μ ψ τ J g x₀ α b =
      (ψ (-(τ * b * α)) : ℂ) * classGaussSum R μ ψ τ J g x₀ 0 b := by
  simpa using classGaussSum_add_target R μ ψ τ J g x₀ 0 b α

/-- The absolute value of a class Gauss integral is independent of the prescribed norm. -/
theorem norm_classGaussSum_eq_norm_classGaussSum_zero_target :
    ‖classGaussSum R μ ψ τ J g x₀ α b‖ = ‖classGaussSum R μ ψ τ J g x₀ 0 b‖ := by
  rw [classGaussSum_eq_mul_classGaussSum_zero_target, norm_mul, Circle.norm_coe, one_mul]

/-- Reversing the frequency conjugates the Gauss integral. -/
@[simp]
theorem classGaussSum_neg_frequency :
    classGaussSum R μ ψ τ J g x₀ α (-b) = conj (classGaussSum R μ ψ τ J g x₀ α b) := by
  simp only [classGaussSum, mul_neg, neg_mul, ψ.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  exact integral_conj

/-- The absolute value of a Gauss integral is at most the volume of its class.
This includes infinite-volume classes, for which the Bochner integral is zero. -/
theorem norm_classGaussSum_le :
    ‖classGaussSum R μ ψ τ J g x₀ α b‖ ≤
      (Measure.pi (fun _ : ι ↦ μ)).real (R.residueClass g x₀) := by
  calc
    ‖classGaussSum R μ ψ τ J g x₀ α b‖ ≤
        ∫ x in R.residueClass g x₀,
          ‖(ψ (τ * b * (star x ⬝ᵥ J.mulVec x - α)) : ℂ)‖
            ∂Measure.pi (fun _ : ι ↦ μ) := norm_integral_le_integral_norm _
    _ = _ := by simp

section Topology

variable [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [T2Space A]
  [BorelSpace A] [SecondCountableTopology A] [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ]

/-- For a continuous character and a compact subring, the Gauss integrand is integrable. -/
theorem integrableOn_addChar_quadratic_residueClass (hR : IsCompact (R : Set A))
    (hψ : Continuous ψ) :
    IntegrableOn (fun x : ι → A ↦
      (ψ (τ * b * (star x ⬝ᵥ J.mulVec x - α)) : ℂ))
      (R.residueClass g x₀) (Measure.pi (fun _ : ι ↦ μ)) := by
  apply ContinuousOn.integrableOn_compact (R.isCompact_residueClass hR g x₀)
  exact (continuous_subtypeVal.comp (hψ.comp (by fun_prop))).continuousOn

/-- The class Gauss integral is jointly continuous in its norm and frequency. -/
theorem continuous_classGaussSum (hR : IsCompact (R : Set A)) (hψ : Continuous ψ) :
    Continuous fun p : A × A ↦ classGaussSum R μ ψ τ J g x₀ p.1 p.2 := by
  have hK := R.isCompact_residueClass hR g x₀
  let ν := (Measure.pi (fun _ : ι ↦ μ)).restrict (R.residueClass g x₀)
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hK.measure_lt_top⟩
  apply continuous_of_dominated (μ := ν) (bound := fun _ ↦ (1 : ℝ))
  · intro p
    exact (integrableOn_addChar_quadratic_residueClass R μ ψ τ J g x₀ p.1 p.2 hR
      hψ).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun x ↦ (Circle.norm_coe _).le
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun x ↦
      continuous_subtypeVal.comp (hψ.comp (by fun_prop))

end Topology

section Haar

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [BorelSpace A] [SigmaFinite μ] [μ.IsAddHaarMeasure] [μ.Regular]

/-- For normalized Haar measure, the zero-frequency value is `Δ(g)^|ι|`. -/
theorem classGaussSum_zero_frequency_of_measure_eq_one (hμ : μ R = 1) :
    classGaussSum R μ ψ τ J g x₀ α 0 =
      ((distribHaarChar A g : ℝ) ^ Fintype.card ι : ℂ) := by
  rw [classGaussSum_zero_frequency, Measure.real,
    R.measure_residueClass_of_measure_eq_one μ hμ]
  simp

/-- For normalized Haar measure, the absolute value is bounded by `Δ(g)^|ι|`. -/
theorem norm_classGaussSum_le_of_measure_eq_one (hμ : μ R = 1) :
    ‖classGaussSum R μ ψ τ J g x₀ α b‖ ≤
      (distribHaarChar A g : ℝ) ^ Fintype.card ι := by
  simpa [Measure.real, R.measure_residueClass_of_measure_eq_one μ hμ] using
    norm_classGaussSum_le R μ ψ τ J g x₀ α b

end Haar

section Differencing

variable {A ι : Type*} [CommRing A] [StarRing A] [Fintype ι] (R : Subring A)
  (ψ : AddChar A Circle) (τ : A) (J : Matrix ι ι A) (g : Aˣ) (α b : A)

/-- The algebraic core of the differencing bound: if `d ∈ g R^ι` and the linear form
`b (d* J)` is integral against `g`, then `d` lies in the lattice `g w R^ι`, provided
`w⁻¹ c ∈ R` for every `c ∈ R` with `g (star g) b c ∈ R`. -/
private theorem mem_residueClass_mul_of_vecMul_mem [DecidableEq ι]
    (hRstar : ∀ r ∈ R, star r ∈ R) (hb : star b = -b) {K : Matrix ι ι A}
    (hKR : ∀ i j, K i j ∈ R) (hJK : J * K = 1)
    (w : Aˣ) (hw : ∀ c ∈ R, ↑g * star (g : A) * b * c ∈ R → (↑w⁻¹ : A) * c ∈ R)
    {d : ι → A} (hd : d ∈ R.residueClass g 0) (h : ∀ i, (b • (star d ᵥ* J)) i * g ∈ R) :
    d ∈ R.residueClass (g * w) 0 := by
  obtain ⟨y, hy⟩ := (R.mem_residueClass_iff_exists g 0 d).1 hd
  set e : ι → A := fun j ↦ (y j : A)
  have he : ∀ j, e j ∈ R := fun j ↦ (y j).property
  have hde : d = (g : A) • e := by simpa [Units.smul_def] using hy
  -- the linear form is `g (star g) b ((star e) J)`, and `star e = ((star e) J) K`
  have hc : ∀ i, ↑g * star (g : A) * b * (star e ᵥ* J) i ∈ R := by
    intro i
    convert h i using 1
    simp only [hde, star_smul, smul_vecMul, Pi.smul_apply, smul_eq_mul]
    ring
  have hstar : ∀ k, ↑g * star (g : A) * b * star (e k) ∈ R := by
    intro k
    have hK : star e = (star e ᵥ* J) ᵥ* K := by rw [vecMul_vecMul, hJK, vecMul_one]
    have hk := congrFun hK k
    rw [Pi.star_apply] at hk
    rw [hk, vecMul, dotProduct, Finset.mul_sum]
    exact R.sum_mem fun i _ ↦ by rw [← mul_assoc]; exact R.mul_mem (hc i) (hKR i k)
  rw [mem_residueClass]
  intro k
  have hek : ↑g * star (g : A) * b * e k ∈ R := by
    have := R.neg_mem (hRstar _ (hstar k))
    convert this using 1
    simp only [star_mul', star_star, hb]
    ring
  convert hw _ (he k) hek using 1
  simp [hde, mul_assoc]

variable [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] [T2Space A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) (x₀ : ι → A)

section Volume

variable (ν : Measure (ι → A)) [SigmaFinite ν] [ν.IsAddLeftInvariant]
  [IsFiniteMeasureOnCompacts ν]

/-- **Weyl differencing for class phase integrals.** Substituting `x' = x + d` with
`d ∈ g R^ι` writes `conj G · G`, for the integral `G` of the phase over the class, as an integral
over `d` of `ψ(τ b d* J d)` times the integral over the class of the linear character
`x ↦ ψ(b (d* J) ⬝ᵥ x)`. -/
private theorem conj_mul_setIntegral_addChar_quadratic_eq_integral (hR : IsCompact (R : Set A))
    (hψ : Continuous ψ) (hψstar : ∀ z, ψ (z + star z) = 1) (hτ : τ + star τ = 1)
    (hb : star b = -b) (hJ : J.IsHermitian) :
    conj (∫ x in R.residueClass g x₀, (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) ∂ν) *
        ∫ x in R.residueClass g x₀, (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) ∂ν =
      ∫ d in R.residueClass g (0 : ι → A), (ψ (τ * b * (star d ⬝ᵥ J *ᵥ d)) : ℂ) *
        ∫ x in R.residueClass g x₀, (ψ ((b • (star d ᵥ* J)) ⬝ᵥ x) : ℂ) ∂ν ∂ν := by
  set C := R.residueClass g x₀
  set L := R.residueClass g (0 : ι → A)
  set f : (ι → A) → ℂ := fun x ↦ ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α))
  have hf : Continuous f := continuous_subtypeVal.comp (hψ.comp (by fun_prop))
  have hCc : IsCompact C := R.isCompact_residueClass hR g x₀
  -- centred at any point `x` of the class, the integral runs over `d ∈ g R^ι`
  have htrans : ∀ x ∈ C, ∫ y in C, f y ∂ν = ∫ d in L, f (x + d) ∂ν := by
    intro x hx
    have hpre : (x + ·) ⁻¹' C = L := by
      simp only [C, L]
      rw [← R.residueClass_eq_of_mem g hx, R.residueClass_eq_vadd, R.residueClass_eq_vadd,
        zero_vadd]
      exact (Set.preimage_vadd x _).trans (neg_vadd_vadd x _)
    have := setIntegral_map_equiv (μ := ν) (MeasurableEquiv.addLeft x) f C
    rwa [MeasurableEquiv.coe_addLeft, map_add_left_eq_self, hpre] at this
  have hint : Integrable (Function.uncurry fun x d ↦ conj (f x) * f (x + d))
      ((ν.restrict C).prod (ν.restrict L)) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (hCc.prod (R.isCompact_residueClass hR g 0))
      ((Complex.continuous_conj.comp (hf.comp continuous_fst)).mul
        (hf.comp (continuous_fst.add continuous_snd))).continuousOn
  -- expand `conj G * G` as a double integral, swap, and difference the phase
  have hdouble : conj (∫ x in C, f x ∂ν) * ∫ x in C, f x ∂ν =
      ∫ d in L, ∫ x in C, conj (f x) * f (x + d) ∂ν ∂ν := by
    rw [← integral_integral_swap hint, ← integral_conj, ← integral_mul_const]
    refine setIntegral_congr_fun hCc.isClosed.measurableSet fun x hx ↦ ?_
    rw [htrans x hx, ← integral_const_mul]
  rw [hdouble]
  simp_rw [f, ψ.conj_mul_quadratic_add τ J α b hψstar hτ hb hJ, integral_const_mul]

/-- **Weyl differencing bound for class phase integrals, by class volumes.** Let `R` be a
compact subring, stable under the involution, and let `ψ` be a continuous character with
`ψ(z + star z) = 1` for which `R` is self-dual in the sense that `ψ(a R) = 1` forces `a ∈ R`.
Let `τ + star τ = 1`, let `b` be skew, and let `J` be hermitian with an inverse whose entries
lie in `R`. If `w` is a unit such that `w⁻¹ c ∈ R` for every `c ∈ R` with
`g (star g) b c ∈ R`, then for every translation-invariant sigma-finite measure `ν` on `ι → A`
finite on compact sets, the squared absolute value of `∫_{x₀ + g R^ι} ψ(τ b (x* J x - α)) dν`
is at most the volume of the lattice `g w R^ι` times the volume of the class `x₀ + g R^ι`.
For the product measure this is a bound on the class Gauss sum `Subring.classGaussSum`. -/
theorem norm_setIntegral_addChar_quadratic_residueClass_sq_le [DecidableEq ι]
    (hR : IsCompact (R : Set A))
    (hRstar : ∀ r ∈ R, star r ∈ R) (hψ : Continuous ψ) (hψstar : ∀ z, ψ (z + star z) = 1)
    (hdual : ∀ a, (∀ r ∈ R, ψ (a * r) = 1) → a ∈ R) (hτ : τ + star τ = 1) (hb : star b = -b)
    (hJ : J.IsHermitian) {K : Matrix ι ι A} (hKR : ∀ i j, K i j ∈ R) (hJK : J * K = 1)
    (w : Aˣ) (hw : ∀ c ∈ R, ↑g * star (g : A) * b * c ∈ R → (↑w⁻¹ : A) * c ∈ R) :
    ‖∫ x in R.residueClass g x₀, (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) ∂ν‖ ^ 2 ≤
      ν.real (R.residueClass (g * w) 0) * ν.real (R.residueClass g x₀) := by
  set G := ∫ x in R.residueClass g x₀, (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) ∂ν
  set C := R.residueClass g x₀
  set L := R.residueClass g (0 : ι → A)
  set M := R.residueClass (g * w) (0 : ι → A)
  have hCc : IsCompact C := R.isCompact_residueClass hR g x₀
  have hLc : IsCompact L := R.isCompact_residueClass hR g 0
  have hMc : IsCompact M := R.isCompact_residueClass hR (g * w) 0
  -- the inner integral is at most the class volume, and vanishes off `g w R^ι`
  have hbound : ∀ d ∈ L, ‖(ψ (τ * b * (star d ⬝ᵥ J *ᵥ d)) : ℂ) *
      ∫ x in C, (ψ ((b • (star d ᵥ* J)) ⬝ᵥ x) : ℂ) ∂ν‖ ≤ M.indicator (fun _ ↦ ν.real C) d := by
    intro d hd
    by_cases hdM : d ∈ M
    · rw [Set.indicator_of_mem hdM, norm_mul, Circle.norm_coe, one_mul]
      simpa using norm_setIntegral_le_of_norm_le_const (C := 1) hCc.measure_lt_top
        fun x _ ↦ (Circle.norm_coe (ψ ((b • (star d ᵥ* J)) ⬝ᵥ x))).le
    · rw [Set.indicator_of_notMem hdM, norm_le_zero_iff]
      refine mul_eq_zero_of_right _ (by_contra fun hI ↦ hdM ?_)
      refine mem_residueClass_mul_of_vecMul_mem R J g b hRstar hb hKR hJK w hw hd
        fun i ↦ hdual _ fun r hr ↦ by_contra fun hne ↦ hI ?_
      exact setIntegral_addChar_dotProduct_residueClass_eq_zero R ν ψ g x₀ _ hr
        (by rwa [← mul_assoc])
  have hfinL : IsFiniteMeasure (ν.restrict L) := isFiniteMeasure_restrict.2 hLc.measure_lt_top.ne
  have hM := hMc.isClosed.measurableSet
  calc ‖G‖ ^ 2 = ‖conj G * G‖ := by rw [norm_mul, RCLike.norm_conj, sq]
    _ ≤ ∫ d in L, M.indicator (fun _ ↦ ν.real C) d ∂ν := by
        rw [conj_mul_setIntegral_addChar_quadratic_eq_integral R ψ τ J g α b x₀ ν hR hψ hψstar hτ
          hb hJ]
        exact norm_integral_le_of_norm_le ((integrable_const _).indicator hM)
          (ae_restrict_of_forall_mem hLc.isClosed.measurableSet hbound)
    _ = ν.real (M ∩ L) * ν.real C := by
        rw [integral_indicator_const _ hM, measureReal_restrict_apply hM, smul_eq_mul]
    _ ≤ ν.real M * ν.real C := by
        gcongr
        exacts [hMc.measure_lt_top.ne, Set.inter_subset_left]

end Volume

/-- **Weyl differencing bound for class Gauss sums.** Let `R` be a compact subring, stable
under the involution, with `μ R = 1`, and let `ψ` be a continuous character with
`ψ(z + star z) = 1` for which `R` is self-dual in the sense that `ψ(a R) = 1` forces `a ∈ R`.
Let `τ + star τ = 1`, let `b` be skew, and let `J` be hermitian with an inverse whose entries
lie in `R`. If `w` is a unit such that `w⁻¹ c ∈ R` for every `c ∈ R` with
`g (star g) b c ∈ R`, then
`|G_J(g, x₀; α, b)|² ≤ |g|^#ι (|g| |w|)^#ι`, where `|·|` is the modulus `distribHaarChar A`. -/
theorem norm_classGaussSum_sq_le [LocallyCompactSpace A] [μ.IsAddHaarMeasure] [DecidableEq ι]
    (hR : IsCompact (R : Set A)) (hμ : μ R = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R) (hψ : Continuous ψ) (hψstar : ∀ z, ψ (z + star z) = 1)
    (hdual : ∀ a, (∀ r ∈ R, ψ (a * r) = 1) → a ∈ R) (hτ : τ + star τ = 1) (hb : star b = -b)
    (hJ : J.IsHermitian) {K : Matrix ι ι A} (hKR : ∀ i j, K i j ∈ R) (hJK : J * K = 1)
    (w : Aˣ) (hw : ∀ c ∈ R, ↑g * star (g : A) * b * c ∈ R → (↑w⁻¹ : A) * c ∈ R) :
    ‖classGaussSum R μ ψ τ J g x₀ α b‖ ^ 2 ≤
      (distribHaarChar A g : ℝ) ^ Fintype.card ι *
        ((distribHaarChar A g : ℝ) * distribHaarChar A w) ^ Fintype.card ι := by
  -- a Haar measure on a second countable locally compact space is sigma-finite; the instance
  -- is not found under `Measure.pi`, so it is recorded here
  have : SigmaFinite μ := inferInstance
  refine (norm_setIntegral_addChar_quadratic_residueClass_sq_le R ψ τ J g α b x₀
    (Measure.pi fun _ : ι ↦ μ) hR hRstar hψ hψstar hdual hτ hb hJ hKR hJK w hw).trans_eq ?_
  simp only [Measure.real, R.measure_residueClass_of_measure_eq_one μ hμ, map_mul]
  simp [mul_comm]

end Differencing

end Subring
