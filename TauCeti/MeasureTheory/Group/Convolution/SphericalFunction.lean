/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Spherical functions and the spherical transform

Let `G` be a topological group, `K` a subgroup and `ν` a probability measure on `K`. A function
`φ : G → 𝕜` is a **spherical function** for `(G, K)` and `ν`
(`Subgroup.IsSphericalFunction K ν φ`) if it is continuous, `K`-bi-invariant, takes the value
`1` at `1`, and satisfies the functional equation
`∫ k, φ (x * k * y) ∂ν = φ x * φ y`.
Boundedness is not required. For compact `K` and its Haar probability measure these are the
spherical functions of harmonic analysis on the double coset space `K\G/K`; for the trivial
subgroup they are the continuous characters `G → 𝕜` (`Subgroup.isSphericalFunction_bot_iff`).

The **spherical transform** of `f : G → 𝕜` with respect to a measure `μ` on `G` is
`μ.sphericalTransform φ f = ∫ x, f x * φ x⁻¹ ∂μ` (`MeasureTheory.Measure.sphericalTransform`).
It is the value `(f ⋆ₘ[μ] φ) 1` of a convolution
(`MeasureTheory.Measure.sphericalTransform_eq_mconvolution_one`).

## Main results

* `Subgroup.isSphericalFunction_iff`: **the functional equation suffices.** If `ν` is a left and
  right invariant probability measure on `K`, a continuous `φ` is spherical exactly when it is
  not identically zero and satisfies the functional equation: bi-invariance and `φ 1 = 1`
  follow. No compactness of `K` is needed.
* `Subgroup.isSphericalFunction_integral_mul`: **Harish-Chandra's integral formula.** If
  `G = P K` with `K` compact, and `f` is continuous and right `K`-invariant with `f 1 = 1` and
  `f (p * g) = f p * f g` for `p ∈ P`, then `g ↦ ∫ k, f (k * g) ∂ν` is spherical.
* `Subgroup.IsSphericalFunction.mconvolution_eq_smul`: a spherical function is an eigenfunction
  of convolution on the left by continuous compactly supported left `K`-invariant functions `f`:
  `f ⋆ₘ[μ] φ = μ.sphericalTransform φ f • φ`, for compact `K` and a left invariant `μ`.
* `Subgroup.IsSphericalFunction.sphericalTransform_mconvolution`: **multiplicativity of the
  spherical transform**, `S (f ⋆ₘ[μ] h) = S f * S h` for continuous compactly supported `f` and
  `h` with `h` left `K`-invariant; in particular on continuous compactly supported
  bi-`K`-invariant functions.
* `Subgroup.isSphericalFunction_bot_iff`: for the trivial subgroup, the spherical functions are
  the continuous multiplicative functions with `φ 1 = 1`.
* `Subgroup.isSphericalFunction_exp_mul`: on the additive group `ℝ` (written multiplicatively),
  `x ↦ exp (s * x)` is spherical for the trivial subgroup and every `s : ℂ`, while
  `x ↦ 2 * exp x` is not (`Subgroup.not_isSphericalFunction_two_mul_exp`).

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.1,
  Theorem 5.1.1, (5.1.2)–(5.1.5), pp. 208–209, Lemma 5.1.3, p. 210.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §8 (107), p. 28, §9 (108)–(109), p. 30.
-/

public section

open MeasureTheory Set

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [RCLike 𝕜]

namespace Subgroup

/-- `φ` is a **spherical function** for the pair `(G, K)` and the measure `ν` on `K`: it is
continuous, `K`-bi-invariant, `φ 1 = 1`, and it satisfies the functional equation
`∫ k, φ (x * k * y) ∂ν = φ x * φ y`. It is meant for a compact subgroup `K` and its Haar
probability measure `ν`. Boundedness is not required. -/
structure IsSphericalFunction (K : Subgroup G) (ν : Measure K) (φ : G → 𝕜) : Prop where
  /-- A spherical function is continuous. -/
  continuous : Continuous φ
  /-- A spherical function is `K`-bi-invariant. -/
  biInvariant : K.BiInvariant φ
  /-- A spherical function takes the value `1` at `1`. -/
  map_one : φ 1 = 1
  /-- **The functional equation** of a spherical function. -/
  integral_eq_mul : ∀ x y, ∫ k, φ (x * k * y) ∂ν = φ x * φ y

variable {K : Subgroup G} {ν : Measure K} {φ : G → 𝕜}

/-- The constant function `1` is spherical for every probability measure on `K`. -/
@[simp] theorem isSphericalFunction_one [IsProbabilityMeasure ν] :
    K.IsSphericalFunction ν (1 : G → 𝕜) where
  continuous := continuous_const
  biInvariant := biInvariant_iff.2 fun _ _ _ ↦ rfl
  map_one := rfl
  integral_eq_mul _ _ := by simp

/-- A spherical function does not vanish identically. -/
theorem IsSphericalFunction.exists_ne_zero (hφ : K.IsSphericalFunction ν φ) : ∃ x, φ x ≠ 0 :=
  ⟨1, by simp [hφ.map_one]⟩

/-- A spherical function equals `1` on `K`, by bi-invariance and `φ 1 = 1`. -/
theorem IsSphericalFunction.apply_eq_one_of_mem (hφ : K.IsSphericalFunction ν φ) {k : G}
    (hk : k ∈ K) : φ k = 1 := by
  rw [← one_mul k, hφ.biInvariant.mul_right 1 hk, hφ.map_one]

/-- The measure of a spherical function is a probability measure: at `x = y = 1` the functional
equation reads `∫ k, φ k ∂ν = 1`, and `φ = 1` on `K`. -/
theorem IsSphericalFunction.isProbabilityMeasure (hφ : K.IsSphericalFunction ν φ) :
    IsProbabilityMeasure ν := by
  have h := hφ.integral_eq_mul 1 1
  simp only [one_mul, mul_one, fun k : K ↦ hφ.apply_eq_one_of_mem k.property, hφ.map_one,
    integral_const, RCLike.real_smul_eq_coe_mul] at h
  exact isProbabilityMeasure_iff_real.2 (by exact_mod_cast h)

/-- **The functional equation suffices.** Let `ν` be a left and right invariant probability
measure on `K`. A continuous function `φ : G → 𝕜` is spherical exactly when it does not vanish
identically and satisfies the functional equation `∫ k, φ (x * k * y) ∂ν = φ x * φ y`: its
bi-invariance and `φ 1 = 1` follow. -/
theorem isSphericalFunction_iff [MeasurableMul G] [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (hφ : Continuous φ) :
    K.IsSphericalFunction ν φ ↔
      (∃ x, φ x ≠ 0) ∧ ∀ x y, ∫ k, φ (x * k * y) ∂ν = φ x * φ y := by
  refine ⟨fun h ↦ ⟨h.exists_ne_zero, h.integral_eq_mul⟩, fun ⟨⟨x₀, hx₀⟩, hfe⟩ ↦ ?_⟩
  -- Left invariance: `φ x₀ * φ (k₀ * y) = ∫ k, φ (x₀ * (k * k₀) * y) ∂ν = φ x₀ * φ y`.
  have hleft : ∀ k₀ : K, ∀ y, φ (k₀ * y) = φ y := fun k₀ y ↦ by
    refine mul_left_cancel₀ hx₀ ?_
    rw [← hfe, ← hfe, ← integral_mul_right_eq_self (fun k : K ↦ φ (x₀ * k * y)) k₀]
    simp [mul_assoc]
  -- Right invariance: `φ (x * k₀) * φ x₀ = ∫ k, φ (x * (k₀ * k) * x₀) ∂ν = φ x * φ x₀`.
  have hright : ∀ k₀ : K, ∀ x, φ (x * k₀) = φ x := fun k₀ x ↦ by
    refine mul_right_cancel₀ hx₀ ?_
    rw [← hfe, ← hfe, ← integral_mul_left_eq_self (fun k : K ↦ φ (x * k * x₀)) k₀]
    simp [mul_assoc]
  refine ⟨hφ, biInvariant_iff.2 fun a b x ↦ by rw [hright, hleft], mul_left_cancel₀ hx₀ ?_, hfe⟩
  -- `φ x₀ * φ 1 = ∫ k, φ (x₀ * k) ∂ν = φ x₀`.
  rw [← hfe, mul_one]
  simp [hright]

open scoped Pointwise in
/-- **Harish-Chandra's integral formula for spherical functions.** Let `G = P K` with `K` compact,
and let `f` be a continuous right `K`-invariant function with `f 1 = 1` and `f (p * g) = f p * f g`
for `p ∈ P`. If `P` is a subgroup, this means that `f (p * k) = ψ p` for a character `ψ` of `P` that
is trivial on `P ∩ K`; but `P` can be any subset of `G`. Then
`g ↦ ∫ k, f (k * g) ∂ν` is a spherical function, for every left invariant probability measure `ν`
on `K`. -/
theorem isSphericalFunction_integral_mul [IsTopologicalGroup G] {P : Set G} [CompactSpace K]
    [BorelSpace K] (hPK : P * (K : Set G) = univ) (ν : Measure K)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] {f : G → 𝕜} (hf : Continuous f)
    (hf_one : f 1 = 1) (hfK : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hfP : ∀ p ∈ P, ∀ g, f (p * g) = f p * f g) :
    K.IsSphericalFunction ν fun g ↦ ∫ k : K, f (k * g) ∂ν := by
  have : ν.IsMulRightInvariant := by
    rw [TauCeti.eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure K ν]
    infer_instance
  refine ⟨TauCeti.continuous_parametric_integral_of_compactSpace ν
      (f := fun g (k : K) ↦ f (k * g)) (by unfold Function.uncurry; fun_prop),
    biInvariant_iff.2 fun a b g ↦ ?_, ?_, fun x y ↦ ?_⟩
  · rw [← integral_mul_right_eq_self (fun k : K ↦ f (k * g)) a]
    simp only [← mul_assoc, hfK _ _ b.property, coe_mul]
  · have h (k : K) : f k = 1 := by
      rw [← one_mul (k : G), hfK 1 k k.property, hf_one]
    simp [h]
  -- If `x = p * m` with `p ∈ P` and `m ∈ K`, then `f (x * k * y) = f x * f (m * k * y)`.
  have hint (x : G) : ∫ k : K, f (x * (k * y)) ∂ν = f x * ∫ k : K, f (k * y) ∂ν := by
    obtain ⟨p, hp, m, hm, rfl⟩ := Set.mem_mul.mp (hPK ▸ mem_univ x)
    rw [hfK _ _ hm, ← integral_mul_left_eq_self (fun k : K ↦ f (k * y)) ⟨m, hm⟩,
      ← integral_const_mul]
    simp only [mul_assoc, hfP _ hp, coe_mul]
  have hc : Continuous (Function.uncurry fun k l : K ↦ f (l * x * (k * y))) := by
    unfold Function.uncurry; fun_prop
  calc ∫ k : K, ∫ l : K, f (l * (x * k * y)) ∂ν ∂ν
      = ∫ k : K, ∫ l : K, f (l * x * (k * y)) ∂ν ∂ν := by simp only [mul_assoc]
    _ = _ := by
      rw [integral_integral_swap_of_hasCompactSupport hc (.of_compactSpace _)]
      simp only [hint, integral_mul_const]

/-- For the trivial subgroup, the spherical functions are the continuous multiplicative
functions `φ` with `φ 1 = 1`. -/
theorem isSphericalFunction_bot_iff {ν : Measure (⊥ : Subgroup G)} [IsProbabilityMeasure ν] :
    (⊥ : Subgroup G).IsSphericalFunction ν φ ↔
      Continuous φ ∧ φ 1 = 1 ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  have hint : ∀ x y, ∫ k : (⊥ : Subgroup G), φ (x * k * y) ∂ν = φ (x * y) := fun x y ↦ by
    simp [Subsingleton.elim _ (1 : (⊥ : Subgroup G))]
  refine ⟨fun h ↦ ⟨h.continuous, h.map_one, fun x y ↦ by rw [← hint, h.integral_eq_mul]⟩,
    fun ⟨hc, h1, hmul⟩ ↦ ⟨hc, biInvariant_bot φ, h1, fun x y ↦ by rw [hint, hmul]⟩⟩

end Subgroup

namespace MeasureTheory.Measure

/-- The **spherical transform** of `f : G → 𝕜` with respect to the measure `μ` and the
function `φ`: `μ.sphericalTransform φ f = ∫ x, f x * φ x⁻¹ ∂μ`. It is meant for a spherical
function `φ` and a Haar measure `μ`. -/
noncomputable def sphericalTransform (μ : Measure G) (φ f : G → 𝕜) : 𝕜 :=
  ∫ x, f x * φ x⁻¹ ∂μ

section

omit [TopologicalSpace G]

variable {μ : Measure G} {φ f g : G → 𝕜}

theorem sphericalTransform_def (μ : Measure G) (φ f : G → 𝕜) :
    μ.sphericalTransform φ f = ∫ x, f x * φ x⁻¹ ∂μ :=
  (rfl)

/-- The spherical transform of `f` is the value at `1` of the convolution `f ⋆ₘ[μ] φ`. -/
theorem sphericalTransform_eq_mconvolution_one (μ : Measure G) (φ f : G → 𝕜) :
    μ.sphericalTransform φ f = (f ⋆ₘ[μ] φ) 1 := by
  simp [sphericalTransform_def, mconvolution_def]

/-- The spherical transform of `0` is `0`. -/
@[simp]
theorem sphericalTransform_zero : μ.sphericalTransform φ 0 = 0 := by
  simp [sphericalTransform_eq_mconvolution_one]

/-- The spherical transform is homogeneous in `f`. -/
@[simp]
theorem sphericalTransform_smul (c : 𝕜) :
    μ.sphericalTransform φ (c • f) = c * μ.sphericalTransform φ f := by
  simp [sphericalTransform_eq_mconvolution_one]

/-- The spherical transform commutes with negation of `f`. -/
@[simp]
theorem sphericalTransform_neg : μ.sphericalTransform φ (-f) = -μ.sphericalTransform φ f := by
  simp [sphericalTransform_eq_mconvolution_one]

/-- The spherical transform is additive in `f` when both integrands are integrable. -/
theorem sphericalTransform_add (hf : Integrable (fun x ↦ f x * φ x⁻¹) μ)
    (hg : Integrable (fun x ↦ g x * φ x⁻¹) μ) :
    μ.sphericalTransform φ (f + g) = μ.sphericalTransform φ f + μ.sphericalTransform φ g := by
  simp only [sphericalTransform_eq_mconvolution_one]
  exact add_mconvolution_apply (by simpa using hf) (by simpa using hg)

/-- The spherical transform commutes with subtraction in `f` when both integrands are
integrable. -/
theorem sphericalTransform_sub (hf : Integrable (fun x ↦ f x * φ x⁻¹) μ)
    (hg : Integrable (fun x ↦ g x * φ x⁻¹) μ) :
    μ.sphericalTransform φ (f - g) = μ.sphericalTransform φ f - μ.sphericalTransform φ g := by
  simp only [sphericalTransform_eq_mconvolution_one]
  exact sub_mconvolution_apply (by simpa using hf) (by simpa using hg)

/-- The spherical transform depends only on the `μ`-a.e. class of `f`. -/
theorem sphericalTransform_congr_ae (h : f =ᵐ[μ] g) :
    μ.sphericalTransform φ f = μ.sphericalTransform φ g := by
  simp only [sphericalTransform_eq_mconvolution_one]
  exact mconvolution_congr_ae_left h 1

end

end MeasureTheory.Measure

namespace Subgroup.IsSphericalFunction

variable [IsTopologicalGroup G] [OpensMeasurableSpace G] {K : Subgroup G} {ν : Measure K}
  {φ : G → 𝕜} {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts μ]

/-- **Spherical functions are eigenfunctions of convolution.** For compact `K`, a spherical
function `φ` and a continuous compactly supported function `f` that is invariant under left
translation by `K`, `f ⋆ₘ[μ] φ = μ.sphericalTransform φ f • φ` for every left invariant measure
`μ` that is finite on compact sets. In particular this holds for bi-`K`-invariant `f`. -/
theorem mconvolution_eq_smul (hK : IsCompact (K : Set G)) (hφ : K.IsSphericalFunction ν φ)
    {f : G → 𝕜} (hf : Continuous f) (h'f : HasCompactSupport f)
    (hfK : ∀ k ∈ K, ∀ y, f (k * y) = f y) :
    f ⋆ₘ[μ] φ = μ.sphericalTransform φ f • φ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have := hφ.isProbabilityMeasure
  ext x
  -- Translating by `k⁻¹` on the left: `(f ⋆ₘ[μ] φ) x = ∫ y, f y * φ (y⁻¹ * k * x) ∂μ`.
  have hk (k : K) : ∫ y, f y * φ (y⁻¹ * k * x) ∂μ = (f ⋆ₘ[μ] φ) x := by
    have := congrFun (mconvolution_comp_mul_left (f := f) (g := φ) (μ := μ) (k : G)) x
    simp only [hfK _ k.property, mconvolution_def] at this
    rw [mconvolution_def]
    simpa [mul_assoc] using this
  -- The integrand `(k, y) ↦ f y * φ (y⁻¹ * k * x)` on `K × G` is continuous with compact support.
  have hc : Continuous (Function.uncurry fun (k : K) (y : G) ↦ f y * φ (y⁻¹ * k * x)) := by
    have := hφ.continuous
    fun_prop
  have hs : HasCompactSupport (Function.uncurry fun (k : K) (y : G) ↦ f y * φ (y⁻¹ * k * x)) :=
    HasCompactSupport.intro (isCompact_univ.prod h'f) fun p hp ↦ by
      have : p.2 ∉ tsupport f := fun h ↦ hp ⟨mem_univ _, h⟩
      simp [Function.uncurry, image_eq_zero_of_notMem_tsupport this]
  calc (f ⋆ₘ[μ] φ) x = ∫ k : K, ∫ y, f y * φ (y⁻¹ * k * x) ∂μ ∂ν := by simp [hk]
    _ = ∫ y, ∫ k : K, f y * φ (y⁻¹ * k * x) ∂ν ∂μ :=
      integral_integral_swap_of_hasCompactSupport hc hs
    _ = (∫ y, f y * φ y⁻¹ ∂μ) * φ x := by
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun y ↦ by
        simp only [integral_const_mul, hφ.integral_eq_mul]
        ring)
    _ = (μ.sphericalTransform φ f • φ) x := by
      rw [Pi.smul_apply, smul_eq_mul, Measure.sphericalTransform_def]

/-- **Multiplicativity of the spherical transform.** For compact `K`, a spherical function `φ`, a
left invariant measure `μ` that is finite on compact sets, and continuous compactly supported
functions `f` and `h` with `h` invariant under left translation by `K`,
`μ.sphericalTransform φ (f ⋆ₘ[μ] h) = μ.sphericalTransform φ f * μ.sphericalTransform φ h`.
In particular the spherical transform is multiplicative on continuous compactly supported
bi-`K`-invariant functions. -/
theorem sphericalTransform_mconvolution (hK : IsCompact (K : Set G))
    (hφ : K.IsSphericalFunction ν φ) {f h : G → 𝕜} (hf : Continuous f) (h'f : HasCompactSupport f)
    (hh : Continuous h) (h'h : HasCompactSupport h) (hhK : ∀ k ∈ K, ∀ y, h (k * y) = h y) :
    μ.sphericalTransform φ (f ⋆ₘ[μ] h) = μ.sphericalTransform φ f * μ.sphericalTransform φ h := by
  rw [Measure.sphericalTransform_eq_mconvolution_one,
    mconvolution_assoc_apply_of_hasCompactSupport hf h'f hh h'h hφ.continuous,
    hφ.mconvolution_eq_smul hK hh h'h hhK, mconvolution_smul, Pi.smul_apply, smul_eq_mul,
    ← Measure.sphericalTransform_eq_mconvolution_one, mul_comm]

end Subgroup.IsSphericalFunction

namespace Subgroup

/-- On the additive group `ℝ`, written multiplicatively, `x ↦ exp (s * x)` is a spherical
function for the trivial subgroup, for every `s : ℂ`. -/
theorem isSphericalFunction_exp_mul (s : ℂ) {ν : Measure (⊥ : Subgroup (Multiplicative ℝ))}
    [IsProbabilityMeasure ν] :
    (⊥ : Subgroup (Multiplicative ℝ)).IsSphericalFunction ν
      fun x ↦ Complex.exp (s * (x.toAdd : ℂ)) :=
  isSphericalFunction_bot_iff.2 ⟨by fun_prop, by simp, fun x y ↦ by
    simp [mul_add, Complex.exp_add]⟩

/-- On the additive group `ℝ`, written multiplicatively, `x ↦ 2 * exp x` is not a spherical
function for the trivial subgroup: it takes the value `2` at `0`. -/
theorem not_isSphericalFunction_two_mul_exp {ν : Measure (⊥ : Subgroup (Multiplicative ℝ))} :
    ¬ (⊥ : Subgroup (Multiplicative ℝ)).IsSphericalFunction ν
      fun x ↦ 2 * Complex.exp (x.toAdd : ℂ) := fun h ↦ by
  have := h.map_one
  norm_num at this

end Subgroup
