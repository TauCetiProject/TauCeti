/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.Spec
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.RingTheory.Length

/-!
# The length Euler characteristic of a sheaf of modules on a scheme

For a scheme `X` over a commutative ring `R`, the cohomology groups `Hⁱ(X, M)` of a sheaf of
modules are `R`-modules, and when they have finite length over `R` and vanish in large degrees
the alternating sum

`χ_R(X, M) = ∑ᵢ (-1)ⁱ ℓ_R Hⁱ(X, M)`

is an integer. Over a field this is the usual Euler characteristic, the alternating sum of
dimensions (`Scheme.Modules.eulerCharBelow`). Over a ring such as a complete discrete valuation
ring `A`, it is the Euler degree of a scheme proper over `Spf A`: the cohomology of a coherent
module on such a scheme is killed by a power of the maximal ideal and so has finite length,
although the scheme need not lie over a field.

This file defines `Scheme.Modules.lengthEulerChar R M` as the `finsum` of the terms
`(-1)ⁱ ℓ_R Hⁱ(X, M)`, and proves that it is additive on short exact sequences
(`Scheme.Modules.lengthEulerChar_eq_add`), the property through which an Euler characteristic
induces a homomorphism on a Grothendieck group of coherent modules. It is the finite alternating
sum as soon as the cohomology vanishes in large degrees
(`Scheme.Modules.lengthEulerChar_eq_sum_range`), which on a quasi-compact quasi-separated scheme
happens in a range independent of the quasi-coherent module
(`Scheme.Modules.exists_lengthEulerChar_eq_sum_range`). It is unchanged by direct image along a
closed immersion (`Scheme.Hom.lengthEulerChar_pushforward`) and by replacing `R` by a quotient
ring over which `X` also lies (`Scheme.Modules.lengthEulerChar_eq_of_surjective`). On an affine
scheme it is the length of the global sections
(`Scheme.Modules.lengthEulerChar_eq_length_of_isAffine`).

## Junk values

As for `Scheme.Modules.eulerCharBelow`, no finiteness is built into the definition. A degree in
which the cohomology has infinite length contributes `0`, since `ℕ∞.toNat ⊤ = 0`, and if
infinitely many terms are nonzero the `finsum` is `0`. The statements that read
`lengthEulerChar` as an Euler characteristic assume the finiteness they use.

## Main declarations

* `Scheme.Modules.lengthEulerChar R M`: the Euler characteristic `∑ᵢ (-1)ⁱ ℓ_R Hⁱ(X, M)`.
* `Scheme.Modules.lengthEulerChar_eq_add`: additivity on short exact sequences.
* `Scheme.Modules.lengthEulerChar_trivial_spec`: the structure sheaf of `Spec B` has Euler
  characteristic `ℓ_R B`; over a discrete valuation ring `A` with maximal ideal `𝔪`, the structure
  sheaf of `Spec (A ⧸ 𝔪 ^ n)` has Euler characteristic `n`
  (`Scheme.Modules.lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise III.5.1.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  Appendix B.1, for the Euler degree over a complete discrete valuation ring.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable section

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The **length Euler characteristic** `χ_R(X, M) = ∑ᵢ (-1)ⁱ ℓ_R Hⁱ(X, M)` of a sheaf of
modules on a scheme over a commutative ring `R`, where `ℓ_R` is the length over `R`.

It is the Euler characteristic when the cohomology has finite length over `R` in every degree and
vanishes in large degrees (`Scheme.Modules.lengthEulerChar_eq_sum_range`). Otherwise it takes junk
values: a degree of infinite length contributes `0`, and the `finsum` is `0` if infinitely many
terms are nonzero. -/
def lengthEulerChar (M : X.Modules) : ℤ :=
  ∑ᶠ i : ℕ, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ)

theorem lengthEulerChar_def (M : X.Modules) :
    lengthEulerChar R M = ∑ᶠ i : ℕ, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ) :=
  (rfl)

/-- If the cohomology of `M` vanishes in degrees `≥ n`, its length Euler characteristic is the
finite alternating sum of the lengths of `Hⁱ(X, M)` for `i < n`. -/
theorem lengthEulerChar_eq_sum_range (M : X.Modules) {n : ℕ}
    (h : ∀ i, n ≤ i → Subsingleton (Cohomology M i)) :
    lengthEulerChar R M =
      ∑ i ∈ Finset.range n, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  by_contra hn
  have := h i (by simpa using hn)
  simp [Module.length_eq_zero] at hi

/-- On a quasi-compact and quasi-separated scheme there is a degree `N` such that the length Euler
characteristic of every quasi-coherent module is the alternating sum of the lengths of its
cohomology in degrees `< N`. -/
theorem exists_lengthEulerChar_eq_sum_range (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ (M : X.Modules) [M.IsQuasicoherent], lengthEulerChar R M =
      ∑ i ∈ Finset.range N, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ) := by
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomology X
  exact ⟨N, fun M _ ↦ lengthEulerChar_eq_sum_range R M fun i hi ↦ hN M i hi⟩

/-- Isomorphic sheaves of modules have the same length Euler characteristic. -/
theorem lengthEulerChar_congr {M N : X.Modules} (e : M ≅ N) :
    lengthEulerChar R M = lengthEulerChar R N :=
  finsum_congr fun i ↦ by rw [(cohomologyBaseLinearEquivOfIso R e i).length_eq]

/-- **The Euler characteristic over a quotient ring.** If `X` lies over `Spec S` and over
`Spec R` compatibly with a surjective ring map `R → S`, then the length Euler characteristics over
`R` and over `S` agree: `R` acts on cohomology through `S`. -/
theorem lengthEulerChar_eq_of_surjective {S : Type u} [CommRing S] [Algebra R S]
    [X.Over (Spec (.of S))]
    (h : (X ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = X ↘ Spec (.of R))
    (hRS : Function.Surjective (algebraMap R S)) (M : X.Modules) :
    lengthEulerChar R M = lengthEulerChar S M :=
  finsum_congr fun i ↦ by rw [length_cohomology_eq_of_surjective h hRS M i]

/-- On an affine scheme, the length Euler characteristic of a quasi-coherent module is the length
of its module of global sections, since its higher cohomology vanishes. -/
theorem lengthEulerChar_eq_length_of_isAffine [IsAffine X] (M : X.Modules) [M.IsQuasicoherent] :
    lengthEulerChar R M = (Module.length R Γ(M, ⊤)).toNat := by
  rw [lengthEulerChar_eq_sum_range R M (n := 1) fun i hi ↦ ?_, Finset.sum_range_one, pow_zero,
    one_mul, (cohomologyZeroBaseLinearEquiv R X M).length_eq]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  infer_instance

/-- The structure sheaf of `Spec B`, for an `R`-algebra `B`, has length Euler characteristic the
length of `B` over `R`. -/
theorem lengthEulerChar_trivial_spec (B : CommRingCat.{u}) [Algebra R B] :
    lengthEulerChar R (InvertibleSheaf.trivial (Spec B)).obj = (Module.length R B).toNat := by
  rw [lengthEulerChar_eq_sum_range R _ (n := 1) fun i hi ↦ ?_, Finset.sum_range_one, pow_zero,
    one_mul, (cohomologyZeroTrivialSpecLinearEquiv R B).length_eq]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  infer_instance

/-- Over a discrete valuation ring `A` with maximal ideal `𝔪`, the structure sheaf of
`Spec (A ⧸ 𝔪 ^ n)` has length Euler characteristic `n`. -/
theorem lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal (A : Type u) [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] (n : ℕ) :
    lengthEulerChar A
      (InvertibleSheaf.trivial (Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n)))).obj = n := by
  rw [lengthEulerChar_trivial_spec]
  have h := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := A) n
  exact_mod_cast congrArg ENat.toNat h

/-! ### Additivity -/

section ShortExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

/-- The alternating sum of the lengths of `Hⁱ(X, M)` over `i < n`. -/
private def lengthSumBelow (M : X.Modules) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ)

include hS

/-- `Hⁱ(X, M₃)` lies between `Hⁱ(X, M₂)` and `Hⁱ⁺¹(X, M₁)` in the long exact sequence, so it has
finite length when they do. -/
private lemma isFiniteLength_X₃ (i : ℕ) (h₂ : IsFiniteLength R (Cohomology S.X₂ i))
    (h₁ : IsFiniteLength R (Cohomology S.X₁ (i + 1))) :
    IsFiniteLength R (Cohomology S.X₃ i) := by
  rw [← Module.length_ne_top_iff] at h₁ h₂ ⊢
  exact ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨h₂, h₁⟩)
    (length_le_add_of_exact (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS i))

/-- In degree zero, `H⁰(X, M₁) → H⁰(X, M₂)` is injective, so its image has the length of
`H⁰(X, M₁)`. -/
private lemma length_X₁_zero :
    ((Module.length R (Cohomology S.X₁ 0)).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.f 0))).toNat := by
  have := hS.mono_f
  have hinj : Function.Injective (cohomologyMapBaseLinear R X S.f 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  rw [(LinearEquiv.ofInjective _ hinj).length_eq]

/-- The kernel of `Hⁱ⁺¹(X, M₁) → Hⁱ⁺¹(X, M₂)` is the image of the connecting map out of
`Hⁱ(X, M₃)`. -/
private lemma length_X₁_succ (i : ℕ) (h : IsFiniteLength R (Cohomology S.X₁ (i + 1))) :
    ((Module.length R (Cohomology S.X₁ (i + 1))).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.f (i + 1)))).toNat +
        (Module.length R (LinearMap.range (cohomologyδBaseLinear R X hS i (i + 1) rfl))).toNat := by
  have hex : Function.Exact (cohomologyδBaseLinear R X hS i (i + 1) rfl)
      (cohomologyMapBaseLinear R X S.f (i + 1)) := by
    simpa only [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear] using
      exact_cohomologyδ_cohomologyMap hS i (i + 1) rfl
  rw [LinearMap.length_toNat_eq_length_ker_toNat_add_length_range_toNat
    (cohomologyMapBaseLinear R X S.f (i + 1)) (Module.length_ne_top_iff.mpr h),
    hex.linearMap_ker_eq]
  push_cast
  ring

/-- The kernel of `Hⁱ(X, M₂) → Hⁱ(X, M₃)` is the image of `Hⁱ(X, M₁) → Hⁱ(X, M₂)`. -/
private lemma length_X₂ (i : ℕ) (h : IsFiniteLength R (Cohomology S.X₂ i)) :
    ((Module.length R (Cohomology S.X₂ i)).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.g i))).toNat +
        (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.f i))).toNat := by
  have hex : Function.Exact (cohomologyMapBaseLinear R X S.f i)
      (cohomologyMapBaseLinear R X S.g i) := by
    simpa only [coe_cohomologyMapBaseLinear] using exact_cohomologyMap_cohomologyMap hS i
  rw [(cohomologyMapBaseLinear R X S.g i).length_toNat_eq_length_ker_toNat_add_length_range_toNat
    (Module.length_ne_top_iff.mpr h), hex.linearMap_ker_eq]
  push_cast
  ring

/-- The kernel of the connecting map out of `Hⁱ(X, M₃)` is the image of `Hⁱ(X, M₂) → Hⁱ(X, M₃)`. -/
private lemma length_X₃ (i : ℕ) (h : IsFiniteLength R (Cohomology S.X₃ i)) :
    ((Module.length R (Cohomology S.X₃ i)).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyδBaseLinear R X hS i (i + 1) rfl))).toNat +
        (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.g i))).toNat := by
  rw [LinearMap.length_toNat_eq_length_ker_toNat_add_length_range_toNat
    (cohomologyδBaseLinear R X hS i (i + 1) rfl) (Module.length_ne_top_iff.mpr h),
    (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS i).linearMap_ker_eq]
  push_cast
  ring

/-- The defect of additivity of the truncated alternating sums of lengths on a short exact
sequence is, up to sign, the length of the image of the connecting map that the truncation cuts
off. -/
private lemma lengthSumBelow_sub_sub (n : ℕ) (h₁ : ∀ i, IsFiniteLength R (Cohomology S.X₁ i))
    (h₂ : ∀ i, IsFiniteLength R (Cohomology S.X₂ i))
    (h₃ : ∀ i, IsFiniteLength R (Cohomology S.X₃ i)) :
    lengthSumBelow R S.X₂ (n + 1) - lengthSumBelow R S.X₁ (n + 1) -
        lengthSumBelow R S.X₃ (n + 1) =
      (-1) ^ (n + 1) *
        ((Module.length R (LinearMap.range (cohomologyδBaseLinear R X hS n (n + 1) rfl))).toNat :
          ℤ) := by
  induction n with
  | zero =>
    simp only [lengthSumBelow, zero_add, Finset.sum_range_one, pow_zero, one_mul]
    rw [length_X₁_zero R hS, length_X₂ R hS 0 (h₂ 0), length_X₃ R hS 0 (h₃ 0)]
    ring
  | succ n ih =>
    simp only [lengthSumBelow, Finset.sum_range_succ _ (n + 1)] at ih ⊢
    rw [length_X₁_succ R hS n (h₁ (n + 1)), length_X₂ R hS (n + 1) (h₂ (n + 1)),
      length_X₃ R hS (n + 1) (h₃ (n + 1))]
    linear_combination ih

/-- **Additivity of the length Euler characteristic.** Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short
exact sequence of sheaves of modules on a scheme over `R`, such that the cohomology of `M₁` and of
`M₂` has finite length over `R` in every degree and vanishes in degrees `≥ n`. Then
`χ_R(X, M₂) = χ_R(X, M₁) + χ_R(X, M₃)`. The third term needs no hypothesis: the long exact
sequence gives its cohomology finite length, and makes it vanish in degrees `≥ n`. -/
theorem lengthEulerChar_eq_add (h₁ : ∀ i, IsFiniteLength R (Cohomology S.X₁ i))
    (h₂ : ∀ i, IsFiniteLength R (Cohomology S.X₂ i)) {n : ℕ}
    (hv₁ : ∀ i, n ≤ i → Subsingleton (Cohomology S.X₁ i))
    (hv₂ : ∀ i, n ≤ i → Subsingleton (Cohomology S.X₂ i)) :
    lengthEulerChar R S.X₂ = lengthEulerChar R S.X₁ + lengthEulerChar R S.X₃ := by
  have h₃ : ∀ i, IsFiniteLength R (Cohomology S.X₃ i) := fun i ↦
    isFiniteLength_X₃ R hS i (h₂ i) (h₁ (i + 1))
  have hv₃ : ∀ i, n ≤ i → Subsingleton (Cohomology S.X₃ i) := fun i hi ↦
    subsingleton_cohomology_X₃ hS i (i + 1) rfl (hv₂ i hi) (hv₁ (i + 1) (by omega))
  -- The connecting map that the truncation at `n + 1` cuts off starts at `Hⁿ(X, M₃) = 0`.
  have hδ : cohomologyδBaseLinear R X hS n (n + 1) rfl = 0 := by
    have := hv₃ n le_rfl
    exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  have h := lengthSumBelow_sub_sub R hS n h₁ h₂ h₃
  rw [hδ, LinearMap.range_zero, Module.length_bot, ENat.toNat_zero, Nat.cast_zero,
    mul_zero] at h
  rw [lengthEulerChar_eq_sum_range R S.X₁ (n := n + 1) fun i hi ↦ hv₁ i (by omega),
    lengthEulerChar_eq_sum_range R S.X₂ (n := n + 1) fun i hi ↦ hv₂ i (by omega),
    lengthEulerChar_eq_sum_range R S.X₃ (n := n + 1) fun i hi ↦ hv₃ i (by omega)]
  simp only [lengthSumBelow] at h
  linarith

end ShortExact

end

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [IsClosedImmersion f] [f.IsOver (Spec (.of R))]

/-- Direct image along a closed immersion over `R` preserves the length Euler characteristic,
since it preserves cohomology as an `R`-module. -/
@[simp]
theorem lengthEulerChar_pushforward (M : X.Modules) :
    Modules.lengthEulerChar R ((Modules.pushforward f).obj M) = Modules.lengthEulerChar R M :=
  finsum_congr fun i ↦ by rw [(f.cohomologyPushforwardBaseLinearEquiv R M i).length_eq]

end AlgebraicGeometry.Scheme.Hom
