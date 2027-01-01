/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.Ideal.Quotient.AlgHom

/-!
# Spectra under unit-reflecting algebra homomorphisms, of `1 + k a`, and of integral elements

Every algebra homomorphism `φ` satisfies `spectrum R (φ a) ⊆ spectrum R a`
(`AlgHom.spectrum_apply_subset`). When `φ` also reflects units, the inclusion is an equality.
This is the algebraic form of spectral permanence: it holds for the inclusion of an
inverse-closed subalgebra, and for the complexification of real operators.

More generally, if units in the image of `Φ` lift to source units, an algebra homomorphism `χ`
killing the kernel of `Φ` satisfies `spectrum R (χ a) ⊆ spectrum R (Φ a)`
(`AlgHom.spectrum_apply_subset_of_ker_le`); in particular, over a nontrivial commutative ring `R`,
an `R`-valued such `χ` takes values in the image spectrum (`AlgHom.apply_mem_spectrum_of_ker_le`).
This is the algebraic input to extending characters from dense homomorphic images of Banach
algebras.

Over an algebraically closed field, a nonzero polynomial evaluated at `a` is a unit exactly
when it has no zero in the spectrum of `a` (`Polynomial.isUnit_aeval_iff_forall_mem_spectrum`).

Over a field, `1 + k a` is invertible exactly when `1 + k x` does not vanish on the spectrum of
`a` (`spectrum.isUnit_one_add_smul_iff`): for `k ≠ 0` the spectrum of `1 + k a` is the image of
that of `a` under `x ↦ 1 + k x`. In particular, in a real algebra whose nonnegative elements have
nonnegative spectrum, `1 + t b` is invertible for a nonnegative `b` and `t ≥ 0`
(`spectrum.isUnit_one_add_smul_of_nonneg`). If `a` has countable spectrum, then `1 + k a` is
invertible for all but countably many `k` (`spectrum.countable_setOf_not_isUnit_one_add_smul`).

Over a linearly ordered field, if nonnegative elements have nonnegative spectrum,
`0 ≤ c` and `0 ≤ a (c - a)`, then the spectrum of `a` lies in `[0, c]`
(`spectrum.subset_Icc_of_mul_algebraMap_sub_nonneg`).

Over a commutative ring, `x ↦ c - x` carries the spectrum of `a` without `0` onto the spectrum of
`c - a` without `c` (`spectrum.algebraMap_sub_sdiff_singleton`, and `spectrum.one_sub_sdiff_one`
for `c = 1`).

A scalar `z` lies outside the spectrum of `a` exactly when `z • 1 - a` is a unit
(`spectrum.notMem_iff_isUnit_smul_one_sub`).

An integral element over a field has finite spectrum (`IsIntegral.finite_spectrum`): its spectrum
consists of roots of a monic annihilating polynomial. In particular every element of a
finite-dimensional algebra over a field has finite spectrum
(`spectrum.finite_of_finiteDimensional`). Hence an integral algebra over an infinite field is
spanned by its units (`Algebra.span_setOf_isUnit_eq_top`).

For a commutative algebra `A` over a field `k` whose residue fields at maximal ideals are integral
over `k` (for instance, `A` integral over `k`), and an algebraically closed extension `K` of `k`,
the spectrum of `a : A` consists of the scalars `μ` for which some `k`-algebra
homomorphism `χ : A →ₐ[k] K` has `χ a = μ` (`spectrum.mem_iff_exists_algHom`): a nonunit lies in
a maximal ideal, and maximal ideals are kernels of such homomorphisms.

Over a semifield, the spectrum of zero is contained in the singleton zero even for a trivial
algebra (`spectrum.zero_subset`).

## References

* G. K. Pedersen, *Analysis Now*, §4.2, Exercises 11–12, for the scalar character argument.
-/

public section

namespace AlgHom

variable {F R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [FunLike F A B] [AlgHomClass F R A B]

/-- An algebra homomorphism which reflects units preserves spectra. -/
@[simp]
theorem spectrum_apply_eq (φ : F) [IsLocalHom φ] (a : A) :
    spectrum R (φ a) = spectrum R a := by
  ext r
  simp only [spectrum.mem_iff, ← isUnit_map_iff φ (algebraMap R A r - a), map_sub,
    AlgHomClass.commutes]

/-- If units in the image of `Φ` lift to units, then a homomorphism `χ` killing the kernel of `Φ`
can only shrink spectra relative to `Φ`. -/
theorem spectrum_apply_subset_of_ker_le {G C : Type*} [Ring C] [Algebra R C] [FunLike G A C]
    [AlgHomClass G R A C] (Φ : F)
    (hUnits : ∀ a : A, IsUnit (Φ a) → ∃ b : A, IsUnit b ∧ Φ b = Φ a)
    (χ : G) (hχ : RingHom.ker (Φ : A →+* B) ≤ RingHom.ker (χ : A →+* C)) (a : A) :
    spectrum R (χ a) ⊆ spectrum R (Φ a) := by
  intro r hr
  rw [spectrum.mem_iff] at hr ⊢
  intro h
  obtain ⟨b, hb, hbΦ⟩ := hUnits (algebraMap R A r - a) (by simpa [AlgHomClass.commutes] using h)
  have hk : b - (algebraMap R A r - a) ∈ RingHom.ker (χ : A →+* C) :=
    hχ (by simp [RingHom.mem_ker, hbΦ])
  rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, sub_eq_zero] at hk
  exact hr (by simpa [hk, AlgHomClass.commutes] using hb.map χ)

/-- Over a nontrivial commutative ring, a scalar-valued homomorphism `χ` killing the kernel of `Φ`
satisfies `χ a ∈ spectrum R (Φ a)`, provided that units in the image of `Φ` lift to units. -/
theorem apply_mem_spectrum_of_ker_le {R A B F G : Type*} [CommRing R] [Nontrivial R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] [FunLike F A B] [AlgHomClass F R A B] [FunLike G A R]
    [AlgHomClass G R A R] (Φ : F)
    (hUnits : ∀ a : A, IsUnit (Φ a) → ∃ b : A, IsUnit b ∧ Φ b = Φ a)
    (χ : G) (hχ : RingHom.ker (Φ : A →+* B) ≤ RingHom.ker (χ : A →+* R)) (a : A) :
    χ a ∈ spectrum R (Φ a) :=
  spectrum_apply_subset_of_ker_le Φ hUnits χ hχ a (by simp [spectrum.mem_iff])

end AlgHom

open Polynomial in
/-- A nonzero polynomial evaluated at an algebra element is a unit precisely when it
does not vanish on the spectrum. The nonzero hypothesis matters for an empty spectrum. -/
theorem Polynomial.isUnit_aeval_iff_forall_mem_spectrum {𝕜 A : Type*} [Field 𝕜]
    [IsAlgClosed 𝕜] [Ring A] [Algebra 𝕜 A] {p : 𝕜[X]} (hp : p ≠ 0) {a : A} :
    IsUnit (aeval a p) ↔ ∀ z ∈ spectrum 𝕜 a, p.eval z ≠ 0 := by
  rcases le_or_gt p.degree 0 with hd | hd
  · rw [eq_C_of_degree_le_zero hd] at hp ⊢
    have hc := C_ne_zero.mp hp
    simp only [aeval_C, eval_C]
    exact iff_of_true ((isUnit_iff_ne_zero.mpr hc).map (algebraMap 𝕜 A)) (fun _ _ ↦ hc)
  rw [← spectrum.zero_notMem_iff 𝕜, spectrum.map_polynomial_aeval_of_degree_pos a p hd]
  exact ⟨fun h z hz he ↦ h ⟨z, hz, he⟩, fun h ⟨z, hz, he⟩ ↦ h z hz he⟩

open Polynomial in
/-- An integral element of an algebra over a field has finite spectrum. -/
theorem IsIntegral.finite_spectrum {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {a : A}
    (ha : IsIntegral 𝕜 a) : (spectrum 𝕜 a).Finite := by
  nontriviality A
  obtain ⟨p, hp, hpa⟩ := ha
  refine (Polynomial.finite_setOfPred_isRoot hp.ne_zero).subset fun k hk ↦ ?_
  have := spectrum.subset_polynomial_aeval a p ⟨k, hk, rfl⟩
  rw [← aeval_def] at hpa
  rw [hpa, spectrum.zero_eq, Set.mem_singleton_iff] at this
  exact this

namespace spectrum

/-- Over a semifield, the spectrum of zero is contained in the singleton zero. -/
theorem zero_subset {R A : Type*} [Semifield R] [Ring A] [Algebra R A] :
    spectrum R (0 : A) ⊆ ({0} : Set R) := by
  intro x hx
  by_contra h
  have hx0 : x ≠ 0 := fun h0 ↦ h (Set.mem_singleton_iff.mpr h0)
  rw [mem_iff, sub_zero] at hx
  exact hx ((isUnit_iff_ne_zero.mpr hx0).map (algebraMap R A))

/-- A scalar is outside the spectrum of an element exactly when `z • 1 - a` is a unit. This is
`spectrum.notMem_iff` with the scalar acting by `z • 1`, the form that operators come in. -/
theorem notMem_iff_isUnit_smul_one_sub {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {a : A} {z : R} : z ∉ spectrum R a ↔ IsUnit (z • (1 : A) - a) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]

open scoped Pointwise in
/-- Away from `c`, the spectrum of `c - a` consists of the scalars `c - x` for `x` in the spectrum
of `a` away from `0`. This is `spectrum.singleton_sub_eq` with one point removed on each side. -/
theorem algebraMap_sub_sdiff_singleton {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a : A) (c : R) :
    spectrum R (algebraMap R A c - a) \ {c} = {c} - (spectrum R a \ {0}) := by
  rw [← singleton_sub_eq, Set.singleton_sub, Set.singleton_sub,
    Set.image_sdiff sub_right_injective, Set.image_singleton, sub_zero]

open scoped Pointwise in
/-- Away from `1`, the spectrum of `1 - a` consists of the scalars `1 - x` for `x` in the spectrum
of `a` away from `0`. This is `spectrum.algebraMap_sub_sdiff_singleton` at `c = 1`. -/
theorem one_sub_sdiff_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a : A) :
    spectrum R (1 - a) \ {1} = {1} - (spectrum R a \ {0}) := by
  rw [← algebraMap_sub_sdiff_singleton, map_one]

/-- Over a field, `1 + k a` is invertible exactly when `1 + k x` does not vanish on the spectrum
of `a`. -/
theorem isUnit_one_add_smul_iff {R A : Type*} [Field R] [Ring A] [Algebra R A] {a : A} {k : R} :
    IsUnit (1 + k • a) ↔ ∀ x ∈ spectrum R a, 1 + k * x ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  -- The spectrum of `1 + k a` is the image of that of `a` under `x ↦ 1 + k x`.
  have hσ : spectrum R (1 + k • a) = (fun x ↦ 1 + k * x) '' spectrum R a := by
    have h₁ := singleton_add_eq (Units.mk0 k hk • a) (1 : R)
    have h₂ := unit_smul_eq_smul a (Units.mk0 k hk)
    simp only [map_one, Units.smul_mk0] at h₁ h₂
    rw [← h₁, h₂, Set.singleton_add, ← Set.image_smul, Set.image_image]
    simp only [smul_eq_mul]
  rw [← zero_notMem_iff R, hσ]
  simp

/-- If `a` has countable spectrum, then `1 + k a` is a unit for all but countably many scalars
`k`. -/
theorem countable_setOf_not_isUnit_one_add_smul {R A : Type*} [Field R] [Ring A] [Algebra R A]
    {a : A} (ha : (spectrum R a).Countable) : {k : R | ¬IsUnit (1 + k • a)}.Countable := by
  refine (ha.image fun x ↦ -x⁻¹).mono fun k hk ↦ ?_
  obtain ⟨x, hx, hkx⟩ : ∃ x ∈ spectrum R a, 1 + k * x = 0 := by
    simpa [isUnit_one_add_smul_iff] using hk
  exact ⟨x, hx, neg_eq_iff_eq_neg.mpr
    (eq_inv_of_mul_eq_one_left (by linear_combination -hkx)).symm⟩

/-- In a real algebra whose nonnegative elements have nonnegative spectrum, `1 + t b` is invertible
for a nonnegative `b` and `t ≥ 0`: `1 + t x` does not vanish on the spectrum of `b`. The hypothesis
on spectra is needed: for the entrywise order on real `2 × 2` matrices, the nonnegative matrix `b`
that swaps the coordinates has eigenvalue `-1`, and `1 + b` is singular. -/
theorem isUnit_one_add_smul_of_nonneg {A : Type*} [Ring A] [PartialOrder A] [Algebra ℝ A]
    [NonnegSpectrumClass ℝ A] {b : A} (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) : IsUnit (1 + t • b) :=
  isUnit_one_add_smul_iff.2 fun x hx ↦
    (by have := spectrum_nonneg_of_nonneg hb hx; positivity : (0 : ℝ) < 1 + t * x).ne'

open Polynomial in
/-- If nonnegative elements have nonnegative spectrum and `0 ≤ c`, then positivity of
`a (c - a)` confines the spectrum of `a` to `[0, c]`. -/
theorem subset_Icc_of_mul_algebraMap_sub_nonneg {𝕜 A : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Ring A] [PartialOrder A] [Algebra 𝕜 A] [NonnegSpectrumClass 𝕜 A]
    {a : A} {c : 𝕜} (hc : 0 ≤ c) (h : 0 ≤ a * (algebraMap 𝕜 A c - a)) :
    spectrum 𝕜 a ⊆ Set.Icc 0 c := by
  intro x hx
  have hx' := subset_polynomial_aeval a (X * (C c - X)) ⟨x, hx, rfl⟩
  simp only [eval_mul, eval_X, eval_sub, eval_C, aeval_mul, aeval_X, map_sub, aeval_C] at hx'
  apply (sub_mul_sub_nonpos_iff x hc).mp
  rw [sub_zero, ← neg_sub c, mul_neg, neg_nonpos]
  exact spectrum_nonneg_of_nonneg h hx'

/-- An element of a finite-dimensional algebra over a field has finite spectrum. -/
theorem finite_of_finiteDimensional {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    [FiniteDimensional 𝕜 A] (a : A) : (spectrum 𝕜 a).Finite :=
  (IsIntegral.of_finite 𝕜 a).finite_spectrum

/-- **An integral algebra over an infinite field is spanned by its units.** -/
theorem _root_.Algebra.span_setOf_isUnit_eq_top (𝕜 A : Type*) [Field 𝕜] [Infinite 𝕜] [Ring A]
    [Algebra 𝕜 A] [Algebra.IsIntegral 𝕜 A] : Submodule.span 𝕜 {a : A | IsUnit a} = ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ ?_
  have ha : IsIntegral 𝕜 a := Algebra.IsIntegral.isIntegral a
  -- The element `c - a` is a unit for all but finitely many scalars `c`.
  obtain ⟨c, hc⟩ := ha.finite_spectrum.infinite_compl.nonempty
  rw [Set.mem_compl_iff, notMem_iff_isUnit_smul_one_sub] at hc
  rw [← sub_sub_cancel (c • 1) a]
  exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span isUnit_one))
    (Submodule.subset_span hc)

/-- For a commutative algebra `A` over a field `k` whose residue fields at maximal ideals are
integral over `k`, and an algebraically closed extension `K` of `k`, a scalar `μ` lies in the
spectrum of `a` exactly when `χ a = μ` for some `k`-algebra homomorphism `χ : A →ₐ[k] K`. -/
theorem mem_iff_exists_algHom {k : Type*} (K : Type*) {A : Type*} [Field k] [Field K]
    [IsAlgClosed K] [Algebra k K] [CommRing A] [Algebra k A]
    (hA : ∀ m : Ideal A, m.IsMaximal → Algebra.IsIntegral k (A ⧸ m))
    {a : A} {μ : k} : μ ∈ spectrum k a ↔ ∃ χ : A →ₐ[k] K, χ a = algebraMap k K μ := by
  refine ⟨fun ha ↦ ?_, fun ⟨χ, hχ⟩ ↦ AlgHom.spectrum_apply_subset χ a ?_⟩
  · obtain ⟨χ, hχ⟩ := TauCeti.exists_algHom_apply_eq_of_sub_mem_nonunits K hA
      (mem_nonunits_iff.mpr (mem_iff.mp ha))
    exact ⟨χ, by rw [← hχ, AlgHom.commutes]⟩
  · rw [hχ, scalar_eq]
    exact Set.mem_singleton μ

end spectrum
