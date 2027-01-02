/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Basic facts about algebraic integers

Basic facts about tuples `y : ι → 𝓞 K` of algebraic integers and their images in `K`, about
the integers inside the ring of integers of a number field: an algebraic integer that is rational
is an integer, about descent of integral elements along field extensions, and about maps from
integral rings to the ring of integers.

## Main results

* `NumberField.RingOfIntegers.exists_algebra_isScalarTower_isIntegral`: a homomorphism to `K` from a
  ring that is integral over `ℤ` factors through `𝓞 K`.
* `NumberField.RingOfIntegers.coe_tuple_eq_zero_iff`: a tuple of algebraic integers is zero
  exactly when its image in `K` is zero.
* `NumberField.RingOfIntegers.exists_intCast_eq_of_coe_mem_range`: an algebraic integer that is
  rational is an integer.
* `NumberField.RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range`: an integer of a field
  extension descends to a base integer precisely when its field value descends.
* `NumberField.RingOfIntegers.charZero_of_heightOneSpectrum`: a field whose ring of integers has a
  height-one prime has characteristic zero.
* `NumberField.RingOfIntegers.algebraMap_surjective_of_eq_top`: if a subfield `F` of `K` is all
  of `K`, the map `𝓞 F → 𝓞 K` is surjective.
* `NumberField.RingOfIntegers.exists_basis_sum_algebraMap`: for an extension `L / F` of
  number fields, every `ℤ`-basis of `𝓞 F` extends to a `ℤ`-basis of `𝓞 L`.
* `IntermediateField.toSubalgebra_le_of_forall_isIntegral_mem`: an embedded number field lies
  in a rational subalgebra if all its algebraic integers lie there.
* `Submodule.exists_zsmul_mem_of_mem_span`: for an algebraic extension `K` of `ℚ`, a vector in the
  `K`-span of an `𝓞 K`-submodule of a `K`-vector space has a nonzero integer multiple in it.
-/

public section

namespace NumberField.RingOfIntegers

/-- If a ring `R` is integral over `ℤ`, every homomorphism from `R` to a field `K` factors through
`𝓞 K`, and `𝓞 K` is integral over `R`. For example, `R` can be another model of the ring of integers
of `K`, such as `ℤ` for `K = ℚ`. -/
theorem exists_algebra_isScalarTower_isIntegral (R K : Type*) [CommRing R]
    [Algebra.IsIntegral ℤ R] [Field K] [Algebra R K] :
    ∃ _ : Algebra R (𝓞 K), IsScalarTower R (𝓞 K) K ∧ Algebra.IsIntegral R (𝓞 K) := by
  let : Algebra R (𝓞 K) := (IsIntegralClosure.lift ℤ (𝓞 K) K : R →ₐ[ℤ] 𝓞 K).toRingHom.toAlgebra
  exact ⟨inferInstance, .of_algebraMap_eq fun r ↦
    (IsIntegralClosure.algebraMap_lift ℤ (𝓞 K) K r).symm, .tower_top (R := ℤ)⟩

variable {K : Type*} [Field K] {ι : Type*}

/-- If a set contains a fixed nonzero natural multiple of every algebraic integer's
image, it contains a nonzero natural multiple of the image of each algebraic element. -/
theorem exists_nat_mul_mem_of_forall_mem
    {A : Type*} [Semiring A] {f : ℕ} (hf : f ≠ 0)
    (φ : K →+* A) {S : Set A} (hφ : ∀ a : 𝓞 K, (f : A) * φ (a : K) ∈ S)
    {x : K} (hx : IsAlgebraic ℤ x) : ∃ m : ℕ, m ≠ 0 ∧ (m : A) * φ x ∈ S := by
  obtain ⟨m, a, hm, ha⟩ := hx.exists_nsmul_eq (𝓞 K)
  refine ⟨f * m, mul_ne_zero hf hm, ?_⟩
  rw [Nat.cast_mul, mul_assoc, ← map_natCast φ m, ← map_mul]
  rw [← nsmul_eq_mul m x, ha, ← coe_eq_algebraMap]
  exact hφ a

/-- A tuple of algebraic integers is zero exactly when its image in `K` is zero. -/
@[simp]
theorem coe_tuple_eq_zero_iff {y : ι → 𝓞 K} : (fun i ↦ (y i : K)) = 0 ↔ y = 0 := by
  simp [funext_iff]

/-- An algebraic integer that is rational is an integer. -/
theorem exists_intCast_eq_of_coe_mem_range [CharZero K] {y : 𝓞 K}
    (hy : (y : K) ∈ Set.range (algebraMap ℚ K)) : ∃ m : ℤ, (m : 𝓞 K) = y := by
  obtain ⟨m, hm⟩ := (IsIntegralClosure.mem_range_algebraMap ℤ (B := ℚ) (isIntegral_coe y)).mp hy
  exact ⟨m, ext (by simpa using hm)⟩

/-- An integer of a field extension is the image of a base integer if and only if its
value in the extension field is the image of a base field element. -/
theorem mem_range_algebraMap_iff_coe_mem_range {L : Type*} [Field L] [Algebra K L] (z : 𝓞 L) :
    z ∈ Set.range (algebraMap (𝓞 K) (𝓞 L)) ↔ (z : L) ∈ Set.range (algebraMap K L) := by
  rw [IsIntegralClosure.mem_range_algebraMap (𝓞 K) (B := K) z.isIntegral_coe]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L t⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, ext ((IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L t).symm.trans ht)⟩

/-- If a subfield `F` of `K` is all of `K`, the map `𝓞 F → 𝓞 K` is surjective. -/
theorem algebraMap_surjective_of_eq_top {F : Subfield K} (hF : F = ⊤) :
    Function.Surjective (algebraMap (𝓞 F) (𝓞 K)) := fun z ↦
  (mem_range_algebraMap_iff_coe_mem_range z).2 ⟨⟨z, hF ▸ Subfield.mem_top _⟩, rfl⟩

open Module in
/-- **An integral basis adapted to a subfield.** For an extension `L / F` of number fields, every
`ℤ`-basis `b` of `𝓞 F` extends to a `ℤ`-basis `e` of `𝓞 L`: each `e (inl i)` is the image of `b i`,
and the `inr` coordinates in `e` vanish on the image of `𝓞 F`. -/
theorem exists_basis_sum_algebraMap {F : Type*} (L : Type*) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (b : Basis ι ℤ (𝓞 F)) :
    ∃ e : Basis (ι ⊕ Fin (finrank ℚ L - finrank ℚ F)) ℤ (𝓞 L),
      (∀ i, e (.inl i) = algebraMap (𝓞 F) (𝓞 L) (b i)) ∧
      ∀ y ∈ Set.range (algebraMap (𝓞 F) (𝓞 L)), ∀ j, e.repr y (.inr j) = 0 := by
  let f : 𝓞 F →ₗ[ℤ] 𝓞 L := (Algebra.linearMap (𝓞 F) (𝓞 L)).restrictScalars ℤ
  have hf (a : 𝓞 F) : f a = algebraMap (𝓞 F) (𝓞 L) a := by
    simp only [f, LinearMap.restrictScalars_apply, Algebra.linearMap_apply]
  have hfinj : Function.Injective f := by
    simpa only [Function.Injective, hf] using algebraMap.injective F L
  -- The image of `𝓞 F` is the preimage of the `F`-subspace `F` of `L`.
  have hN : LinearMap.range f = ((LinearMap.range (Algebra.linearMap F L)).restrictScalars ℤ).comap
      ((Algebra.linearMap (𝓞 L) L).restrictScalars ℤ) := by
    ext y
    simpa only [hf, LinearMap.mem_range, Submodule.mem_comap, Submodule.restrictScalars_mem,
      LinearMap.restrictScalars_apply, Algebra.linearMap_apply, Set.mem_range]
      using mem_range_algebraMap_iff_coe_mem_range y
  have : IsTorsionFree ℤ (𝓞 L ⧸ LinearMap.range f) := by
    rw [hN]
    infer_instance
  have hq : finrank ℤ (𝓞 L ⧸ LinearMap.range f) = finrank ℚ L - finrank ℚ F := by
    rw [Submodule.finrank_quotient, LinearMap.finrank_range_of_inj hfinj, rank, rank]
  refine ⟨(b.map (LinearEquiv.ofInjective f hfinj)).sumQuot (finBasisOfFinrankEq ℤ _ hq),
    fun i ↦ ?_, fun y hy j ↦ ?_⟩
  · rw [Basis.sumQuot_inl, Basis.map_apply, LinearEquiv.ofInjective_apply, hf]
  · have hy' : y ∈ LinearMap.range f := by
      obtain ⟨a, rfl⟩ := hy
      exact ⟨a, hf a⟩
    exact Basis.sumQuot_repr_inr_of_mem _ _ y hy' _

open IsDedekindDomain in
/-- A field with a height-one prime in its ring of integers `𝓞 K` has characteristic zero. -/
theorem charZero_of_heightOneSpectrum (v : HeightOneSpectrum (𝓞 K)) : CharZero K := by
  -- In positive characteristic every integral element is algebraic over the prime field, so `𝓞 K`
  -- is a field, which has no height-one prime.
  by_contra hK
  obtain ⟨p, hp⟩ : ∃ p, CharP K p := CharP.exists K
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hK (CharP.charP_to_charZero K)
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp0⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have hfield : IsField (𝓞 K) := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
    have hxF : (x : K) ≠ 0 := fun h ↦ hx (RingOfIntegers.ext h)
    have hint : IsIntegral (ZMod p) (x : K) := x.isIntegral_coe.tower_top
    have halg : IsAlgebraic (ZMod p) (x : K) := hint.isAlgebraic
    have hinv : IsIntegral (ZMod p) (x : K)⁻¹ := halg.inv.isIntegral
    exact ⟨⟨(x : K)⁻¹, isIntegral_trans (R := ℤ) (A := ZMod p) _ hinv⟩,
      RingOfIntegers.ext (mul_inv_cancel₀ hxF)⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel ha0
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hb ▸ v.asIdeal.mul_mem_right b ha))

end NumberField.RingOfIntegers

namespace IntermediateField

/-- An embedded number field is contained in a rational subalgebra if all of its
algebraic integers belong to the subalgebra. -/
theorem toSubalgebra_le_of_forall_isIntegral_mem {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : IntermediateField ℚ Ω) [NumberField K] (T : Subalgebra ℚ Ω)
    (hT : ∀ a : K, IsIntegral ℤ a → K.val a ∈ T) : K.toSubalgebra ≤ T := by
  have hle : (⊤ : Submodule ℚ K) ≤ (T.comap K.val).toSubmodule := by
    rw [← (NumberField.integralBasis K).span_eq, Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [NumberField.integralBasis_apply]
    exact hT _ (NumberField.RingOfIntegers.basis K i).property
  exact fun a ha ↦ hle (Submodule.mem_top (x := (⟨a, ha⟩ : K)))

end IntermediateField

namespace Submodule

open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Let `K` be an algebraic extension of `ℚ`, not necessarily finite. Every vector `x` in the
`K`-span of an `𝓞 K`-submodule `M` of a `K`-vector space has a nonzero integer multiple in `M`, as
`K` is the localization of `𝓞 K` at the nonzero integers. -/
theorem exists_zsmul_mem_of_mem_span {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] {M : Submodule (𝓞 K) V} {x : V} (hx : x ∈ span K (M : Set V)) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ M := by
  have := IsIntegralClosure.isLocalization ℤ ℚ K (𝓞 K)
  obtain ⟨y, hy, z, rfl⟩ :=
    (IsLocalization.mem_span_iff (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰)).mp hx
  obtain ⟨m, hm, hmz⟩ := Submonoid.mem_map.mp z.property
  refine ⟨m, nonZeroDivisors.ne_zero hm, ?_⟩
  have h : (m : K) = algebraMap (𝓞 K) K z := by simp [← hmz]
  rw [span_eq] at hy
  simpa [← Int.cast_smul_eq_zsmul K, smul_smul, h, IsLocalization.mk'_spec'] using hy

end Submodule
