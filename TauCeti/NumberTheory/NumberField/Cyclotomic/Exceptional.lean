/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.Cyclotomic.Exceptional
public import TauCeti.NumberTheory.Cyclotomic.Tower
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank

/-!
# Exceptional number fields

A number field `F` is exceptional exactly when, at every level `ν`, some automorphism of
`F(μ_{2^ν}) / F` inverts the `2^ν`-th roots of unity, that is when `-1` lies in the image of the
Galois group in `(ZMod (2 ^ ν))ˣ` for every `ν`: the other condition for noncyclicity, that these
Galois groups have more than two elements, is automatic at large levels since their orders grow
without bound. Equivalently, the intersection `F ∩ ℚ(μ_{2^∞})` inside an algebraic closure of `F`
is totally real: an automorphism inverting the roots of unity of `F(μ_{2^ν})` acts on the
cyclotomic field `ℚ(μ_{2^ν})` as complex conjugation, so every complex embedding is real on the
elements of `F` that it fixes; conversely, total reality of the intersection makes the minimal
polynomial over `F` of a primitive root of unity real under every complex embedding, so it also
vanishes at the inverse root.

In particular a number field with a real place is exceptional, and so is every number field of
odd discriminant, which may be totally imaginary, such as `ℚ(√-7)`. These criteria need `F` to be a
number field: complex conjugation inverts all roots of unity of `ℂ`, but `ℝ` is not exceptional,
since its cyclotomic Galois groups have at most two elements.

## Main results

* `TauCeti.IsExceptional.iff_forall_exists_apply_eq_inv`: a number field is exceptional exactly
  when every two-power cyclotomic extension has an automorphism inverting the roots of unity.
* `TauCeti.IsExceptional.iff_inf_cyclotomic_isTotallyReal`: a number field is exceptional exactly
  when its intersection with `ℚ(μ_{2^∞})` is totally real.
* `TauCeti.IsExceptional.of_nrRealPlaces_pos`: a number field with a real place is exceptional.
* `TauCeti.IsExceptional.of_odd_discr`: a number field of odd discriminant is exceptional.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, §2, the remarks following
  Proposition 2.3.
-/

public section

open Filter NumberField Polynomial

namespace TauCeti

namespace IsExceptional

/-- If a complex embedding `φ` sends the coefficients of `P` to real numbers, then `P` vanishes at
the inverse of each root that is a root of unity, since `φ` sends that inverse to the complex
conjugate. -/
private theorem eval_inv_eq_zero {Ω : Type*} [Field Ω] (φ : Ω →+* ℂ) {P : Polynomial Ω}
    (hP : ∀ i, star (φ (P.coeff i)) = φ (P.coeff i)) {n : ℕ} (hn : n ≠ 0) {z : Ω}
    (hz : z ^ n = 1) (h : P.eval z = 0) : P.eval z⁻¹ = 0 := by
  have hz' : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) hn
  have h' := congrArg (fun w ↦ star (φ w)) h
  simp only [← eval₂_at_apply, eval₂_eq_sum_range, star_sum, star_mul', star_pow, hP, map_zero,
    star_zero] at h'
  apply φ.injective
  rw [← eval₂_at_apply, eval₂_eq_sum_range, map_inv₀, Complex.inv_eq_conj hz', map_zero]
  exact h'

variable {F : Type*} [Field F] [NumberField F]

/-- **The image criterion.** A number field is exceptional exactly when, at every level `ν`, some
automorphism of `F(μ_{2^ν}) / F` inverts the `2 ^ ν`-th roots of unity, that is when `-1` lies in
the image of `Gal(F(μ_{2^ν}) / F)` in `(ZMod (2 ^ ν))ˣ` for every `ν`. -/
theorem iff_forall_exists_apply_eq_inv :
    IsExceptional F ↔ ∀ ν : ℕ, ∃ σ : Gal(CyclotomicField (2 ^ ν) F/F),
      ∀ x : CyclotomicField (2 ^ ν) F, x ^ 2 ^ ν = 1 → σ x = x⁻¹ := by
  refine ⟨fun h ν ↦ h.exists_apply_eq_inv ν _, fun h ↦ ?_⟩
  -- At the level `ν = [F : ℚ] + 3` the Galois group has order divisible by `4`, so it is
  -- noncyclic once it contains an automorphism inverting the roots of unity.
  let ν := 2 + Module.finrank ℚ F + 1
  let L := CyclotomicField (2 ^ ν) F
  have : IsGalois F L := IsCyclotomicExtension.isGalois {2 ^ ν} F L
  have : FiniteDimensional F L := IsCyclotomicExtension.finiteDimensional {2 ^ ν} F L
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ ν) F L
  have h4 := hζ.pow_dvd_finrank_adjoin (n := 2) two_ne_zero
  rw [IntermediateField.adjoin_eq_top_of_algebra _ _
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ), IntermediateField.finrank_top',
    ← IsGalois.card_aut_eq_finrank] at h4
  refine of_not_isCyclic ν L ((IsCyclotomicExtension.not_isCyclic_aut_two_pow_iff F L).2 ⟨h ν, ?_⟩)
  have := Nat.le_of_dvd Nat.card_pos h4
  omega

/-- **A number field with a real place is exceptional.** -/
theorem of_nrRealPlaces_pos (h : 0 < InfinitePlace.nrRealPlaces F) : IsExceptional F := by
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace F, w.IsReal := by
    by_contra! hc
    exact h.ne' (nrRealPlaces_eq_zero_iff.2
      ⟨fun w ↦ InfinitePlace.not_isReal_iff_isComplex.1 (hc w)⟩)
  have hφ : ComplexEmbedding.IsReal w.embedding := InfinitePlace.isReal_iff.1 hw
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  refine iff_forall_exists_apply_eq_inv.2 fun ν ↦ ?_
  have hζ := Complex.isPrimitiveRoot_exp (2 ^ ν) (by positivity)
  rw [hζ.exists_apply_eq_inv_iff_aeval_inv, ← eval_map_algebraMap]
  refine eval_inv_eq_zero (RingHom.id ℂ) (fun i ↦ ?_) (by positivity) hζ.pow_eq_one ?_
  · rw [coeff_map, RingHom.id_apply]
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hφ) _
  · rw [eval_map_algebraMap]
    exact minpoly.aeval F _

/-- **The totally real criterion.** A number field `F` is exceptional exactly when its
intersection with `ℚ(μ_{2^∞})`, the field generated by the roots of unity of two-power order,
is totally real, both taken inside an algebraic closure `Ω` of `F`. -/
theorem iff_inf_cyclotomic_isTotallyReal (Ω : Type*) [Field Ω] [CharZero Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] :
    IsExceptional F ↔
      IsTotallyReal ↥((IsScalarTower.toAlgHom ℚ F Ω).fieldRange ⊓ cyclotomicTower 2 ℚ Ω) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ F Ω
  have hK : IsTotallyReal ↥((IsScalarTower.toAlgHom ℚ F Ω).fieldRange ⊓ cyclotomicTower 2 ℚ Ω) ↔
      ((IsScalarTower.toAlgHom ℚ F Ω).fieldRange ⊓ cyclotomicTower 2 ℚ Ω).toSubfield ≤
        maximalRealSubfield Ω :=
    isTotallyReal_iff_le_maximalRealSubfield
      (E := ((IsScalarTower.toAlgHom ℚ F Ω).fieldRange ⊓ cyclotomicTower 2 ℚ Ω).toSubfield)
  rw [hK, iff_forall_exists_apply_eq_inv]
  refine ⟨fun h x ⟨⟨f, hf⟩, hx⟩ φ ↦ ?_, fun h ν ↦ ?_⟩
  · -- An automorphism of `Ω / F` inverting the roots of unity of order `2 ^ ν` turns `φ` into its
    -- complex conjugate on `ℚ(μ_{2^ν})`, and it fixes `x ∈ F`.
    obtain ⟨ν, hxν⟩ := mem_cyclotomicTower_iff.1 hx
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (2 ^ ν)
    obtain ⟨σ, hσ⟩ := (hζ.exists_apply_eq_inv_iff_aeval_inv_of_normal (F := F)).2
      ((hζ.exists_apply_eq_inv_iff_aeval_inv _).1 (h ν))
    have hle : (IntermediateField.adjoin ℚ {y : Ω | y ^ 2 ^ ν = 1}).toSubfield ≤
        (φ.comp (σ : Ω →+* Ω)).eqLocusField ((starRingEnd ℂ).comp φ) := by
      refine IntermediateField.adjoin_le_subfield ℚ _ ?_ fun y (hy : y ^ 2 ^ ν = 1) ↦ ?_
      · rintro _ ⟨q, rfl⟩
        simp
      · have hy' : ‖φ y‖ = 1 :=
          Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hy, map_one]) (by positivity)
        simp [hσ y hy, ← Complex.inv_eq_conj hy']
    have hfix := hle hxν
    rw [RingHom.mem_eqLocusField, RingHom.comp_apply, RingHom.comp_apply, ← hf] at hfix
    rw [← hf, Complex.star_def, ← hfix]
    simp
  · -- The coefficients of the minimal polynomial of `ζ` over `F` lie in `F ∩ ℚ(μ_{2^∞})`, so they
    -- are real under every complex embedding of `Ω`.
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (2 ^ ν)
    rw [hζ.exists_apply_eq_inv_iff_aeval_inv, ← eval_map_algebraMap]
    let φ : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
    refine eval_inv_eq_zero φ (fun i ↦ ?_) (by positivity) hζ.pow_eq_one ?_
    · rw [coeff_map]
      exact h ⟨⟨_, rfl⟩, algebraMap_coeff_minpoly_mem_cyclotomicTower hζ.pow_eq_one i⟩ φ
    · rw [eval_map_algebraMap]
      exact minpoly.aeval F _

/-- **A number field of odd discriminant is exceptional.** For example `ℚ(√-7)`, of discriminant
`-7`, is exceptional, although it has no real place. -/
theorem of_odd_discr (h : Odd (discr F)) : IsExceptional F :=
  of_irreducible_cyclotomic (ν := 3) le_rfl <|
    IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank F
      (CyclotomicField (2 ^ 3) F) (IsCyclotomicExtension.finrank_eq_totient F _ (2 ^ 3)
        ((Nat.coprime_two_right.2 (Int.natAbs_odd.2 h)).pow_right 3)).ge

end IsExceptional

end TauCeti
