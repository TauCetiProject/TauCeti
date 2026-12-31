/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Frobenius power subfields over perfect constants

If `k` is perfect of exponential characteristic `p`, the `p^n`-th powers in an extension `F`
form an intermediate field of `F / k`. Iterated Frobenius identifies `F` with this field,
semilinearly over the corresponding Frobenius automorphism of `k`. The construction uses
Mathlib's `RingHom.fieldRange` and `RingHom.rangeRestrictFieldEquiv`.

This distinguishes an isomorphism of abstract fields preserving the constant subfield from a
`k`-algebra isomorphism: Frobenius need not fix each element of `k`.

For any field `k` of exponential characteristic `p`, the elements of the subfield `k ^ p(a)` have
`p`-th roots in `k⟮α⟯` whenever `α ^ p = a`. This is how symbols are divided by `p` in Milnor
K-theory over fields with `[k : k ^ p] = p`.

## Main results

* `TauCeti.frobeniusPowers`, `TauCeti.iterateFrobeniusEquivPowers`: the intermediate field `F^{p^n}`
  over perfect constants and the field isomorphism `F ≃+* F^{p^n}`.
* `TauCeti.algebraMap_mem_fieldRange_frobenius_of_perfectRing`: the image of a perfect ring in a
  field of exponential characteristic `p` lies in `k ^ p`.
* `TauCeti.algebraMap_mem_fieldRange_frobenius_of_algebraMap_mem`: an element of `R` whose image in
  `k` lies in `k ^ p` has image in `L ^ p` for every extension field `L` of `k`.
* `TauCeti.isAlgebraic_fieldRange_frobenius`: any field `k` of exponential characteristic `p` is
  algebraic over `k ^ p`.
* `TauCeti.finrank_fieldRange_frobenius_of_perfectRing`: `[k : k ^ p] = 1` for a perfect field `k`.
* `TauCeti.lift_rank_fieldRange_frobenius_of_finiteDimensional`: `[L : L ^ p] = [k : k ^ p]` for a
  finite extension `L / k`.
* `TauCeti.prime_of_notMem_fieldRange_frobenius`: if some element of `k` is not a `p`-th power,
  then `p` is prime.
* `TauCeti.exists_pow_eq_algebraMap_of_mem_adjoin_fieldRange_frobenius`: if `α ^ p = a` in an
  extension of `k`, then every element of `k ^ p(a)` has a `p`-th root in `k⟮α⟯`.
* `TauCeti.exists_pow_eq_of_isAlgebraic`: over a perfect field, an algebraic element has a
  `p ^ n`-th root in `F` for every `n`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.10.
-/

public section

universe u v

namespace TauCeti

variable (k F : Type*) [Field k] [Field F] [Algebra k F]
variable (p : ℕ) [ExpChar k p] [PerfectRing k p] (n : ℕ)

/-- The intermediate field `F^{p^n}` of iterated Frobenius powers. Perfectness ensures that
it contains every constant from `k`. -/
noncomputable def frobeniusPowers : IntermediateField k F := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
  exact (iterateFrobenius F p n).fieldRange.toIntermediateField fun c ↦ by
    refine ⟨algebraMap k F ((iterateFrobeniusEquiv k p n).symm c), ?_⟩
    rw [← RingHom.map_iterateFrobenius, ← coe_iterateFrobeniusEquiv,
      RingEquiv.apply_symm_apply]

/-- The underlying subfield is Mathlib's field range of iterated Frobenius. -/
theorem frobeniusPowers_toSubfield :
    letI : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
    (frobeniusPowers k F p n).toSubfield = (iterateFrobenius F p n).fieldRange := by
  unfold frobeniusPowers
  exact Subfield.toIntermediateField_toSubfield _ _

/-- Membership in the Frobenius power subfield means being a `p^n`-th power in `F`. -/
@[simp]
theorem mem_frobeniusPowers (z : F) :
    z ∈ frobeniusPowers k F p n ↔ ∃ x : F, x ^ p ^ n = z := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
  rw [← IntermediateField.mem_toSubfield, frobeniusPowers_toSubfield, RingHom.mem_fieldRange]
  simp only [iterateFrobenius_def]

/-- Iterated Frobenius as an isomorphism from `F` onto its power subfield. It is semilinear,
not generally linear, over `k`. -/
noncomputable def iterateFrobeniusEquivPowers : F ≃+* frobeniusPowers k F p n := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
  -- Adding the proof that the range contains `k` does not change its underlying field.
  unfold frobeniusPowers
  exact (iterateFrobenius F p n).rangeRestrictFieldEquiv

/-- The field isomorphism onto the power subfield sends `x` to `x^{p^n}`. -/
@[simp]
theorem coe_iterateFrobeniusEquivPowers (x : F) :
    (iterateFrobeniusEquivPowers k F p n x : F) = x ^ p ^ n := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
  exact (RingHom.rangeRestrictFieldEquiv_apply_coe (iterateFrobenius F p n) x).trans
    (iterateFrobenius_def p n x)

/-- On constants, the power-subfield isomorphism acts by the Frobenius automorphism of `k`. -/
@[simp]
theorem iterateFrobeniusEquivPowers_algebraMap (c : k) :
    iterateFrobeniusEquivPowers k F p n (algebraMap k F c) =
      algebraMap k (frobeniusPowers k F p n) (iterateFrobeniusEquiv k p n c) := by
  apply Subtype.ext
  simp [iterateFrobenius_def]

/-- The inverse of the power-subfield isomorphism acts on constants by the inverse Frobenius
automorphism of `k`. -/
@[simp]
theorem iterateFrobeniusEquivPowers_symm_algebraMap (c : k) :
    (iterateFrobeniusEquivPowers k F p n).symm (algebraMap k (frobeniusPowers k F p n) c) =
      algebraMap k F ((iterateFrobeniusEquiv k p n).symm c) :=
  (iterateFrobeniusEquivPowers k F p n).symm_apply_eq.mpr (by simp)

/-- The ambient field is purely inseparable over its iterated Frobenius power subfield. -/
instance isPurelyInseparable_frobeniusPowers :
    IsPurelyInseparable (frobeniusPowers k F p n) F := by
  have : ExpChar (frobeniusPowers k F p n) p :=
    expChar_of_injective_algebraMap (algebraMap k _).injective p
  rw [isPurelyInseparable_iff_pow_mem _ p]
  intro x
  exact ⟨n, ⟨x ^ p ^ n, (mem_frobeniusPowers k F p n _).mpr ⟨x, rfl⟩⟩, rfl⟩

/-- If `R` is a perfect ring of characteristic `p`, its image in any field `k` of exponential
characteristic `p` lies in the Frobenius subfield `k ^ p`. -/
theorem algebraMap_mem_fieldRange_frobenius_of_perfectRing (p : ℕ) {R k : Type*}
    [CommSemiring R] [Field k] [ExpChar k p] [Algebra R k] [PerfectRing R p] (r : R) :
    algebraMap R k r ∈ (frobenius k p).fieldRange := by
  obtain ⟨s, rfl⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).2 r
  exact ⟨algebraMap R k s, by rw [frobenius_def, map_pow]⟩

/-- If the image of `r : R` in a field `k` of exponential characteristic `p` lies in `k ^ p`, then
its image in every extension field `L` of `k` lies in `L ^ p`. -/
theorem algebraMap_mem_fieldRange_frobenius_of_algebraMap_mem (p : ℕ) {R k : Type*} (L : Type*)
    [CommSemiring R] [Field k] [Field L] [ExpChar k p] [ExpChar L p] [Algebra R k] [Algebra R L]
    [Algebra k L] [IsScalarTower R k L] {r : R}
    (hr : algebraMap R k r ∈ (frobenius k p).fieldRange) :
    algebraMap R L r ∈ (frobenius L p).fieldRange := by
  obtain ⟨y, hy⟩ := hr
  exact ⟨algebraMap k L y, by
    rw [IsScalarTower.algebraMap_apply R k L, ← hy, RingHom.map_frobenius]⟩

/-- Every field of exponential characteristic `p` is algebraic over its Frobenius subfield
`k ^ p`. -/
theorem isAlgebraic_fieldRange_frobenius (p : ℕ) (k : Type*) [Field k] [ExpChar k p] :
    Algebra.IsAlgebraic (frobenius k p).fieldRange k :=
  ⟨fun x ↦ (IsIntegral.of_pow (expChar_pos k p)
    (isIntegral_algebraMap
      (x := (⟨x ^ p, x, frobenius_def ..⟩ : (frobenius k p).fieldRange)))).isAlgebraic⟩

/-- A perfect field `k` satisfies `[k : k ^ p] = 1`. -/
theorem finrank_fieldRange_frobenius_of_perfectRing (p : ℕ) (k : Type*) [Field k] [ExpChar k p]
    [PerfectRing k p] : Module.finrank (frobenius k p).fieldRange k = 1 :=
  finrank_eq_one 1 one_ne_zero fun x ↦
    ⟨⟨x, surjective_frobenius k p x⟩, by rw [Subfield.smul_def, smul_eq_mul, mul_one]⟩

/-- **The degree of a field over its `p`-th powers is invariant under finite extensions**: if `L` is
a finite extension of a field `k` of exponential characteristic `p`, then
`[L : L ^ p] = [k : k ^ p]` as cardinals. -/
theorem lift_rank_fieldRange_frobenius_of_finiteDimensional (p : ℕ) (k : Type u) (L : Type v)
    [Field k] [Field L] [ExpChar k p] [ExpChar L p] [Algebra k L] [FiniteDimensional k L] :
    Cardinal.lift.{u} (Module.rank (frobenius L p).fieldRange L) =
      Cardinal.lift.{v} (Module.rank (frobenius k p).fieldRange k) := by
  -- Compute `[L : k ^ p]` through `k` and through `L ^ p`, where `[L ^ p : k ^ p] = [L : k]`.
  let f : (frobenius k p).fieldRange →+* (frobenius L p).fieldRange :=
    (algebraMap (frobenius k p).fieldRange L).codRestrict _ fun x ↦
      algebraMap_mem_fieldRange_frobenius_of_algebraMap_mem p L x.property
  let _ : Algebra (frobenius k p).fieldRange (frobenius L p).fieldRange := f.toAlgebra
  have : IsScalarTower (frobenius k p).fieldRange (frobenius L p).fieldRange L :=
    .of_algebraMap_eq fun _ ↦ rfl
  have h : Module.rank (frobenius k p).fieldRange (frobenius L p).fieldRange =
      Module.finrank k L := by
    rw [Module.finrank_eq_rank]
    refine (Algebra.rank_eq_of_equiv_equiv (frobenius k p).rangeRestrictFieldEquiv
      (frobenius L p).rangeRestrictFieldEquiv <| RingHom.ext fun x ↦ Subtype.ext ?_).symm
    -- Both sides are the image of `x ^ p` in `L`.
    simp [RingHom.algebraMap_toAlgebra, f, Algebra.algebraMap_ofSubsemiring_apply,
      IsScalarTower.algebraMap_apply (frobenius k p).fieldRange k L, RingHom.map_frobenius]
  have h1 := lift_rank_mul_lift_rank (frobenius k p).fieldRange k L
  rw [← rank_mul_rank (frobenius k p).fieldRange (frobenius L p).fieldRange L, h,
    ← Module.finrank_eq_rank k L, Cardinal.lift_mul, Cardinal.lift_natCast, mul_comm] at h1
  exact ((Cardinal.natCast_mul_inj Module.finrank_pos.ne').1 h1).symm

/-- If some `a ∈ k` is not a `p`-th power, then the exponential characteristic `p` of `k` is
prime. -/
theorem prime_of_notMem_fieldRange_frobenius (p : ℕ) {k : Type*} [Field k] [ExpChar k p] {a : k}
    (ha : a ∉ (frobenius k p).fieldRange) : p.Prime :=
  (expChar_is_prime_or_one k p).resolve_right (by
    rintro rfl
    exact ha ⟨a, by rw [frobenius_def, pow_one]⟩)

open scoped IntermediateField in
/-- **`p`-th roots of `k ^ p(a)` in `k(a ^ (1 / p))`.** Let `k` have exponential characteristic `p`
and let `α` be a `p`-th root of `a ∈ k` in an extension `K` of `k`. Every element `b` of the
subfield `k ^ p(a)` generated by `a` over the `p`-th powers has a `p`-th root `β ∈ k⟮α⟯`. -/
theorem exists_pow_eq_algebraMap_of_mem_adjoin_fieldRange_frobenius (p : ℕ) {k K : Type*}
    [Field k] [ExpChar k p] [Field K] [Algebra k K] {α : K} {a : k}
    (hα : α ^ p = algebraMap k K a) {b : k}
    (hb : b ∈ IntermediateField.adjoin (frobenius k p).fieldRange {a}) :
    ∃ β ∈ k⟮α⟯, β ^ p = algebraMap k K b := by
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  -- The elements of `k` with a `p`-th root in `k⟮α⟯` form a subfield containing `k ^ p` and `a`.
  let S : Subfield k := (k⟮α⟯.toSubfield.map (frobenius K p)).comap (algebraMap k K)
  have hS : (IntermediateField.adjoin (frobenius k p).fieldRange {a}).toSubfield ≤ S := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨⟨_, c, rfl⟩, rfl⟩ | rfl)
    · exact ⟨algebraMap k K c, IntermediateField.algebraMap_mem _ c, by
        simp [frobenius_def, Algebra.algebraMap_ofSubsemiring_apply]⟩
    · exact ⟨α, IntermediateField.mem_adjoin_simple_self k α, by rw [frobenius_def, hα]⟩
  obtain ⟨β, hβ, hβb⟩ := hS hb
  exact ⟨β, hβ, by rwa [← frobenius_def]⟩

open IntermediateField in
/-- Over a perfect field `k` of exponential characteristic `p`, an algebraic element `x` of any
extension `F` has a `p ^ n`-th root in `F` for every `n`. -/
theorem exists_pow_eq_of_isAlgebraic (p : ℕ) {k F : Type*} [Field k] [Field F] [Algebra k F]
    [ExpChar k p] [PerfectRing k p] {x : F} (hx : IsAlgebraic k x) (n : ℕ) :
    ∃ y : F, y ^ p ^ n = x := by
  have : Algebra.IsAlgebraic k k⟮x⟯ := isAlgebraic_adjoin_simple hx.isIntegral
  have := PerfectRing.toPerfectField k p
  have : PerfectField k⟮x⟯ := Algebra.IsAlgebraic.perfectField k
  rw [← AdjoinSimple.algebraMap_gen k x]
  exact (mem_frobeniusPowers k⟮x⟯ F p n _).mp ((frobeniusPowers k⟮x⟯ F p n).algebraMap_mem _)

end TauCeti
