/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.NumberTheory.Quaternion.Ramification.Examples
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Subfields of a quaternion algebra do not split at the ramified places

Let `F` be a field, `B = ℍ[F,a,b]` and `f : K →ₐ[F] B` an embedding of a field `K`. At a ramified
place `v` of `F` the completion `B_v` is a division algebra, so `K_v = F_v ⊗[F] K` has no zero
divisors. Hence, for `K` algebraic over `F`, it is a field: a ramified place of `B` does not split
in `K`. This is the local necessary condition for a quadratic field to embed in `B`.

In the form used for calculations: if `K` contains `x ∉ F` with `x * x = d ∈ F`, so that `F(√d)`
embeds in `B`, then `d` is not a square in the completion at any ramified place. At a real place
this says that `d` is negative.

## Main results

* `TauCeti.QuaternionAlgebra.isField_tensorProduct_of_isRamifiedAt`,
  `TauCeti.QuaternionAlgebra.isField_tensorProduct_of_isRamifiedAtReal`: `F_v ⊗[F] K` is a field
  at a ramified finite or real place.
* `TauCeti.QuaternionAlgebra.not_isSquare_of_isRamifiedAt`,
  `TauCeti.QuaternionAlgebra.not_isSquare_of_isRamifiedAtPrime`: `d` is not a square in `F_v`,
  respectively in `ℚ_p`.
* `TauCeti.QuaternionAlgebra.neg_of_isRamifiedAtReal`: `d` is negative at a ramified real place.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Proposition 14.6.7.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {a b : Fˣ}

/-- If `K` embeds in `ℍ[F,a,b]` and `ℍ[E,a,b]` is a division algebra for a field `E` over `F`,
then `E ⊗[F] K` is a domain. -/
private theorem isDomain_tensorProduct_of_forall_isUnit (f : K →ₐ[F] ℍ[F,(a : F),(b : F)])
    (E : Type*) [Field E] [Algebra F E]
    (h : ∀ x : ℍ[E,algebraMap F E a,algebraMap F E b], x ≠ 0 → IsUnit x) :
    IsDomain (E ⊗[F] K) := by
  have : NoZeroDivisors ℍ[E,algebraMap F E a,algebraMap F E b] :=
    ⟨fun {x y} hxy ↦ (eq_or_ne x 0).imp_right fun hx ↦ (h x hx).mul_right_eq_zero.1 hxy⟩
  let e := baseChangeTwoParams F E (a : F) (b : F)
  have : NoZeroDivisors (E ⊗[F] ℍ[F,(a : F),(b : F)]) :=
    e.injective.noZeroDivisors e (map_zero e) (map_mul e)
  exact isDomain_tensorProduct_of_injective_algHom f f.toRingHom.injective E

/-! ### Real places -/

section Real

variable {w : {w : InfinitePlace F // w.IsReal}}

/-- At a ramified real place `w`, the completion `ℝ ⊗[F] K` of a subfield `K` is a domain. -/
private theorem isDomain_tensorProduct_of_isRamifiedAtReal
    (f : K →ₐ[F] ℍ[F,(a : F),(b : F)]) (hw : IsRamifiedAtReal a b w) :
    letI := (embedding_of_isReal w.property).toAlgebra
    IsDomain (ℝ ⊗[F] K) := by
  let := (embedding_of_isReal w.property).toAlgebra
  exact isDomain_tensorProduct_of_forall_isUnit f ℝ (isRamifiedAtReal_iff_forall_isUnit.1 hw)

/-- **A ramified real place does not split in a subfield.** If a field `K`, algebraic over `F`,
embeds in `ℍ[F,a,b]` and `ℍ[F,a,b]` is ramified at the real place `w`, then the completion
`ℝ ⊗[F] K` of `K` at `w` is a field. -/
theorem isField_tensorProduct_of_isRamifiedAtReal [Algebra.IsIntegral F K]
    (f : K →ₐ[F] ℍ[F,(a : F),(b : F)]) (hw : IsRamifiedAtReal a b w) :
    letI := (embedding_of_isReal w.property).toAlgebra
    IsField (ℝ ⊗[F] K) := by
  let := (embedding_of_isReal w.property).toAlgebra
  have := isDomain_tensorProduct_of_isRamifiedAtReal f hw
  exact isField_of_isIntegral_of_isField' (Field.toIsField ℝ)

/-- If `F(√d)` embeds in `ℍ[F,a,b]`, then `d` is negative at every ramified real place: if
`x ∈ K` is not in `F` and `x * x = d`, then `d` is negative at `w`. -/
theorem neg_of_isRamifiedAtReal (f : K →ₐ[F] ℍ[F,(a : F),(b : F)])
    (hw : IsRamifiedAtReal a b w) {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d : F}
    (hxd : x * x = algebraMap F K d) : embedding_of_isReal w.property d < 0 := by
  let := (embedding_of_isReal w.property).toAlgebra
  have := isDomain_tensorProduct_of_isRamifiedAtReal f hw
  by_contra! h
  exact not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd ℝ
    ⟨_, (Real.mul_self_sqrt h).symm⟩

end Real

/-! ### Finite places -/

section Finite

variable [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

/-- **A ramified finite place does not split in a subfield.** If a field `K`, algebraic over `F`,
embeds in `ℍ[F,a,b]` and `ℍ[F,a,b]` is ramified at the finite place `v`, then `F_v ⊗[F] K` is a
field. -/
theorem isField_tensorProduct_of_isRamifiedAt [Algebra.IsIntegral F K]
    (f : K →ₐ[F] ℍ[F,(a : F),(b : F)]) (hv : IsRamifiedAt a b v) :
    IsField (v.adicCompletion F ⊗[F] K) := by
  have := isDomain_tensorProduct_of_forall_isUnit f (v.adicCompletion F)
    (isRamifiedAt_iff_forall_isUnit.1 hv)
  exact isField_of_isIntegral_of_isField' (Field.toIsField (v.adicCompletion F))

/-- If `F(√d)` embeds in `ℍ[F,a,b]`, then `d` is not a square in the completion at any ramified
finite place `v`: here `x ∈ K` is not in `F` and `x * x = d`. -/
theorem not_isSquare_of_isRamifiedAt (f : K →ₐ[F] ℍ[F,(a : F),(b : F)])
    (hv : IsRamifiedAt a b v) {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d : F}
    (hxd : x * x = algebraMap F K d) : ¬IsSquare (algebraMap F (v.adicCompletion F) d) := by
  have := isDomain_tensorProduct_of_forall_isUnit f (v.adicCompletion F)
    (isRamifiedAt_iff_forall_isUnit.1 hv)
  exact not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd _

end Finite

/-! ### Rational primes -/

section Rat

/-- If `ℚ(√d)` embeds in `ℍ[ℚ,a,b]`, then `d` is not a square in `ℚ_p` for any prime `p` at which
`ℍ[ℚ,a,b]` is ramified: here `x ∈ K` is not in `ℚ` and `x * x = d`. -/
theorem not_isSquare_of_isRamifiedAtPrime {K : Type*} [Field K] [Algebra ℚ K] {a b : ℚˣ}
    (f : K →ₐ[ℚ] ℍ[ℚ,(a : ℚ),(b : ℚ)]) {p : ℕ} [Fact p.Prime] (hp : IsRamifiedAtPrime a b p)
    {x : K} (hx : x ∉ Set.range (algebraMap ℚ K)) {d : ℚ} (hxd : x * x = algebraMap ℚ K d) :
    ¬IsSquare (algebraMap ℚ ℚ_[p] d) := by
  have : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
  have := isDomain_tensorProduct_of_forall_isUnit f ℚ_[p]
    ((hilbertSymbol_eq_neg_one_iff_forall_isUnit _ _).1 (isRamifiedAtPrime_def.1 hp))
  exact not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd _

/-! ### Examples -/

/-- `ℚ(√2)` does not embed in Hamilton's quaternions over `ℚ`: they are ramified at the real
place, and `2` is positive. -/
example {K : Type*} [Field K] [Algebra ℚ K] (x : K) (hx : x * x = 2) :
    IsEmpty (K →ₐ[ℚ] ℍ[ℚ,((-1 : ℚˣ) : ℚ),((-1 : ℚˣ) : ℚ)]) := by
  refine ⟨fun f ↦ ?_⟩
  have hx2 : x ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, rfl⟩
    refine Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.1 ⟨q, ?_⟩)
    exact (algebraMap ℚ K).injective (by rw [map_mul, hx, map_natCast, Nat.cast_ofNat])
  have hw : IsRamifiedAtReal (-1 : ℚˣ) (-1) ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ := by
    simp [isRamifiedAtReal_iff]
  have h := neg_of_isRamifiedAtReal f hw hx2 (d := 2) (by rw [hx, map_ofNat])
  rw [map_ofNat] at h
  exact absurd h (by norm_num)

/-- `ℚ(√-7)` does not embed in Hamilton's quaternions over `ℚ`: they are ramified at `2`, and
`-7` is a square in `ℚ_2`. -/
example {K : Type*} [Field K] [Algebra ℚ K] (x : K) (hx : x * x = -7) :
    IsEmpty (K →ₐ[ℚ] ℍ[ℚ,((-1 : ℚˣ) : ℚ),((-1 : ℚˣ) : ℚ)]) := by
  refine ⟨fun f ↦ ?_⟩
  have hx7 : x ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, rfl⟩
    have hq : q * q = -7 :=
      (algebraMap ℚ K).injective (by rw [map_mul, hx, map_neg, map_ofNat])
    linarith [mul_self_nonneg q]
  refine not_isSquare_of_isRamifiedAtPrime f
    ((isRamifiedAtPrime_neg_one_neg_one_iff 2).2 rfl) hx7 (d := -7)
    (by rw [hx, map_neg, map_ofNat]) ?_
  -- `-7 = 1 + 4 * (-2)` is a square in `ℤ_2` by Hensel's lemma.
  have h2 : (-2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, Nat.cast_ofNat]
    exact dvd_neg.2 dvd_rfl
  have h7 := (HenselianRing.isSquare_one_add_four_mul_of_mem h2).map
    (PadicInt.Coe.ringHom (p := 2))
  have e : PadicInt.Coe.ringHom (1 + 4 * (-2 : ℤ_[2])) = algebraMap ℚ ℚ_[2] (-7) := by
    rw [map_add, map_mul, map_neg, map_neg, map_one, map_ofNat, map_ofNat, map_ofNat]
    norm_num
  rwa [e] at h7

end Rat

end TauCeti.QuaternionAlgebra
