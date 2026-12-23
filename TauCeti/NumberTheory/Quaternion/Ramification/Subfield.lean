/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Subfields of a quaternion algebra do not split at the ramified places

Let `F` be a field, `B = ℍ[F,a,b]` and `f : K →ₐ[F] B` an embedding of a field `K`. If `E` is a
field over `F` such that `ℍ[E,a,b]` is a division algebra, then `E ⊗[F] K` has no zero divisors. It
is a field, because `K` is finite over `F`. At a ramified place `v` of `F` the completion `B_v` is a
division algebra, so `K_v = F_v ⊗[F] K` is a field: a ramified place of `B` does not split in `K`.
This is the local necessary condition for a quadratic field to embed in `B`.

In the form used for calculations: if `K` contains `x ∉ F` with `x * x = d ∈ F`, so that `F(√d)`
embeds in `B`, then `d` is not a square in the completion at any ramified place. At a real place
this says that `d` is negative.

## Main results

* `TauCeti.QuaternionAlgebra.isField_tensorProduct_of_forall_isUnit`: `E ⊗[F] K` is a field if
  `ℍ[E,a,b]` is a division algebra.
* `TauCeti.QuaternionAlgebra.not_isSquare_of_forall_isUnit`: in that case `d` is not a square
  in `E`.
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

/-- **Subfields stay fields where the quaternion algebra stays a division algebra.** If a field `K`
embeds in `ℍ[F,a,b]` and `ℍ[E,a,b]` is a division algebra for a field `E` over `F`, then `E ⊗[F] K`
is a field. -/
theorem isField_tensorProduct_of_forall_isUnit (f : K →ₐ[F] ℍ[F,(a : F),(b : F)])
    (E : Type*) [Field E] [Algebra F E]
    (h : ∀ x : ℍ[E,algebraMap F E a,algebraMap F E b], x ≠ 0 → IsUnit x) :
    IsField (E ⊗[F] K) := by
  have : NoZeroDivisors ℍ[E,algebraMap F E a,algebraMap F E b] :=
    ⟨fun {x y} hxy ↦ (eq_or_ne x 0).imp_right fun hx ↦ (h x hx).mul_right_eq_zero.1 hxy⟩
  let e := baseChangeTwoParams F E (a : F) (b : F)
  have : NoZeroDivisors (E ⊗[F] ℍ[F,(a : F),(b : F)]) :=
    e.injective.noZeroDivisors e (map_zero e) (map_mul e)
  have := isDomain_tensorProduct_of_injective_algHom f f.toRingHom.injective E
  -- `K` is finite over `F`, because it embeds in a finite-dimensional algebra
  have : Module.Finite F K := Module.Finite.of_injective f.toLinearMap f.toRingHom.injective
  exact isField_of_isIntegral_of_isField' (Field.toIsField E)

/-- If `F(√d)` embeds in `ℍ[F,a,b]` and `ℍ[E,a,b]` is a division algebra for a field `E` over `F`,
then `d` is not a square in `E`: here `x ∈ K` is not in `F` and `x * x = d`. -/
theorem not_isSquare_of_forall_isUnit (f : K →ₐ[F] ℍ[F,(a : F),(b : F)])
    (E : Type*) [Field E] [Algebra F E]
    (h : ∀ x : ℍ[E,algebraMap F E a,algebraMap F E b], x ≠ 0 → IsUnit x)
    {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d : F} (hxd : x * x = algebraMap F K d) :
    ¬IsSquare (algebraMap F E d) := by
  have := (isField_tensorProduct_of_forall_isUnit f E h).isDomain
  exact not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd E

/-! ### Real places -/

section Real

variable {w : {w : InfinitePlace F // w.IsReal}}

/-- **A ramified real place does not split in a subfield.** If a field `K` embeds in
`ℍ[F,a,b]` and `ℍ[F,a,b]` is ramified at the real place `w`, then the completion `ℝ ⊗[F] K` of `K`
at `w` is a field. -/
theorem isField_tensorProduct_of_isRamifiedAtReal
    (f : K →ₐ[F] ℍ[F,(a : F),(b : F)]) (hw : IsRamifiedAtReal a b w) :
    letI := (embedding_of_isReal w.property).toAlgebra
    IsField (ℝ ⊗[F] K) := by
  let := (embedding_of_isReal w.property).toAlgebra
  exact isField_tensorProduct_of_forall_isUnit f ℝ (isRamifiedAtReal_iff_forall_isUnit.1 hw)

/-- If `F(√d)` embeds in `ℍ[F,a,b]`, then `d` is negative at every ramified real place: if
`x ∈ K` is not in `F` and `x * x = d`, then `d` is negative at `w`. -/
theorem neg_of_isRamifiedAtReal (f : K →ₐ[F] ℍ[F,(a : F),(b : F)])
    (hw : IsRamifiedAtReal a b w) {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d : F}
    (hxd : x * x = algebraMap F K d) : embedding_of_isReal w.property d < 0 := by
  let := (embedding_of_isReal w.property).toAlgebra
  by_contra! h
  exact not_isSquare_of_forall_isUnit f ℝ (isRamifiedAtReal_iff_forall_isUnit.1 hw) hx hxd
    ⟨_, (Real.mul_self_sqrt h).symm⟩

end Real

/-! ### Finite places -/

section Finite

variable [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

/-- **A ramified finite place does not split in a subfield.** If a field `K` embeds in
`ℍ[F,a,b]` and `ℍ[F,a,b]` is ramified at the finite place `v`, then `F_v ⊗[F] K` is a field. -/
theorem isField_tensorProduct_of_isRamifiedAt
    (f : K →ₐ[F] ℍ[F,(a : F),(b : F)]) (hv : IsRamifiedAt a b v) :
    IsField (v.adicCompletion F ⊗[F] K) :=
  isField_tensorProduct_of_forall_isUnit f _ (isRamifiedAt_iff_forall_isUnit.1 hv)

/-- If `F(√d)` embeds in `ℍ[F,a,b]`, then `d` is not a square in the completion at any ramified
finite place `v`: here `x ∈ K` is not in `F` and `x * x = d`. -/
theorem not_isSquare_of_isRamifiedAt (f : K →ₐ[F] ℍ[F,(a : F),(b : F)])
    (hv : IsRamifiedAt a b v) {x : K} (hx : x ∉ Set.range (algebraMap F K)) {d : F}
    (hxd : x * x = algebraMap F K d) : ¬IsSquare (algebraMap F (v.adicCompletion F) d) :=
  not_isSquare_of_forall_isUnit f _ (isRamifiedAt_iff_forall_isUnit.1 hv) hx hxd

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
  exact not_isSquare_of_forall_isUnit f ℚ_[p]
    ((hilbertSymbol_eq_neg_one_iff_forall_isUnit _ _).1 (isRamifiedAtPrime_def.1 hp)) hx hxd

end Rat

end TauCeti.QuaternionAlgebra
