/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.Data.Finset.Sum

/-!
# Coordinate inclusions of a product over a disjoint union

A product `Πₖ A k` over a disjoint union `S ⊕ T` is the product `(Πₛ A (inl s)) × (Πₜ A (inr t))`
(`LinearEquiv.sumPiEquivProdPi`). Under this identification the inclusion of the coordinate
`A (inl s)` of `Πₖ A k` is the inclusion of the coordinate `s` of the first factor, followed by the
inclusion of the first factor of the product, and similarly for `inr`. In the non-dependent case,
the identification `LinearEquiv.sumArrowLequivProdArrow` of `S ⊕ T → M` with
`(S → M) × (T → M)` sends `Sum.elim f g` to `(f, g)`.

The finite-set analogue is `LinearEquiv.piFinsetSum`: a product over a finite set `s` of indices in
`S ⊕ T` is the product of the products over its sets of left and right indices.

## Main definitions

* `LinearEquiv.piFinsetSum`: the splitting `Πₖ∈s A k ≃ (Πₛ∈l A (inl s)) × (Πₜ∈r A (inr t))` for a
  finite `s ⊆ S ⊕ T` with left indices `l` and right indices `r`.
* `LinearEquiv.sumUnitArrowEquivProd`: the splitting `(S ⊕ Unit → M) ≃ (S → M) × M` of a function
  into its restriction to `S` and its value at the extra index.

## Main results

* `LinearEquiv.sumPiEquivProdPi_symm_comp_inl_comp_single`,
  `LinearEquiv.sumPiEquivProdPi_symm_comp_inr_comp_single`: the coordinate inclusions of
  `Πₖ A k` through the two factors of the product.
* `LinearEquiv.sumArrowLequivProdArrow_apply_sumElim`,
  `LinearEquiv.sumArrowLequivProdArrow_symm_apply`: `LinearEquiv.sumArrowLequivProdArrow` and its
  inverse in terms of `Sum.elim`; `LinearEquiv.sumArrowLequivProdArrow_apply`: it restricts a
  function to `S` and to `T`.
-/

public section

namespace LinearEquiv

variable (R : Type*) [Semiring R] {S T : Type*} [DecidableEq S] [DecidableEq T]
  (A : S ⊕ T → Type*) [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]

/-- The inclusion of the coordinate `s` of `Πₛ A (inl s)`, followed by the inclusion of the first
factor of `(Πₛ A (inl s)) × (Πₜ A (inr t)) ≃ Πₖ A k`, is the inclusion of the coordinate `inl s`
of `Πₖ A k`. -/
@[simp]
theorem sumPiEquivProdPi_symm_comp_inl_comp_single (s : S) :
    (sumPiEquivProdPi R S T A).symm.toLinearMap ∘ₗ
        LinearMap.inl R _ _ ∘ₗ LinearMap.single R (fun s ↦ A (.inl s)) s =
      LinearMap.single R A (.inl s) := by
  ext x (s' | t)
  · obtain rfl | h := eq_or_ne s' s
    · simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inl_injective.ne h)]
  · simp

/-- The inclusion of the coordinate `t` of `Πₜ A (inr t)`, followed by the inclusion of the second
factor of `(Πₛ A (inl s)) × (Πₜ A (inr t)) ≃ Πₖ A k`, is the inclusion of the coordinate `inr t`
of `Πₖ A k`. -/
@[simp]
theorem sumPiEquivProdPi_symm_comp_inr_comp_single (t : T) :
    (sumPiEquivProdPi R S T A).symm.toLinearMap ∘ₗ
        LinearMap.inr R _ _ ∘ₗ LinearMap.single R (fun t ↦ A (.inr t)) t =
      LinearMap.single R A (.inr t) := by
  ext x (s | t')
  · simp
  · obtain rfl | h := eq_or_ne t' t
    · simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inr_injective.ne h)]

end LinearEquiv

namespace LinearEquiv

variable {R : Type*} [Semiring R] {S T M : Type*} [AddCommMonoid M] [Module R M]

/-- The identification of `S ⊕ T → M` with `(S → M) × (T → M)` sends `Sum.elim f g` to `(f, g)`. -/
@[simp]
theorem sumArrowLequivProdArrow_apply_sumElim (f : S → M) (g : T → M) :
    sumArrowLequivProdArrow S T R M (Sum.elim f g) = (f, g) := by
  ext <;> simp

/-- The inverse of the identification of `S ⊕ T → M` with `(S → M) × (T → M)` sends `(f, g)` to
`Sum.elim f g`. -/
@[simp]
theorem sumArrowLequivProdArrow_symm_apply (f : S → M) (g : T → M) :
    (sumArrowLequivProdArrow S T R M).symm (f, g) = Sum.elim f g := by
  ext (s | t) <;> simp

/-- The identification of `S ⊕ T → M` with `(S → M) × (T → M)` restricts a function to `S` and
to `T`. -/
theorem sumArrowLequivProdArrow_apply (f : S ⊕ T → M) :
    sumArrowLequivProdArrow S T R M f = (f ∘ Sum.inl, f ∘ Sum.inr) :=
  Prod.ext (funext (sumArrowLequivProdArrow_apply_fst f))
    (funext (sumArrowLequivProdArrow_apply_snd f))

/-- The coordinate equivalence sends a singleton on the left to a singleton in the first factor. -/
@[simp]
theorem sumArrowLequivProdArrow_apply_single_inl [DecidableEq S] [DecidableEq T]
    (s : S) (m : M) :
    sumArrowLequivProdArrow S T R M (Pi.single (Sum.inl s) m) = (Pi.single s m, 0) := by
  ext j <;> simp [sumArrowLequivProdArrow_apply, Pi.single_apply]

/-- The coordinate equivalence sends a right singleton to a singleton in the second factor. -/
@[simp]
theorem sumArrowLequivProdArrow_apply_single_inr [DecidableEq S] [DecidableEq T]
    (t : T) (m : M) :
    sumArrowLequivProdArrow S T R M (Pi.single (Sum.inr t) m) = (0, Pi.single t m) := by
  ext j <;> simp [sumArrowLequivProdArrow_apply, Pi.single_apply]

variable (R S M) in
/-- The splitting of a function on `S ⊕ Unit` into its restriction to `S` and its value at the
extra index. -/
def sumUnitArrowEquivProd : (S ⊕ Unit → M) ≃ₗ[R] (S → M) × M :=
  (sumArrowLequivProdArrow S Unit R M).trans ((refl R _).prodCongr (funUnique Unit R M))

/-- `LinearEquiv.sumUnitArrowEquivProd` sends `f` to its restriction to `S` and its value at the
extra index. -/
@[simp]
theorem sumUnitArrowEquivProd_apply (f : S ⊕ Unit → M) :
    sumUnitArrowEquivProd R S M f = (fun s ↦ f (.inl s), f (.inr ())) :=
  (rfl)

/-- The inverse of `LinearEquiv.sumUnitArrowEquivProd` extends a function on `S` by the given
value at the extra index. -/
@[simp]
theorem sumUnitArrowEquivProd_symm_apply (p : (S → M) × M) :
    (sumUnitArrowEquivProd R S M).symm p = Sum.elim p.1 fun _ ↦ p.2 :=
  (rfl)

end LinearEquiv

namespace LinearEquiv

variable (R : Type*) [Semiring R] {S T : Type*} (A : S ⊕ T → Type*) [∀ k, AddCommMonoid (A k)]
  [∀ k, Module R (A k)] (s : Finset (S ⊕ T)) (l : Finset S) (r : Finset T)

/-- A product of modules over a finite set `s` of indices in `S ⊕ T` is the product of the
products over its sets `l` and `r` of left and right indices, such as `s.toLeft` and `s.toRight`.
This is `Equiv.piFinsetSum` as a linear equivalence, the finite-set analogue of
`LinearEquiv.sumPiEquivProdPi`. The membership conditions are discharged by `simp` when omitted. -/
def piFinsetSum (hl : ∀ a, .inl a ∈ s ↔ a ∈ l := by simp)
    (hr : ∀ b, .inr b ∈ s ↔ b ∈ r := by simp) :
    (∀ k : s, A k) ≃ₗ[R] (∀ a : l, A (.inl a)) × ∀ b : r, A (.inr b) where
  __ := Equiv.piFinsetSum A s l r hl hr
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

variable (hl : ∀ a, .inl a ∈ s ↔ a ∈ l) (hr : ∀ b, .inr b ∈ s ↔ b ∈ r)

/-- `LinearEquiv.piFinsetSum` acts as `Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum : ⇑(piFinsetSum R A s l r hl hr) = Equiv.piFinsetSum A s l r hl hr :=
  (rfl)

/-- The inverse of `LinearEquiv.piFinsetSum` acts as the inverse of `Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum_symm :
    ⇑(piFinsetSum R A s l r hl hr).symm = (Equiv.piFinsetSum A s l r hl hr).symm :=
  (rfl)

end LinearEquiv
