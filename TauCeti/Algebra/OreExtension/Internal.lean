/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.OreSet
public import TauCeti.GroupTheory.OreLocalization.OreSet

/-!
# Left twisted polynomial extensions inside a ring

Let `A` be a subring of a ring `R` and `x ∈ R`. Following Jategaonkar, the subring
`A ⊔ closure {x}` is a *left twisted polynomial extension* `A[x, ρ]` of `A` when the powers of `x`
are left linearly independent over `A` and `x * a ∈ A * x` for every `a ∈ A`
(`Subring.IsTwistedPolynomialExtension`). Then `x * a = ρ a * x` for a unique ring endomorphism
`ρ` of `A` (`Subring.IsTwistedPolynomialExtension.twist`), every element of `A ⊔ closure {x}` is
uniquely a sum `∑ aₙ xⁿ` (`Subring.IsTwistedPolynomialExtension.mem_sup_closure_singleton_iff`),
and `A ⊔ closure {x}` is isomorphic to the Ore extension `A[X; ρ]` with
zero skew derivation (`Subring.IsTwistedPolynomialExtension.oreExtensionEquiv`).

This internal description is how such extensions arise in Jategaonkar's construction, as chains of
subrings of a single ring; the isomorphism transfers results about `A[X; ρ]` to them. In particular
it transfers Jategaonkar's Propositions 2.3 and 2.4: a left Ore set `M ⊆ A` with `ρ M ⊆ M` stays
left Ore in `A[x, ρ]` (`Subring.IsTwistedPolynomialExtension.nonempty_oreSet_comap`), and
`A[x, ρ]` is a left Ore domain when `A` is and `ρ` is injective
(`Subring.IsTwistedPolynomialExtension.nonempty_oreSet_nonZeroDivisors`), as it is in a ring without
zero divisors (`Subring.IsTwistedPolynomialExtension.twist_injective`).

## Main definitions

* `Subring.IsTwistedPolynomialExtension A x`: `A ⊔ closure {x}` is the left twisted polynomial
  extension `A[x, ρ]`.
* `Subring.IsTwistedPolynomialExtension.twist`: its multiplication endomorphism `ρ`.
* `Subring.IsTwistedPolynomialExtension.oreExtensionEquiv`: the ring isomorphism
  `A[X; ρ] ≃+* A ⊔ closure {x}` sending `X` to `x`.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, §2, pp. 420–422: the definition of `D[x, ρ]` and Propositions 2.3 and 2.4.
-/

public section

noncomputable section

open OreLocalization TauCeti
open scoped nonZeroDivisors

namespace Subring

variable {R : Type*} [Ring R]

/-- The subring `A ⊔ closure {x}` is a **left twisted polynomial extension** `A[x, ρ]` of the
subring `A`: the powers of `x` are left linearly independent over `A`, and for every `a ∈ A` there
is `a' ∈ A` with `x * a = a' * x`. Equivalently, every element of `A ⊔ closure {x}` is uniquely a
sum `∑ aₙ xⁿ` with `aₙ ∈ A`, and `x * a = ρ a * x` for a ring endomorphism `ρ` of `A`
(`IsTwistedPolynomialExtension.twist`). This is Jategaonkar's `D[x, ρ]`. -/
structure IsTwistedPolynomialExtension (A : Subring R) (x : R) : Prop where
  /-- The powers of `x` are left linearly independent over `A`. -/
  linearIndependent : LinearIndependent A fun n : ℕ ↦ x ^ n
  /-- Left multiplication by `x` moves elements of `A` to the left of `x`. -/
  exists_mul_eq_mul : ∀ a ∈ A, ∃ a' ∈ A, x * a = a' * x

namespace IsTwistedPolynomialExtension

variable {A : Subring R} {x : R} (h : A.IsTwistedPolynomialExtension x)
include h

/-- Left coefficients of `x` are unique. -/
theorem eq_of_mul_eq_mul {a b : A} (hab : (a : R) * x = b * x) : a = b :=
  h.linearIndependent.smul_left_injective 1 <| by simpa [Subring.smul_def] using hab

/-- The left coefficient `a'` of `x * a = a' * x`. -/
private def twistFun (a : A) : A :=
  ⟨_, (h.exists_mul_eq_mul a a.property).choose_spec.1⟩

private theorem mul_eq_twistFun_mul (a : A) : x * a = twistFun h a * x :=
  (h.exists_mul_eq_mul a a.property).choose_spec.2

/-- The **multiplication endomorphism** `ρ` of a left twisted polynomial extension `A[x, ρ]`,
characterized by `x * a = ρ a * x` (`mul_eq_twist_mul`). -/
def twist : A →+* A where
  toFun := twistFun h
  map_one' := h.eq_of_mul_eq_mul <| by rw [← mul_eq_twistFun_mul]; simp
  map_mul' a b := h.eq_of_mul_eq_mul <| by
    rw [← mul_eq_twistFun_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, mul_assoc _ _ x,
      ← mul_eq_twistFun_mul, ← mul_assoc (twistFun h a : R), ← mul_eq_twistFun_mul, mul_assoc]
  map_zero' := h.eq_of_mul_eq_mul <| by rw [← mul_eq_twistFun_mul]; simp
  map_add' a b := h.eq_of_mul_eq_mul <| by
    rw [← mul_eq_twistFun_mul, AddMemClass.coe_add, AddMemClass.coe_add, add_mul,
      ← mul_eq_twistFun_mul, ← mul_eq_twistFun_mul, mul_add]

/-- The defining relation `x * a = ρ a * x` of the multiplication endomorphism. -/
theorem mul_eq_twist_mul (a : A) : x * a = h.twist a * x :=
  mul_eq_twistFun_mul h a

/-- The multiplication endomorphism is the unique map with `x * a = ρ a * x`. -/
theorem twist_eq_of_mul_eq {a b : A} (hab : x * a = b * x) : h.twist a = b :=
  h.eq_of_mul_eq_mul (h.mul_eq_twist_mul a ▸ hab)

/-- The evaluation `A[X; ρ] → R` at `x`. -/
private def lift : OreExtension h.twist.toIntAlgHom 0 →+* R :=
  OreExtension.lift A.subtype x fun a ↦ by simp [h.mul_eq_twist_mul]

private theorem lift_eq_linearCombination (p : OreExtension h.twist.toIntAlgHom 0) :
    lift h p = Finsupp.linearCombination A (fun n : ℕ ↦ x ^ n) p.toFinsupp := by
  induction p using OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add, ih]
    simp [lift, OreExtension.lift_apply, OreExtension.toFinsupp_monomial, Subring.smul_def]

private theorem lift_injective : Function.Injective (lift h) :=
  (injective_iff_map_eq_zero _).2 fun p hp ↦ OreExtension.toFinsupp_injective <|
    linearIndependent_iff.1 h.linearIndependent _ (lift_eq_linearCombination h p ▸ hp)

private theorem range_lift : (lift h).range = A ⊔ closure {x} := by
  refine le_antisymm ?_ (sup_le (fun a ha ↦ ⟨OreExtension.C ⟨a, ha⟩, by simp [lift]⟩)
    (closure_le.2 (Set.singleton_subset_iff.2 ⟨OreExtension.X, by simp [lift]⟩)))
  rintro _ ⟨p, rfl⟩
  induction p using OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ih =>
    rw [map_add]
    refine add_mem ?_ ih
    rw [lift, OreExtension.lift_apply, OreExtension.eval₂_monomial, coe_subtype]
    exact mul_mem ((le_sup_left : A ≤ _) a.property)
      (pow_mem ((le_sup_right : closure {x} ≤ _) (subset_closure rfl)) n)

/-- A left twisted polynomial extension `A[x, ρ]` is isomorphic to the Ore extension `A[X; ρ]`
with zero skew derivation, by the isomorphism sending `C a` to `a` and `X` to `x`. -/
def oreExtensionEquiv :
    OreExtension h.twist.toIntAlgHom 0 ≃+* (A ⊔ closure {x} : Subring R) :=
  (RingEquiv.ofBijective (lift h).rangeRestrict
    ⟨fun _ _ hpq ↦ lift_injective h (congrArg Subtype.val hpq),
      (lift h).rangeRestrict_surjective⟩).trans (RingEquiv.subringCongr (range_lift h))

private theorem coe_oreExtensionEquiv (p : OreExtension h.twist.toIntAlgHom 0) :
    (h.oreExtensionEquiv p : R) = lift h p := (rfl)

@[simp]
theorem coe_oreExtensionEquiv_C (a : A) : (h.oreExtensionEquiv (OreExtension.C a) : R) = a := by
  simp [coe_oreExtensionEquiv, lift]

@[simp]
theorem coe_oreExtensionEquiv_X : (h.oreExtensionEquiv OreExtension.X : R) = x := by
  simp [coe_oreExtensionEquiv, lift]

/-- The isomorphism `A[X; ρ] ≃+* A[x, ρ]` sends `∑ aₙ Xⁿ` to `∑ aₙ xⁿ`. -/
theorem coe_oreExtensionEquiv_apply (p : OreExtension h.twist.toIntAlgHom 0) :
    (h.oreExtensionEquiv p : R) = Finsupp.linearCombination A (fun n : ℕ ↦ x ^ n) p.toFinsupp :=
  lift_eq_linearCombination h p

@[simp]
theorem oreExtensionEquiv_symm_eq_C (a : A) (ha : (a : R) ∈ A ⊔ closure {x}) :
    h.oreExtensionEquiv.symm ⟨a, ha⟩ = OreExtension.C a :=
  h.oreExtensionEquiv.symm_apply_eq.2 (Subtype.ext (h.coe_oreExtensionEquiv_C a).symm)

@[simp]
theorem oreExtensionEquiv_symm_eq_X (hx : x ∈ A ⊔ closure {x}) :
    h.oreExtensionEquiv.symm ⟨x, hx⟩ = OreExtension.X :=
  h.oreExtensionEquiv.symm_apply_eq.2 (Subtype.ext h.coe_oreExtensionEquiv_X.symm)

/-- The elements of `A[x, ρ]` are the sums `∑ aₙ xⁿ` with `aₙ ∈ A`; the coefficients are unique by
`IsTwistedPolynomialExtension.linearIndependent`. -/
theorem mem_sup_closure_singleton_iff {r : R} :
    r ∈ A ⊔ closure {x} ↔ ∃ p : ℕ →₀ A, Finsupp.linearCombination A (fun n : ℕ ↦ x ^ n) p = r := by
  refine ⟨fun hr ↦ ⟨(h.oreExtensionEquiv.symm ⟨r, hr⟩).toFinsupp, ?_⟩, ?_⟩
  · rw [← coe_oreExtensionEquiv_apply, RingEquiv.apply_symm_apply]
  · rintro ⟨p, rfl⟩
    exact (h.coe_oreExtensionEquiv_apply ⟨p⟩) ▸ (h.oreExtensionEquiv ⟨p⟩).property

/-- In a ring without zero divisors, the multiplication endomorphism of `A[x, ρ]` is injective. -/
theorem twist_injective [NoZeroDivisors R] : Function.Injective h.twist := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  nontriviality A
  have hx : x ≠ 0 := by simpa using h.linearIndependent.ne_zero 1
  have := h.mul_eq_twist_mul a
  rw [ha, ZeroMemClass.coe_zero, zero_mul] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_left hx)

/-- **Left Ore sets in a left twisted polynomial extension** (Jategaonkar, Proposition 2.3). Let
`M ⊆ A` be a submonoid that is a left Ore set of `A` and satisfies `ρ M ⊆ M`, that is, for every
`m ∈ M` some `m' ∈ M` has `x * m = m' * x`. Then `M` is a left Ore set of `A[x, ρ]`. -/
theorem nonempty_oreSet_comap {M : Submonoid R} (hMA : (M : Set R) ⊆ A)
    [OreSet (M.comap A.subtype)] (hx : ∀ m ∈ M, ∃ m' ∈ M, x * m = m' * x) :
    Nonempty (OreSet (M.comap (A ⊔ closure {x}).subtype)) := by
  have hρ : Set.MapsTo h.twist.toIntAlgHom (M.comap A.subtype) (M.comap A.subtype) := by
    intro m hm
    obtain ⟨m', hm', hmm'⟩ := hx m hm
    rw [RingHom.toIntAlgHom_apply, SetLike.mem_coe, Submonoid.mem_comap,
      h.twist_eq_of_mul_eq (b := ⟨m', hMA hm'⟩) hmm']
    exact hm'
  let := OreExtension.oreSetMapC hρ
  convert h.oreExtensionEquiv.toMulEquiv.nonempty_oreSet_map
    ((M.comap A.subtype).map (OreExtension.CRingHom (σ := h.twist.toIntAlgHom) (δ := 0)))
  ext b
  refine ⟨fun hb ↦ Submonoid.mem_map.2 ⟨OreExtension.C ⟨b, hMA hb⟩,
    Submonoid.mem_map.2 ⟨⟨b, hMA hb⟩, hb, OreExtension.CRingHom_eq_C _⟩, Subtype.ext (by simp)⟩,
    fun hb ↦ ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := Submonoid.mem_map.1 hb
  simpa [OreExtension.CRingHom_eq_C] using ha

/-- **Left twisted polynomial extensions of left Ore domains are left Ore domains** (Jategaonkar,
Proposition 2.4). If `A` has no zero divisors, the nonzero elements of `A` form a left Ore set of
`A`, and `ρ` is injective (as it is in a ring without zero divisors, `twist_injective`), then the
nonzero elements of `A[x, ρ]` form a left Ore set of `A[x, ρ]`. -/
theorem nonempty_oreSet_nonZeroDivisors [NoZeroDivisors A] [OreSet (A)⁰]
    (hρ : Function.Injective h.twist) : Nonempty (OreSet (A ⊔ closure {x} : Subring R)⁰) := by
  let := OreExtension.oreSetNonZeroDivisors (δ := 0) (σ := h.twist.toIntAlgHom) hρ
  convert h.oreExtensionEquiv.toMulEquiv.nonempty_oreSet_map
    (OreExtension h.twist.toIntAlgHom 0)⁰
  exact (MulEquivClass.map_nonZeroDivisors h.oreExtensionEquiv).symm

end IsTwistedPolynomialExtension

end Subring

namespace TauCeti.OreExtension

/-- **Ore extensions are left twisted polynomial extensions.** In an Ore extension `A[X; σ]` with
zero skew derivation, the subring of constants `C A` and the variable `X` form a left twisted
polynomial extension: the powers of `X` are left linearly independent over the constants, and
`X * C a = C (σ a) * X`. -/
theorem isTwistedPolynomialExtension_X {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (σ : A →ₐ[k] A) :
    (CRingHom (σ := σ) (δ := 0)).range.IsTwistedPolynomialExtension X where
  linearIndependent := by
    -- Push the scalars of the monomial basis forward along the surjection `A → C A`.
    convert (monomialBasis (σ := σ) (δ := 0)).linearIndependent.map_of_surjective_injectiveₛ
      (CRingHom (σ := σ) (δ := 0)).rangeRestrict (AddMonoidHom.id _)
      (RingHom.rangeRestrict_surjective _) Function.injective_id fun a p ↦ by
        simp [smul_eq_C_mul, Subring.smul_def, CRingHom_eq_C]
    ext n
    rw [Function.comp_apply, AddMonoidHom.id_apply, monomialBasis_apply, X_pow_eq_monomial]
  exists_mul_eq_mul := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨σ a, rfl⟩, by simp [X_mul_C]⟩

end TauCeti.OreExtension
