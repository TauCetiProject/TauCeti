/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.LinearAlgebra.FiniteDimensional.Fiber
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# The number of symplectic families over a finite field

Let `B` be a nondegenerate alternating bilinear form on a vector space `V` of dimension `d` over a
finite field `K` with `q` elements, and let `l` be a finite type with `k` elements. A
**symplectic family** indexed by `l` is a family `v : l ⊕ l → V` whose Gram matrix is the standard
alternating matrix, `B (v a) (v b) = Matrix.J l K a b`: the pairs `(v (inl i), v (inr i))` are
hyperbolic pairs, `B (v (inr i)) (v (inl i)) = 1`, orthogonal to each other. When `2 * k = d` these
are exactly the symplectic bases of `B`, the bases in which `B` has matrix `Matrix.J l K`. This
file counts them:

```text
#{symplectic families indexed by l} = ∏_{i < k} (q ^ (d - 2 i) - 1) q ^ (d - 2 i - 1).
```

The count is by adjoining one hyperbolic pair at a time. For a symplectic family `w` indexed by
`l`, the linear map `x ↦ (B (w a) x)_a` onto `K ^ (l ⊕ l)` is surjective, with the explicit section
`c ↦ ∑ b, -(J c)_b • w b`, because `J * J = -1`. So the common orthogonal `W` of the family has
dimension `d - 2 k`. A family indexed by `Option l` extending `w` is a pair `(x, y)` of vectors of
`W` with `B y x = 1`; the other conditions follow from `B` being alternating. For `x = 0` there is
no such `y`, and for `x ≠ 0` in `W` nondegeneracy provides a vector of `W` pairing nontrivially
with `x`, so the `y` form the fibre over `(0, 1)` of a surjective linear map onto
`K ^ (l ⊕ l) × K`, of size `q ^ (d - 2 k - 1)`
(`LinearMap.natCard_fiber_of_surjective`). This gives `(q ^ (d - 2 k) - 1) q ^ (d - 2 k - 1)`
extensions of each family indexed by `l`, independently of the family.

Applied to the standard form on `K ^ (l ⊕ l)`, whose symplectic families are the rows of the
symplectic matrices, this computes the order of the finite symplectic group
`Sp_{2k}(𝔽_q)` (`Matrix.card_symplecticGroup_field`).

## Main results

* `LinearMap.BilinForm.IsAlt.card_symplecticFamily`: the number of symplectic families indexed by
  `l` of a nondegenerate alternating form over a finite field.

## References

* E. Artin, *Geometric Algebra* (1957), Chapter III, §6 (the order of the symplectic group).
* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 8.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Matrix Module

section Extension

/-- The family indexed by `Option l` extending `w` by the vectors `x` at `inl none` and `y` at
`inr none`. -/
private def extend {l V : Type*} (w : l ⊕ l → V) (x y : V) : Option l ⊕ Option l → V :=
  Sum.elim (fun o => o.elim x (w ∘ Sum.inl)) (fun o => o.elim y (w ∘ Sum.inr))

/-- Every family indexed by `Option l` extends its restriction to `l`. -/
private theorem extend_restrict {l V : Type*} (v : Option l ⊕ Option l → V) :
    extend (v ∘ Sum.map some some) (v (.inl none)) (v (.inr none)) = v := by
  funext a
  rcases a with (_ | i) | (_ | i) <;> rfl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
variable {l : Type*} [Fintype l] [DecidableEq l]

omit [Fintype l] in
/-- The Gram matrix of an extended family is `J` exactly when the original family has Gram matrix
`J`, the new vectors `x, y` are orthogonal to it, and `B y x = 1`. -/
private theorem forall_extend_eq_J_iff (hB : B.IsAlt) (w : l ⊕ l → V) (x y : V) :
    (∀ a b, B (extend w x y a) (extend w x y b) = J (Option l) K a b) ↔
      (∀ a b, B (w a) (w b) = J l K a b) ∧ (∀ a, B (w a) x = 0) ∧ (∀ a, B (w a) y = 0) ∧
        B y x = 1 := by
  have skew (u v : V) : B u v = -B v u := by rw [hB.neg_eq]
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_, ?_⟩
    · have := h (Sum.map some some a) (Sum.map some some b)
      rcases a with i | i <;> rcases b with j | j <;> simpa [extend, J, Matrix.one_apply] using this
    · have := h (Sum.map some some a) (.inl none)
      rcases a with i | i <;> simpa [extend, J] using this
    · have := h (Sum.map some some a) (.inr none)
      rcases a with i | i <;> simpa [extend, J, Matrix.one_apply] using this
    · simpa [extend, J] using h (.inr none) (.inl none)
  · rintro ⟨hw, hx, hy, hyx⟩ a b
    rcases a with (_ | i) | (_ | i) <;> rcases b with (_ | j) | (_ | j) <;>
      simp [extend, J, Matrix.one_apply, hB.self_eq_zero, hw, hx, hy, hyx, skew x, skew y]

omit [Fintype l] in
/-- The symplectic families indexed by `Option l` are the symplectic families `w` indexed by `l`
together with a pair `(x, y)` orthogonal to `w` with `B y x = 1`. -/
private def optionEquiv (hB : B.IsAlt) :
    {v : Option l ⊕ Option l → V // ∀ a b, B (v a) (v b) = J (Option l) K a b} ≃
      Σ w : {w : l ⊕ l → V // ∀ a b, B (w a) (w b) = J l K a b},
        {p : V × V // (∀ a, B (w.val a) p.1 = 0) ∧ (∀ a, B (w.val a) p.2 = 0) ∧ B p.2 p.1 = 1} where
  toFun v :=
    have h := (forall_extend_eq_J_iff hB _ _ _).mp ((extend_restrict v.val).symm ▸ v.property)
    ⟨⟨v.val ∘ Sum.map some some, h.1⟩, ⟨(v.val (.inl none), v.val (.inr none)), h.2⟩⟩
  invFun s := ⟨extend s.fst.val s.snd.val.1 s.snd.val.2,
    (forall_extend_eq_J_iff hB _ _ _).mpr ⟨s.fst.property, s.snd.property⟩⟩
  left_inv v := Subtype.ext (extend_restrict v.val)
  right_inv s := by
    refine Sigma.subtype_ext (Subtype.ext ?_) rfl
    funext a
    rcases a with i | i <;> rfl

end Extension

section Count

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}
variable {l : Type*} [Fintype l] [DecidableEq l] {w : l ⊕ l → V}

/-- The pairing of a vector against the family `w`. -/
private def pairing (w : l ⊕ l → V) : V →ₗ[K] l ⊕ l → K :=
  LinearMap.pi fun a => B (w a)

omit [Fintype l] [DecidableEq l] in
private theorem pairing_apply (w : l ⊕ l → V) (x : V) (a : l ⊕ l) :
    pairing (B := B) w x a = B (w a) x :=
  rfl

/-- A section of the pairing against a symplectic family: the vector `∑ b, -(J c)_b • w b` pairs
to `c`, since `J * J = -1`. -/
private def lift (w : l ⊕ l → V) (c : l ⊕ l → K) : V :=
  ∑ b, (-(J l K *ᵥ c)) b • w b

private theorem pairing_lift (hw : ∀ a b, B (w a) (w b) = J l K a b) (c : l ⊕ l → K) :
    pairing (B := B) w (lift w c) = c := by
  have h : pairing (B := B) w (lift w c) = J l K *ᵥ (-(J l K *ᵥ c)) := by
    funext a
    simp only [pairing_apply, lift, map_sum, map_smul, smul_eq_mul, hw, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [h, mulVec_neg, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, neg_neg]

/-- The vectors of the section pair trivially with the common orthogonal of the family. -/
private theorem apply_lift_eq_zero {x : V} (hx : pairing (B := B) w x = 0) (c : l ⊕ l → K) :
    B (lift w c) x = 0 := by
  have hx' (b : l ⊕ l) : B (w b) x = 0 := congrFun hx b
  simp [lift, hx']

variable [FiniteDimensional K V]

/-- The common orthogonal of a symplectic family indexed by `l` has `q ^ (d - 2 k)` elements. -/
private theorem card_pairing_eq_zero (hw : ∀ a b, B (w a) (w b) = J l K a b) :
    Nat.card {x // pairing (B := B) w x = 0} =
      Nat.card K ^ (finrank K V - 2 * Fintype.card l) := by
  rw [LinearMap.natCard_fiber_of_surjective _ fun c => ⟨lift w c, pairing_lift hw c⟩,
    finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

/-- For a nonzero `x` orthogonal to a symplectic family `w`, the vectors `y` orthogonal to `w` with
`B y x = 1` form a fibre of a surjective linear map onto `K ^ (l ⊕ l) × K`. -/
private theorem card_pairing_eq_zero_and_apply_eq_one (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hw : ∀ a b, B (w a) (w b) = J l K a b) {x : V} (hx : pairing (B := B) w x = 0)
    (hx₀ : x ≠ 0) :
    Nat.card {y // pairing (B := B) w y = 0 ∧ B y x = 1} =
      Nat.card K ^ (finrank K V - 2 * Fintype.card l - 1) := by
  -- Nondegeneracy gives `z` with `B z x ≠ 0`; projecting `z` to the common orthogonal of `w`
  -- does not change `B z x`.
  obtain ⟨z, hz⟩ : ∃ z, B z x ≠ 0 := by
    by_contra! h
    exact hx₀ (hnd.1 x fun z => by rw [← hB.neg_eq, h z, neg_zero])
  set z' := z - lift w (pairing (B := B) w z)
  have hz'w : pairing (B := B) w z' = 0 := by
    simp [z', pairing_lift hw]
  have hz'x : B z' x = B z x := by
    simp [z', apply_lift_eq_zero hx]
  let f : V →ₗ[K] (l ⊕ l → K) × K := (pairing (B := B) w).prod (B.flip x)
  have hf : Function.Surjective f := by
    rintro ⟨c, t⟩
    refine ⟨lift w c + (t / B z x) • z', ?_⟩
    simp [f, pairing_lift hw, hz'w, hz'x, apply_lift_eq_zero hx, hz]
  have e : {y // pairing (B := B) w y = 0 ∧ B y x = 1} ≃ {y // f y = (0, 1)} :=
    Equiv.subtypeEquivRight fun y => by simp [f, Prod.ext_iff]
  rw [Nat.card_congr e, LinearMap.natCard_fiber_of_surjective f hf, finrank_prod,
    finrank_fintype_fun_eq_card, Fintype.card_sum, finrank_self]
  congr 1
  omega

variable [Finite K]

/-- Each symplectic family indexed by `l` has `(q ^ (d - 2 k) - 1) q ^ (d - 2 k - 1)` extensions
by a hyperbolic pair orthogonal to it. -/
private theorem card_extension (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hw : ∀ a b, B (w a) (w b) = J l K a b) :
    Nat.card {p : V × V // (∀ a, B (w a) p.1 = 0) ∧ (∀ a, B (w a) p.2 = 0) ∧ B p.2 p.1 = 1} =
      (Nat.card K ^ (finrank K V - 2 * Fintype.card l) - 1) *
        Nat.card K ^ (finrank K V - 2 * Fintype.card l - 1) := by
  classical
  have : Finite V := Module.finite_of_finite K
  let W := {x // pairing (B := B) w x = 0}
  have : Fintype W := Fintype.ofFinite W
  let g (x : W) : Type _ := {y // pairing (B := B) w y = 0 ∧ B y x.val = 1}
  -- Split a pair `(x, y)` as the vector `x` of the common orthogonal and the admissible `y`.
  have e : {p : V × V // (∀ a, B (w a) p.1 = 0) ∧ (∀ a, B (w a) p.2 = 0) ∧ B p.2 p.1 = 1} ≃
      Σ x : W, g x :=
    { toFun p := ⟨⟨p.val.1, funext p.property.1⟩,
        ⟨p.val.2, funext p.property.2.1, p.property.2.2⟩⟩
      invFun s := ⟨(s.fst.val, s.snd.val), congrFun s.fst.property,
        congrFun s.snd.property.1, s.snd.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hg (x : W) : Nat.card (g x) =
      if x = ⟨0, map_zero _⟩ then 0 else Nat.card K ^ (finrank K V - 2 * Fintype.card l - 1) := by
    split_ifs with h
    · subst h
      simp [g]
    · exact card_pairing_eq_zero_and_apply_eq_one hB hnd hw x.property
        fun h' => h (Subtype.ext h')
  have hW : Fintype.card W = Nat.card K ^ (finrank K V - 2 * Fintype.card l) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_pairing_eq_zero hw
  rw [Nat.card_congr e, Nat.card_sigma, Fintype.sum_congr _ _ hg]
  simp [Finset.sum_ite, Finset.filter_ne', Finset.card_univ, hW]

end Count

section Main

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}

/-- The number of symplectic families does not depend on the index type beyond its cardinality:
reindexing along `e : l₁ ≃ l₂` is a bijection, since it carries `J` to `J`. -/
private theorem card_symplecticFamily_congr {l₁ l₂ : Type*} [DecidableEq l₁] [DecidableEq l₂]
    (e : l₁ ≃ l₂) :
    Nat.card {v : l₁ ⊕ l₁ → V // ∀ a b, B (v a) (v b) = J l₁ K a b} =
      Nat.card {v : l₂ ⊕ l₂ → V // ∀ a b, B (v a) (v b) = J l₂ K a b} := by
  set σ := Equiv.sumCongr e e
  have hJ (a b : l₂ ⊕ l₂) : J l₂ K a b = J l₁ K (σ.symm a) (σ.symm b) := by
    rw [← reindex_sumCongr_J (R := K) e, reindex_apply, submatrix_apply]
  refine Nat.card_congr ((Equiv.arrowCongr σ (Equiv.refl V)).subtypeEquiv fun v => ?_)
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, hJ]
  exact ⟨fun h a b => h _ _, fun h a b => by simpa using h (σ a) (σ b)⟩

variable [Finite K] [FiniteDimensional K V]

/-- Each symplectic family indexed by `l` has the same number of extensions to `Option l`. -/
private theorem card_symplecticFamily_option (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (l : Type*) [Fintype l] [DecidableEq l] :
    Nat.card {v : Option l ⊕ Option l → V // ∀ a b, B (v a) (v b) = J (Option l) K a b} =
      Nat.card {v : l ⊕ l → V // ∀ a b, B (v a) (v b) = J l K a b} *
        ((Nat.card K ^ (finrank K V - 2 * Fintype.card l) - 1) *
          Nat.card K ^ (finrank K V - 2 * Fintype.card l - 1)) := by
  have : Finite V := Module.finite_of_finite K
  have : Fintype {w : l ⊕ l → V // ∀ a b, B (w a) (w b) = J l K a b} := Fintype.ofFinite _
  rw [Nat.card_congr (optionEquiv hB), Nat.card_sigma,
    Fintype.sum_congr _ _ fun w => card_extension hB hnd w.property, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

/-- **The number of symplectic families.** Let `B` be a nondegenerate alternating form on a
vector space `V` of dimension `d` over a finite field with `q` elements. The families
`v : l ⊕ l → V` indexed by a finite type `l` with `k` elements whose Gram matrix is the standard
alternating matrix, `B (v a) (v b) = Matrix.J l K a b`, number
`∏_{i < k} (q ^ (d - 2 i) - 1) q ^ (d - 2 i - 1)`. For `2 k = d` these are the symplectic bases of
`B`. For `2 k > d` there are none; correspondingly, as `d` is even, the factor at `i = d / 2` is
`q ^ 0 - 1 = 0`. -/
theorem IsAlt.card_symplecticFamily (hB : B.IsAlt) (hnd : B.Nondegenerate) (l : Type*) [Finite l]
    [DecidableEq l] :
    Nat.card {v : l ⊕ l → V // ∀ a b, B (v a) (v b) = J l K a b} =
      ∏ i ∈ Finset.range (Nat.card l),
        (Nat.card K ^ (finrank K V - 2 * i) - 1) * Nat.card K ^ (finrank K V - 2 * i - 1) := by
  -- Induct on `l`, with the decidable equality generalized so that each step may choose it.
  revert ‹DecidableEq l›
  induction l using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro _
    let := e.decidableEq
    rw [← card_symplecticFamily_congr e, ih, Nat.card_congr e]
  | h_empty =>
    intro _
    have : Unique {v : PEmpty ⊕ PEmpty → V // ∀ a b, B (v a) (v b) = J PEmpty K a b} :=
      ⟨⟨⟨isEmptyElim, fun a => isEmptyElim a⟩⟩, fun v => Subtype.ext (funext isEmptyElim)⟩
    simp
  | @h_option α _ ih =>
    intro inst
    classical
    -- The step lemma is stated with the `DecidableEq (Option α)` instance induced from `α`;
    -- replace the reverted instance by it.
    obtain rfl : inst = Option.instDecidableEq := Subsingleton.elim _ _
    rw [card_symplecticFamily_option hB hnd α, ih, Finite.card_option, Finset.prod_range_succ,
      Nat.card_eq_fintype_card]

end Main

end LinearMap.BilinForm
