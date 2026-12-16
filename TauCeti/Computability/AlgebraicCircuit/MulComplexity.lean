/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Computability.AlgebraicCircuit.Basic
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Nonscalar multiplications and bilinear forms

In Ostrowski's measure of the cost of a computation, additions, constants and multiplications by
constants are free and only the *nonscalar* multiplications count: those whose two arguments are
both nonconstant polynomials. A multiplication gate of a circuit is nonscalar when both of its
argument values have positive total degree (`TauCeti.Circuit.IsNonscalarMul`), and the
multiplicative complexity of a family of polynomials is the least number of nonscalar
multiplications of a circuit, without divisions, having every member of the family among its
values (`TauCeti.mulComplexity`).

The bilinear forms of an array `T : Fin a → Fin b → Fin c → R` are the polynomials
`∑ i, ∑ j, T i j l x_i y_j`, one for each `l`, in the variables `x_i = X (inl i)` and
`y_j = X (inr j)` (`TauCeti.bilinearForms`). A circuit computing them with `L` nonscalar
multiplications yields a decomposition of `T` as a sum of `2 L` products
`T i j l = ∑ m, A₀ i m * A₁ j m * A₂ l m`. The degree-two component of every value of the
circuit is a linear combination of the products of the degree-one components of the arguments of
its nonscalar multiplications: a multiplication by a constant only rescales the degree-two
component, and for a product `g h` that component is `g₀ h₂ + g₁ h₁ + g₂ h₀`. The coefficient of
`x_i y_j` in a product `(u(x) + u'(y)) (v(x) + v'(y))` of linear forms is
`u_i v'_j + v_i u'_j`, two products of a linear form in `x` and one in `y`. Nothing is divided,
so this holds over every commutative semiring; no elimination of divisions is needed, as the
circuits have none.

Conversely, a decomposition of `T` with `r` terms gives a circuit with at most `r` nonscalar
multiplications: it computes the linear forms `u_m = ∑ i, A₀ i m x_i` and `v_m = ∑ j, A₁ j m y_j`
by additions and multiplications by constants, the `r` products `u_m v_m`, and then the bilinear
forms `∑ m, A₂ l m u_m v_m`, again for free. Such circuits are built gate by gate with
`TauCeti.Circuit.snoc`, which keeps the gates, so that the count of nonscalar multiplications can
be followed.

## Main declarations

* `TauCeti.Circuit.IsNonscalarMul`, `TauCeti.Circuit.nonscalarCount`: nonscalar multiplication
  gates and their number.
* `TauCeti.mulComplexity`: the least number of nonscalar multiplications of a circuit computing
  a family; `TauCeti.exists_nonscalarCount_eq_mulComplexity` says that it is attained for a
  finite family.
* `TauCeti.bilinearForms`: the bilinear forms of a three-dimensional array, with their
  coefficients `TauCeti.coeff_bilinearForms`.
* `TauCeti.Circuit.exists_homogeneousComponent_two_val_mem_span`: the degree-two components of
  the values lie in the span of `nonscalarCount` products of degree-one components.
* `TauCeti.Circuit.exists_eq_sum_of_val_eq_bilinearForms`,
  `TauCeti.exists_eq_sum_two_mul_mulComplexity`: an array whose bilinear forms are computed with
  `L` nonscalar multiplications is a sum of `2 L` products.
* `TauCeti.Circuit.nonscalarCount_snoc`: appending a gate adds a nonscalar multiplication exactly
  when the new gate is one.
* `TauCeti.Circuit.exists_extend_of_mem_span`, `TauCeti.Circuit.exists_extend_mul`: linear
  combinations of computed values are free, and each product of two computed values costs at
  most one nonscalar multiplication.
* `TauCeti.mulComplexity_bilinearForms_le`: conversely, an array that is a sum of `r` products has
  bilinear forms computed with at most `r` nonscalar multiplications.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), Example 2.7, p. 6 (Ostrowski's measure), and Theorem 4.7, p. 17 (the bound by twice
  the multiplicative complexity, in the model with divisions).
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

universe u v

variable {V : Type u} {R : Type v} [CommSemiring R]

namespace Circuit

variable {s : ℕ}

/-- The position `k` of the circuit `c` is a *nonscalar multiplication*: its gate multiplies the
values at two earlier positions, and both of these values have positive total degree, that is,
neither is a constant polynomial. -/
def IsNonscalarMul (c : Circuit V R s) (k : Fin s) : Prop :=
  ∃ i j : Fin k, c k = Gate.mul i j ∧
    0 < (c.val (Fin.castLT i (i.isLt.trans k.isLt))).totalDegree ∧
      0 < (c.val (Fin.castLT j (j.isLt.trans k.isLt))).totalDegree

theorem isNonscalarMul_iff {c : Circuit V R s} {k : Fin s} :
    c.IsNonscalarMul k ↔ ∃ i j : Fin k, c k = Gate.mul i j ∧
      0 < (c.val (Fin.castLT i (i.isLt.trans k.isLt))).totalDegree ∧
        0 < (c.val (Fin.castLT j (j.isLt.trans k.isLt))).totalDegree :=
  Iff.rfl

/-- The number of nonscalar multiplications of a circuit. -/
def nonscalarCount (c : Circuit V R s) : ℕ :=
  Nat.card {k // c.IsNonscalarMul k}

/-- The number of nonscalar multiplications is the cardinality of the type of their positions. -/
theorem nonscalarCount_def (c : Circuit V R s) :
    c.nonscalarCount = Nat.card {k // c.IsNonscalarMul k} :=
  (rfl)

/-- The number of nonscalar multiplications as the cardinality of a finset of positions. -/
theorem nonscalarCount_eq_card_filter (c : Circuit V R s) [DecidablePred c.IsNonscalarMul] :
    c.nonscalarCount = (Finset.univ.filter c.IsNonscalarMul).card :=
  Nat.card_eq_fintype_card.trans (Fintype.card_subtype _)

/-- A circuit has at most as many nonscalar multiplications as gates. -/
theorem nonscalarCount_le (c : Circuit V R s) : c.nonscalarCount ≤ s :=
  (Finite.card_subtype_le _).trans_eq (Nat.card_eq_fintype_card.trans (Fintype.card_fin s))

/-- Appending a gate does not change which of the earlier positions are nonscalar
multiplications. -/
@[simp]
theorem isNonscalarMul_snoc_castSucc_iff (c : Circuit V R s) (g : Gate V R s) (k : Fin s) :
    (c.snoc g).IsNonscalarMul k.castSucc ↔ c.IsNonscalarMul k := by
  -- The argument positions below `k` carry the same values in both circuits.
  have h (i : Fin k) : (c.snoc g).val (Fin.castLT i (i.isLt.trans k.castSucc.isLt)) =
      c.val (Fin.castLT i (i.isLt.trans k.isLt)) :=
    c.val_snoc_castSucc g (Fin.castLT i (i.isLt.trans k.isLt))
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, (c.snoc_castSucc g k).symm.trans hij, (h i).symm ▸ hi, (h j).symm ▸ hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, (c.snoc_castSucc g k).trans hij, (h i).symm ▸ hi, (h j).symm ▸ hj⟩

/-- The appended position is a nonscalar multiplication exactly when the appended gate multiplies
two values of positive total degree. -/
theorem isNonscalarMul_snoc_last_iff (c : Circuit V R s) (g : Gate V R s) :
    (c.snoc g).IsNonscalarMul (Fin.last s) ↔
      ∃ i j : Fin s, g = Gate.mul i j ∧ 0 < (c.val i).totalDegree ∧ 0 < (c.val j).totalDegree := by
  -- The argument positions below the last one carry the values of `c`.
  have h (i : Fin s) :
      (c.snoc g).val (Fin.castLT i (i.isLt.trans (Fin.last s).isLt)) = c.val i :=
    c.val_snoc_castSucc g i
  simp only [isNonscalarMul_iff, snoc_last]
  exact exists_congr fun i ↦ exists_congr fun j ↦ by rw [h i, h j]

/-- An appended variable gate is not a nonscalar multiplication. -/
@[simp]
theorem not_isNonscalarMul_snoc_var_last (c : Circuit V R s) (v : V) :
    ¬ (c.snoc (.var v)).IsNonscalarMul (Fin.last s) := by
  simp [isNonscalarMul_snoc_last_iff]

/-- An appended constant gate is not a nonscalar multiplication. -/
@[simp]
theorem not_isNonscalarMul_snoc_const_last (c : Circuit V R s) (a : R) :
    ¬ (c.snoc (.const a)).IsNonscalarMul (Fin.last s) := by
  simp [isNonscalarMul_snoc_last_iff]

/-- An appended addition gate is not a nonscalar multiplication. -/
@[simp]
theorem not_isNonscalarMul_snoc_add_last (c : Circuit V R s) (i j : Fin s) :
    ¬ (c.snoc (.add i j)).IsNonscalarMul (Fin.last s) := by
  simp [isNonscalarMul_snoc_last_iff]

/-- An appended multiplication gate is a nonscalar multiplication exactly when both of its
arguments have positive total degree. -/
@[simp]
theorem isNonscalarMul_snoc_mul_last_iff (c : Circuit V R s) (i j : Fin s) :
    (c.snoc (.mul i j)).IsNonscalarMul (Fin.last s) ↔
      0 < (c.val i).totalDegree ∧ 0 < (c.val j).totalDegree := by
  simp [isNonscalarMul_snoc_last_iff, and_assoc]

/-- Appending a gate adds one to the number of nonscalar multiplications when the new position is
one, and nothing otherwise. -/
theorem nonscalarCount_snoc (c : Circuit V R s) (g : Gate V R s)
    [Decidable ((c.snoc g).IsNonscalarMul (Fin.last s))] :
    (c.snoc g).nonscalarCount =
      c.nonscalarCount + if (c.snoc g).IsNonscalarMul (Fin.last s) then 1 else 0 := by
  classical
  simp only [nonscalarCount_eq_card_filter, Finset.card_filter, Fin.sum_univ_castSucc,
    isNonscalarMul_snoc_castSucc_iff]
  congr

/-- Appending a gate adds at most one nonscalar multiplication. -/
theorem nonscalarCount_snoc_le (c : Circuit V R s) (g : Gate V R s) :
    (c.snoc g).nonscalarCount ≤ c.nonscalarCount + 1 := by
  classical
  rw [nonscalarCount_snoc]
  split_ifs <;> omega

/-- Appending a gate that is not a nonscalar multiplication keeps the number of nonscalar
multiplications. -/
theorem nonscalarCount_snoc_of_not_isNonscalarMul {c : Circuit V R s} {g : Gate V R s}
    (h : ¬ (c.snoc g).IsNonscalarMul (Fin.last s)) :
    (c.snoc g).nonscalarCount = c.nonscalarCount := by
  classical
  simp [nonscalarCount_snoc, h]

/-- Appending a gate that is not a nonscalar multiplication: the values of `c` and the value of
the gate are among the values of a circuit with as many nonscalar multiplications as `c`. -/
private theorem exists_snoc_of_not_isNonscalarMul (c : Circuit V R s) (g : Gate V R s)
    {p : MvPolynomial V R} (hp : g.eval c.val = p) (h : ¬ (c.snoc g).IsNonscalarMul (Fin.last s)) :
    ∃ t, ∃ c' : Circuit V R t, Set.range c.val ⊆ Set.range c'.val ∧
      p ∈ Set.range c'.val ∧ c'.nonscalarCount = c.nonscalarCount :=
  ⟨s + 1, c.snoc g, c.range_val_subset_range_val_snoc g, ⟨Fin.last s, (c.val_snoc_last g).trans hp⟩,
    nonscalarCount_snoc_of_not_isNonscalarMul h⟩

/-- One polynomial in the span of the values of `c`, the variables and `1` is computed, together
with the values of any circuit `d` extending the values of `c`, without new nonscalar
multiplications. -/
private theorem exists_extend_of_mem_span_aux (c : Circuit V R s) {p : MvPolynomial V R}
    (hp : p ∈ Submodule.span R (Set.range c.val ∪ Set.range X ∪ {1})) {t : ℕ}
    (d : Circuit V R t) (hd : Set.range c.val ⊆ Set.range d.val) :
    ∃ t', ∃ d' : Circuit V R t', Set.range d.val ⊆ Set.range d'.val ∧ p ∈ Set.range d'.val ∧
      d'.nonscalarCount = d.nonscalarCount := by
  induction hp using Submodule.span_induction generalizing t with
  | mem p hp =>
    rcases hp with (hp | ⟨v, rfl⟩) | hp
    · exact ⟨t, d, subset_rfl, hd hp, rfl⟩
    · exact d.exists_snoc_of_not_isNonscalarMul (.var v) (Gate.eval_var v _)
        (by simp)
    · exact d.exists_snoc_of_not_isNonscalarMul (.const 1)
        ((Gate.eval_const 1 _).trans (C_1.trans (Set.mem_singleton_iff.mp hp).symm))
        (by simp)
  | zero =>
    exact d.exists_snoc_of_not_isNonscalarMul (.const 0) ((Gate.eval_const 0 _).trans C_0)
      (by simp)
  | add p q _ _ hp hq =>
    obtain ⟨t₁, d₁, h₁, ⟨k₁, hk₁⟩, n₁⟩ := hp d hd
    obtain ⟨t₂, d₂, h₂, ⟨k₂, hk₂⟩, n₂⟩ := hq d₁ (hd.trans h₁)
    obtain ⟨k₁', hk₁'⟩ := h₂ ⟨k₁, rfl⟩
    obtain ⟨t₃, d₃, h₃, hp₃, n₃⟩ := d₂.exists_snoc_of_not_isNonscalarMul (.add k₁' k₂)
      (by rw [Gate.eval_add, hk₁', hk₁, hk₂]) (by simp)
    exact ⟨t₃, d₃, h₁.trans (h₂.trans h₃), hp₃, n₃.trans (n₂.trans n₁)⟩
  | smul a p _ hp =>
    -- Append the constant `a`, then multiply it with `p`: a multiplication by a constant.
    obtain ⟨t₁, d₁, h₁, ⟨k₁, hk₁⟩, n₁⟩ := hp d hd
    set d₂ := d₁.snoc (.const a)
    obtain ⟨t₃, d₃, h₃, hp₃, n₃⟩ :=
      d₂.exists_snoc_of_not_isNonscalarMul (.mul (Fin.last t₁) k₁.castSucc)
        (p := a • p)
        (by rw [Gate.eval_mul, val_snoc_last, val_snoc_castSucc, Gate.eval_const, hk₁,
          smul_eq_C_mul]) (by simp [d₂])
    exact ⟨t₃, d₃, h₁.trans ((d₁.range_val_subset_range_val_snoc _).trans h₃), hp₃,
      n₃.trans ((nonscalarCount_snoc_of_not_isNonscalarMul (by simp)).trans n₁)⟩

/-- **Linear combinations are free.** A finite family of polynomials in the span of the values
of `c`, the variables and `1` is computed, together with the values of `c`, by a circuit with as
many nonscalar multiplications as `c`. -/
theorem exists_extend_of_mem_span {ι : Type*} [Finite ι] (c : Circuit V R s)
    {f : ι → MvPolynomial V R}
    (hf : ∀ i, f i ∈ Submodule.span R (Set.range c.val ∪ Set.range X ∪ {1})) :
    ∃ t, ∃ c' : Circuit V R t, Set.range c.val ⊆ Set.range c'.val ∧
      (∀ i, ∃ k, c'.val k = f i) ∧ c'.nonscalarCount = c.nonscalarCount := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∃ t, ∃ c' : Circuit V R t, Set.range c.val ⊆ Set.range c'.val ∧
      (∀ i ∈ S, ∃ k, c'.val k = f i) ∧ c'.nonscalarCount = c.nonscalarCount by
    obtain ⟨t, c', h, hf', n⟩ := this Finset.univ
    exact ⟨t, c', h, fun i ↦ hf' i (Finset.mem_univ i), n⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨s, c, subset_rfl, by simp, rfl⟩
  | insert i S _ ih =>
    obtain ⟨t, c', h, hS, n⟩ := ih
    obtain ⟨t', c'', h', hi, n'⟩ := c.exists_extend_of_mem_span_aux (hf i) c' h
    refine ⟨t', c'', h.trans h', fun i' hi' ↦ ?_, n'.trans n⟩
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact hi
    · obtain ⟨k, hk⟩ := hS i' hi'
      exact h' ⟨k, hk⟩

/-- **Each product costs at most one.** For finite families `u`, `v` of values of `c`, the products
`u m * v m` are computed, together with the values of `c`, by a circuit with at most
`c.nonscalarCount + Nat.card κ` nonscalar multiplications. -/
theorem exists_extend_mul {κ : Type*} [Finite κ] (c : Circuit V R s)
    {u v : κ → MvPolynomial V R} (hu : ∀ m, ∃ k, c.val k = u m) (hv : ∀ m, ∃ k, c.val k = v m) :
    ∃ t, ∃ c' : Circuit V R t, Set.range c.val ⊆ Set.range c'.val ∧
      (∀ m, ∃ k, c'.val k = u m * v m) ∧ c'.nonscalarCount ≤ c.nonscalarCount + Nat.card κ := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  suffices ∀ S : Finset κ, ∃ t, ∃ c' : Circuit V R t, Set.range c.val ⊆ Set.range c'.val ∧
      (∀ m ∈ S, ∃ k, c'.val k = u m * v m) ∧ c'.nonscalarCount ≤ c.nonscalarCount + S.card by
    obtain ⟨t, c', h, huv, n⟩ := this Finset.univ
    exact ⟨t, c', h, fun m ↦ huv m (Finset.mem_univ m),
      n.trans_eq (by rw [Finset.card_univ, Nat.card_eq_fintype_card])⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨s, c, subset_rfl, by simp, by simp⟩
  | insert m S hm ih =>
    obtain ⟨t, c', h, hS, n⟩ := ih
    obtain ⟨i, hi⟩ := h (hu m)
    obtain ⟨j, hj⟩ := h (hv m)
    refine ⟨t + 1, c'.snoc (.mul i j), h.trans (c'.range_val_subset_range_val_snoc _),
      fun m' hm' ↦ ?_,
      (c'.nonscalarCount_snoc_le _).trans (by rw [Finset.card_insert_of_notMem hm]; omega)⟩
    rcases Finset.mem_insert.mp hm' with rfl | hm'
    · exact ⟨Fin.last t, by rw [val_snoc_last, Gate.eval_mul, hi, hj]⟩
    · obtain ⟨k, hk⟩ := hS m' hm'
      exact ⟨k.castSucc, by rw [val_snoc_castSucc, hk]⟩

/-- The product of the degree-one components of the two argument values of a multiplication
gate, and `0` at a gate of another kind. -/
private def linProd (c : Circuit V R s) (k : Fin s) : MvPolynomial V R :=
  match c k with
  | .mul i j => homogeneousComponent 1 (c.val (Fin.castLT i (i.isLt.trans k.isLt))) *
      homogeneousComponent 1 (c.val (Fin.castLT j (j.isLt.trans k.isLt)))
  | _ => 0

/-- The degree-two component of every value lies in the span of the products of the degree-one
components of the arguments of the nonscalar multiplications. -/
private theorem homogeneousComponent_two_val_mem_span (c : Circuit V R s) (k : Fin s) :
    homogeneousComponent 2 (c.val k) ∈
      Submodule.span R (Set.range fun m : {k // c.IsNonscalarMul k} ↦ c.linProd m) := by
  set P := Submodule.span R (Set.range fun m : {k // c.IsNonscalarMul k} ↦ c.linProd m)
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have ih' (i : Fin k) :
        homogeneousComponent 2 (c.val (Fin.castLT i (i.isLt.trans k.isLt))) ∈ P :=
      ih _ i.isLt
    rw [val_apply]
    rcases hk : c k with v | a | ⟨i, j⟩ | ⟨i, j⟩
    · rw [Gate.eval_var,
        homogeneousComponent_eq_zero _ _ ((totalDegree_X_le v).trans_lt one_lt_two)]
      exact P.zero_mem
    · rw [Gate.eval_const, homogeneousComponent_eq_zero _ _ (by simp)]
      exact P.zero_mem
    · rw [Gate.eval_add, map_add]
      exact P.add_mem (ih' i) (ih' j)
    · rw [Gate.eval_mul]
      set g := c.val (Fin.castLT i (i.isLt.trans k.isLt))
      set h := c.val (Fin.castLT j (j.isLt.trans k.isLt))
      by_cases hg : g.totalDegree = 0
      · rw [totalDegree_eq_zero_iff_eq_C.mp hg, C_mul', map_smul]
        exact P.smul_mem _ (ih' j)
      by_cases hh : h.totalDegree = 0
      · rw [totalDegree_eq_zero_iff_eq_C.mp hh, mul_comm, C_mul', map_smul]
        exact P.smul_mem _ (ih' i)
      have hns : c.IsNonscalarMul k :=
        ⟨i, j, hk, Nat.pos_of_ne_zero hg, Nat.pos_of_ne_zero hh⟩
      rw [homogeneousComponent_two_mul]
      refine P.add_mem (P.add_mem (P.smul_mem _ (ih' j)) (Submodule.subset_span ⟨⟨k, hns⟩, ?_⟩))
        (P.smul_mem _ (ih' i))
      simp only [linProd, hk, g, h]

/-- **The quadratic parts of the values.** There are polynomials `u m` and `v m` for each
nonscalar multiplication `m` of `c` such that the degree-two component of every value of `c` is a
linear combination of the products of the degree-one components of `u m` and `v m`. -/
theorem exists_homogeneousComponent_two_val_mem_span (c : Circuit V R s) :
    ∃ u v : {k // c.IsNonscalarMul k} → MvPolynomial V R, ∀ k,
      homogeneousComponent 2 (c.val k) ∈ Submodule.span R
        (Set.range fun m ↦ homogeneousComponent 1 (u m) * homogeneousComponent 1 (v m)) := by
  have hm (m : {k // c.IsNonscalarMul k}) : ∃ i j : Fin m.val, c m = Gate.mul i j :=
    let ⟨i, j, h, _⟩ := m.property
    ⟨i, j, h⟩
  choose i j hij using hm
  refine ⟨fun m ↦ c.val (Fin.castLT (i m) ((i m).isLt.trans m.val.isLt)),
    fun m ↦ c.val (Fin.castLT (j m) ((j m).isLt.trans m.val.isLt)), fun k ↦ ?_⟩
  convert c.homogeneousComponent_two_val_mem_span k using 4 with m
  simp only [linProd, hij m]

end Circuit

/-- The *multiplicative complexity* of a family `f` of polynomials: the least number of nonscalar
multiplications of a circuit having every `f i` among its values. This is Ostrowski's measure,
in which additions, constants and multiplications by constants are free, for circuits without
divisions. It is attained for a finite family (`exists_nonscalarCount_eq_mulComplexity`); a
family with infinitely many distinct members has no such circuit, and the junk value `0`. -/
def mulComplexity {ι : Type*} (f : ι → MvPolynomial V R) : ℕ :=
  sInf {L | ∃ s, ∃ c : Circuit V R s, (∀ i, ∃ k, c.val k = f i) ∧ c.nonscalarCount = L}

section mulComplexity

variable {ι : Type*} {f : ι → MvPolynomial V R}

/-- A circuit having every member of a family among its values has at least as many nonscalar
multiplications as the multiplicative complexity of the family. -/
theorem mulComplexity_le_nonscalarCount {s : ℕ} (c : Circuit V R s)
    (hc : ∀ i, ∃ k, c.val k = f i) : mulComplexity f ≤ c.nonscalarCount :=
  Nat.sInf_le ⟨s, c, hc, rfl⟩

/-- The multiplicative complexity of a finite family is attained by some circuit. -/
theorem exists_nonscalarCount_eq_mulComplexity [Finite ι] (f : ι → MvPolynomial V R) :
    ∃ s, ∃ c : Circuit V R s, (∀ i, ∃ k, c.val k = f i) ∧ c.nonscalarCount = mulComplexity f := by
  obtain ⟨s, hs⟩ := exists_computesAll f
  obtain ⟨c, hc⟩ := computesAll_iff.mp hs
  exact Nat.sInf_mem (s := {L | ∃ s, ∃ c : Circuit V R s, (∀ i, ∃ k, c.val k = f i) ∧
    c.nonscalarCount = L}) ⟨_, s, c, hc, rfl⟩

/-- A finite family has multiplicative complexity at most `L` exactly when some circuit with at
most `L` nonscalar multiplications has all of its members among its values. -/
theorem mulComplexity_le_iff [Finite ι] {L : ℕ} :
    mulComplexity f ≤ L ↔
      ∃ s, ∃ c : Circuit V R s, (∀ i, ∃ k, c.val k = f i) ∧ c.nonscalarCount ≤ L := by
  refine ⟨fun h ↦ ?_, fun ⟨s, c, hc, hL⟩ ↦ (mulComplexity_le_nonscalarCount c hc).trans hL⟩
  obtain ⟨s, c, hc, hL⟩ := exists_nonscalarCount_eq_mulComplexity f
  exact ⟨s, c, hc, hL.trans_le h⟩

end mulComplexity

section bilinearForms

variable {a b c : ℕ}

/-- The bilinear forms of an array `T : Fin a → Fin b → Fin c → R`: for each `l`, the polynomial
`∑ i, ∑ j, T i j l x_i y_j` in the variables `x_i = X (inl i)` and `y_j = X (inr j)`. -/
def bilinearForms (T : Fin a → Fin b → Fin c → R) (l : Fin c) :
    MvPolynomial (Fin a ⊕ Fin b) R :=
  ∑ i, ∑ j, C (T i j l) * X (.inl i) * X (.inr j)

/-- The `l`-th bilinear form of `T` as a sum of monomials `T i j l x_i y_j`. -/
theorem bilinearForms_apply (T : Fin a → Fin b → Fin c → R) (l : Fin c) :
    bilinearForms T l = ∑ i, ∑ j, C (T i j l) * X (.inl i) * X (.inr j) :=
  (rfl)

/-- The coefficient of `x_i y_j` in the `l`-th bilinear form of `T` is `T i j l`. -/
@[simp]
theorem coeff_bilinearForms (T : Fin a → Fin b → Fin c → R) (l : Fin c) (i : Fin a)
    (j : Fin b) :
    (bilinearForms T l).coeff (Finsupp.single (.inl i) 1 + Finsupp.single (.inr j) 1) =
      T i j l := by
  classical
  simp only [bilinearForms, coeff_sum, mul_assoc, coeff_C_mul, X, monomial_mul_monomial, one_mul,
    coeff_monomial, Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
  simp [ite_and]

/-- The bilinear forms of an array are homogeneous of degree two. -/
theorem isHomogeneous_bilinearForms (T : Fin a → Fin b → Fin c → R) (l : Fin c) :
    (bilinearForms T l).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ IsHomogeneous.sum _ _ _ fun _ _ ↦
    ((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _))

/-- **Bilinear forms from nonscalar multiplications.** If a circuit has every bilinear form of
`T` among its values, then `T` is a sum of `2 L` products of a vector indexed by `Fin a`, one
indexed by `Fin b` and one indexed by `Fin c`, where `L` is the number of nonscalar
multiplications of the circuit. -/
theorem Circuit.exists_eq_sum_of_val_eq_bilinearForms {T : Fin a → Fin b → Fin c → R} {s : ℕ}
    (γ : Circuit (Fin a ⊕ Fin b) R s) (hγ : ∀ l, ∃ k, γ.val k = bilinearForms T l) :
    ∃ (A₀ : Matrix (Fin a) (Fin (2 * γ.nonscalarCount)) R)
      (A₁ : Matrix (Fin b) (Fin (2 * γ.nonscalarCount)) R)
      (A₂ : Matrix (Fin c) (Fin (2 * γ.nonscalarCount)) R),
      ∀ i j l, T i j l = ∑ m, A₀ i m * A₁ j m * A₂ l m := by
  classical
  obtain ⟨u, v, huv⟩ := γ.exists_homogeneousComponent_two_val_mem_span
  -- Each bilinear form is its own degree-two component, a combination of the products.
  have hT (l : Fin c) : ∃ w : {k // γ.IsNonscalarMul k} → R,
      ∑ m, w m • (homogeneousComponent 1 (u m) * homogeneousComponent 1 (v m)) =
        homogeneousComponent 2 (bilinearForms T l) := by
    obtain ⟨k, hk⟩ := hγ l
    have := huv k
    rwa [hk, Submodule.mem_span_range_iff_exists_fun] at this
  choose w hw using hT
  -- Read off the coefficient of `x_i y_j`: two products for each nonscalar multiplication.
  let x (i : Fin a) : Fin a ⊕ Fin b →₀ ℕ := Finsupp.single (.inl i) 1
  let y (j : Fin b) : Fin a ⊕ Fin b →₀ ℕ := Finsupp.single (.inr j) 1
  let e : Fin 2 × {k // γ.IsNonscalarMul k} ≃ Fin (2 * γ.nonscalarCount) :=
    ((Equiv.refl (Fin 2)).prodCongr (Finite.equivFin _)).trans finProdFinEquiv
  refine ⟨fun i m ↦ ![(u (e.symm m).2).coeff (x i), (v (e.symm m).2).coeff (x i)] (e.symm m).1,
    fun j m ↦ ![(v (e.symm m).2).coeff (y j), (u (e.symm m).2).coeff (y j)] (e.symm m).1,
    fun l m ↦ w l (e.symm m).2, fun i j l ↦ ?_⟩
  have hTc : T i j l = (∑ m, w l m •
      (homogeneousComponent 1 (u m) * homogeneousComponent 1 (v m))).coeff (x i + y j) := by
    rw [hw l, homogeneousComponent_eq_self (isHomogeneous_bilinearForms T l), coeff_bilinearForms]
  rw [hTc, ← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, coeff_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_single_add_single_homogeneousComponent_one_mul Sum.inl_ne_inr]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, x, y]
  ring

/-- The bilinear forms of `T = ∑ m, A₀ i m * A₁ j m * A₂ l m` are the combinations, with the
coefficients `A₂ l m`, of the products of the linear forms `∑ i, A₀ i m x_i` and
`∑ j, A₁ j m y_j`. -/
theorem bilinearForms_eq_sum_smul_mul {T : Fin a → Fin b → Fin c → R} {r : ℕ}
    {A₀ : Matrix (Fin a) (Fin r) R} {A₁ : Matrix (Fin b) (Fin r) R} {A₂ : Matrix (Fin c) (Fin r) R}
    (h : ∀ i j l, T i j l = ∑ m, A₀ i m * A₁ j m * A₂ l m) (l : Fin c) :
    bilinearForms T l = ∑ m, A₂ l m • ((∑ i, C (A₀ i m) * X (.inl i)) *
      ∑ j, C (A₁ j m) * X (.inr j)) := by
  simp only [bilinearForms_apply, h, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, smul_eq_C_mul]
  -- Both sides are sums over `(i, j, m)`, in the orders `i, j, m` and `m, j, i`.
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)))
  ring

/-- **Multiplicative complexity and decompositions.** If `T` is a sum of `r` products
`T i j l = ∑ m, A₀ i m * A₁ j m * A₂ l m`, then its bilinear forms are computed with at most `r`
nonscalar multiplications: the products of the linear forms `∑ i, A₀ i m x_i` and
`∑ j, A₁ j m y_j`, combined linearly with the coefficients `A₂ l m`. -/
theorem mulComplexity_bilinearForms_le {T : Fin a → Fin b → Fin c → R} {r : ℕ}
    {A₀ : Matrix (Fin a) (Fin r) R} {A₁ : Matrix (Fin b) (Fin r) R} {A₂ : Matrix (Fin c) (Fin r) R}
    (h : ∀ i j l, T i j l = ∑ m, A₀ i m * A₁ j m * A₂ l m) :
    mulComplexity (bilinearForms T) ≤ r := by
  set u : Fin r → MvPolynomial (Fin a ⊕ Fin b) R := fun m ↦ ∑ i, C (A₀ i m) * X (.inl i)
  set v : Fin r → MvPolynomial (Fin a ⊕ Fin b) R := fun m ↦ ∑ j, C (A₁ j m) * X (.inr j)
  -- Start from the empty circuit and add the linear forms `u m` and `v m`, at no cost.
  let γ₀ : Circuit (Fin a ⊕ Fin b) R 0 := fun k ↦ k.elim0
  have hlin {n : ℕ} (γ : Circuit (Fin a ⊕ Fin b) R n) {ι : Type} [Fintype ι] (e : ι → Fin a ⊕ Fin b)
      (w : ι → R) :
      ∑ i, C (w i) * X (e i) ∈ Submodule.span R (Set.range γ.val ∪ Set.range X ∪ {1}) := by
    simp only [C_mul']
    exact Submodule.sum_smul_mem _ w fun i _ ↦
      Submodule.subset_span (Or.inl (Or.inr ⟨e i, rfl⟩))
  obtain ⟨s₁, γ₁, -, huv, n₁⟩ := γ₀.exists_extend_of_mem_span (f := Sum.elim u v)
    fun m ↦ m.casesOn (fun m ↦ hlin γ₀ _ _) (fun m ↦ hlin γ₀ _ _)
  -- At most one nonscalar multiplication for each product `u m * v m`.
  obtain ⟨s₂, γ₂, -, hprod, n₂⟩ :=
    γ₁.exists_extend_mul (u := u) (v := v) (fun m ↦ huv (.inl m)) (fun m ↦ huv (.inr m))
  -- The bilinear forms are linear combinations of these products, again at no cost.
  obtain ⟨s₃, γ₃, -, hT, n₃⟩ := γ₂.exists_extend_of_mem_span (f := bilinearForms T) fun l ↦ by
    rw [bilinearForms_eq_sum_smul_mul h l]
    refine Submodule.sum_smul_mem _ (A₂ l) fun m _ ↦ Submodule.subset_span ?_
    obtain ⟨k, hk⟩ := hprod m
    exact Or.inl (Or.inl ⟨k, hk⟩)
  refine (mulComplexity_le_nonscalarCount γ₃ hT).trans ?_
  have := γ₀.nonscalarCount_le
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at n₂
  omega

/-- **Rank and multiplicative complexity.** An array `T` is a sum of `2 L` products of a vector
indexed by `Fin a`, one indexed by `Fin b` and one indexed by `Fin c`, where `L` is the
multiplicative complexity of its bilinear forms. -/
theorem exists_eq_sum_two_mul_mulComplexity (T : Fin a → Fin b → Fin c → R) :
    ∃ (A₀ : Matrix (Fin a) (Fin (2 * mulComplexity (bilinearForms T))) R)
      (A₁ : Matrix (Fin b) (Fin (2 * mulComplexity (bilinearForms T))) R)
      (A₂ : Matrix (Fin c) (Fin (2 * mulComplexity (bilinearForms T))) R),
      ∀ i j l, T i j l = ∑ m, A₀ i m * A₁ j m * A₂ l m := by
  obtain ⟨s, γ, hγ, hL⟩ := exists_nonscalarCount_eq_mulComplexity (bilinearForms T)
  rw [← hL]
  exact γ.exists_eq_sum_of_val_eq_bilinearForms hγ

end bilinearForms

end TauCeti
