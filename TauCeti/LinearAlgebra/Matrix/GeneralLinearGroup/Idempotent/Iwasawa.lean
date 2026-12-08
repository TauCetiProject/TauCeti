/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Ring.Idempotent.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.Valuation.Pair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# The Iwasawa decomposition along an idempotent

Let `e` be an idempotent of a ring `A`. The units commuting with `e` form the subgroup
`TauCeti.unitsCentralizer A e` (for a coordinate projector of matrices, the block diagonal
invertible matrices), and the units `1 + e y (1 - e)` form the range `N` of
`IsIdempotentElem.radicalHom` (the unipotent radical of the parabolic subgroup attached to `e`).
The centralizer normalises `N`, and for `h` in the centralizer and `u ∈ N` the diagonal blocks
`e (h u) e + (1 - e) (h u) (1 - e)` recover `h`. So if `h u` has entries in a subring containing
`e`, so has `h`.

For matrices over a field `F` with a subring `O` that is a valuation pair
(`Subring.IsValuationPair`, for instance a valuation subring), write `K` for `GL_n(O)` (the range of
`Matrix.GeneralLinearGroup.map O.subtype`) and `p_T = diagonal (T.indicator 1)` for the coordinate
projector of a set `T` of coordinates. The **Iwasawa decomposition** says that every idempotent of
the rank of `p_T` is `g p_T g⁻¹` for some `g ∈ K N` (`Subring.IsValuationPair.exists_semiconjBy`),
and that every invertible matrix lies in `K N H`, with `H` the centralizer of `p_T`
(`Subring.IsValuationPair.exists_mul_mem_mul_range_radicalHom`). The proof diagonalises the
idempotent on both sides over `O` and conjugates it by an element of `N`.

## Main definitions

* `TauCeti.unitsCentralizer A e`: the units commuting with `e`.

## Main results

* `IsIdempotentElem.unitsCentralizer_le_normalizer`: the centralizer of `e` normalises the range of
  `radicalHom`.
* `IsIdempotentElem.mem_range_map_subtype_of_mul_mem`: for `h` commuting with `e` and `u ∈ N`, if
  `h u` lies in `GL_n(O)` then so does `h`.
* `IsIdempotentElem.mul_mem_mul_range_radicalHom_iff`: for `g ∈ K N` and `h` commuting with `e`,
  `g h ∈ K N` exactly when `h ∈ K`.
* `IsIdempotentElem.radicalHom_sub_eq_idempotentConjUnit` and
  `IsIdempotentElem.semiconjBy_radicalHom_sub`: if the idempotents `e` and `f` have the same image
  (`e f = f`, `f e = e`), then the unit `1 + e - f` of `TauCeti.idempotentConjUnit` lies in `N`
  and conjugates `e` to `f`.
* `IsIdempotentElem.isConj_mul_self_of_mem_range_radicalHom`: if `2` is invertible, every element
  of `N` is conjugate to its square.
* `TauCeti.rank_eq_of_mul_eq_of_mul_eq`: matrices `p`, `q` with `p q = q` and `q p = p` have the
  same rank.
* `TauCeti.exists_permutationGL_inv_mul_diagonal_indicator_mul`: coordinate projectors of equal
  rank are conjugate by a permutation matrix.
* `Subring.IsValuationPair.exists_semiconjBy` and
  `Subring.IsValuationPair.exists_mul_mem_mul_range_radicalHom`: the Iwasawa decomposition.

## References

* The statements follow `New.blockDiagonalGroup`, `New.conj_mem_range_radicalHom`,
  `New.mem_intGL_of_mul_radical`, `New.mul_mem_iwasawaSet_iff`, `New.semiconjBy_radicalHom_sub`,
  `New.isConj_mul_self_of_mem_range_radicalHom`, `New.exists_mem_iwasawaSet_semiconjBy` and
  `New.exists_mul_mem_iwasawaSet` in `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of the
  community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
  descended from grh-lean, https://github.com/lsernau/grh-lean). Here the unipotent conjugator is
  Tau Ceti's `TauCeti.idempotentConjUnit`, and the integral conjugator comes from a two-sided
  diagonalisation and a permutation of coordinates instead of column spaces.
-/

public section

open Matrix Multiplicative

open scoped Pointwise

namespace TauCeti

variable {A : Type*} [Ring A]

variable (A) in
/-- The units of `A` commuting with `e`. For an idempotent `e` these are the units keeping the
decomposition along `e` and `1 - e`; for the coordinate projector `diagonal (T.indicator 1)` they
are the block diagonal invertible matrices. -/
def unitsCentralizer (e : A) : Subgroup Aˣ where
  carrier := {u | Commute (u : A) e}
  one_mem' := Commute.one_left e
  mul_mem' ha hb := Commute.mul_left ha hb
  inv_mem' ha := Commute.units_inv_left ha

/-- A unit lies in `unitsCentralizer A e` exactly when it commutes with `e`. -/
@[simp]
theorem mem_unitsCentralizer {e : A} {u : Aˣ} :
    u ∈ unitsCentralizer A e ↔ Commute (u : A) e :=
  Iff.rfl

end TauCeti

open TauCeti

namespace IsIdempotentElem

section Ring

variable {A : Type*} [Ring A] {e : A}

/-- An element commuting with `e` satisfies `e * (g * e) = g * e`. -/
theorem mul_mul_eq_mul_of_commute (he : IsIdempotentElem e) {g : A} (hg : Commute g e) :
    e * (g * e) = g * e := by
  rw [← mul_assoc, ← hg.eq, mul_assoc, he.eq]

/-- **The centralizer normalises the radical.** The units commuting with the idempotent `e`
normalise the range of `he.radicalHom`. -/
theorem unitsCentralizer_le_normalizer (he : IsIdempotentElem e) :
    unitsCentralizer A e ≤ Subgroup.normalizer (he.radicalHom.range : Set Aˣ) := by
  have h_conj {h u : Aˣ} (hh : h ∈ unitsCentralizer A e) (hu : u ∈ he.radicalHom.range) :
      h * u * h⁻¹ ∈ he.radicalHom.range := by
    rw [he.mem_range_radicalHom_iff (k := ℕ)] at hu ⊢
    have h_eq : ((h * u * h⁻¹ : Aˣ) : A) - 1 = h * ((u : A) - 1) * (h⁻¹ : Aˣ) := by
      simp [mul_sub, sub_mul]
    rw [h_eq]
    exact mul_mem_upperBlocks_right (he.mul_mul_eq_mul_of_commute (inv_mem hh))
      (mul_mem_upperBlocks_left (he.mul_mul_eq_mul_of_commute hh) hu)
  refine fun h hh ↦ Subgroup.mem_normalizer_iff.2 fun u ↦ ⟨h_conj hh, fun hu ↦ ?_⟩
  simpa [mul_assoc] using h_conj (inv_mem hh) hu

/-- For `h` commuting with the idempotent `e` and `u` in the range of `he.radicalHom`, the two
diagonal blocks of `h u` add up to `h`. -/
theorem mul_mul_add_mul_mul_of_mem_range (he : IsIdempotentElem e) {h u : Aˣ}
    (hh : h ∈ unitsCentralizer A e) (hu : u ∈ he.radicalHom.range) :
    e * ((h * u : Aˣ) : A) * e + (1 - e) * ((h * u : Aˣ) : A) * (1 - e) = h := by
  obtain ⟨h_left, h_right⟩ := mem_upperBlocks_iff.mp ((he.mem_range_radicalHom_iff (k := ℕ)).1 hu)
  have h_comm : (h : A) * e = e * h := hh.eq
  have h_fix : (u : A) * e = e := by linear_combination (norm := noncomm_ring) h_right
  have h_first : e * ((h : A) * u) * e = h * e := by
    rw [mul_assoc, mul_assoc, h_fix, h_comm, ← mul_assoc, he.eq]
  have h_second : (1 - e) * ((h : A) * u) = h * (1 - e) := by
    linear_combination (norm := noncomm_ring) h_comm * (u : A) - (h : A) * h_left
  rw [Units.val_mul, h_first, h_second, mul_assoc, he.one_sub.eq, ← mul_add, add_sub_cancel,
    mul_one]

/-- Let `S` be a subring containing the idempotent `e`, `h` a unit commuting with `e` and `u` in the
range of `he.radicalHom`. If `h u` lies in `S`, so does `h`. -/
theorem val_mem_of_mul_mem (he : IsIdempotentElem e) {S : Subring A} (heS : e ∈ S) {h u : Aˣ}
    (hh : h ∈ unitsCentralizer A e) (hu : u ∈ he.radicalHom.range)
    (hhu : ((h * u : Aˣ) : A) ∈ S) : (h : A) ∈ S := by
  have h_compl : 1 - e ∈ S := sub_mem (one_mem S) heS
  rw [← he.mul_mul_add_mul_mul_of_mem_range hh hu]
  apply_rules [add_mem, mul_mem]

/-- **Integrality of the block diagonal factor.** Let `ε` be an idempotent matrix with entries in
the subring `O`, `h` an invertible matrix commuting with `ε` and `u` in the range of
`hε.radicalHom`. If `h u` lies in `GL_n(O)`, so does `h`. -/
theorem mem_range_map_subtype_of_mul_mem {k n : Type*} [CommRing k] [Fintype n] [DecidableEq n]
    {O : Subring k} {ε : Matrix n n k} (hε : IsIdempotentElem ε) (hεO : ε ∈ O.matrix)
    {h u : GL n k} (hh : h ∈ unitsCentralizer (Matrix n n k) ε) (hu : u ∈ hε.radicalHom.range)
    (hhu : h * u ∈ (GeneralLinearGroup.map O.subtype).range) :
    h ∈ (GeneralLinearGroup.map O.subtype).range := by
  have h_iff (g : GL n k) : g ∈ (GeneralLinearGroup.map O.subtype).range ↔
      (g : Matrix n n k) ∈ O.matrix ∧ ((g⁻¹ : GL n k) : Matrix n n k) ∈ O.matrix :=
    GeneralLinearGroup.mem_range_map_subtype_iff O
  -- `(h u)⁻¹ = h⁻¹ (h u⁻¹ h⁻¹)`, with `h u⁻¹ h⁻¹` again in the range of `radicalHom`.
  have hu' : h * u⁻¹ * h⁻¹ ∈ hε.radicalHom.range :=
    (Subgroup.mem_normalizer_iff.1 (hε.unitsCentralizer_le_normalizer hh) _).1 (inv_mem hu)
  have h_inv : (h * u)⁻¹ = h⁻¹ * (h * u⁻¹ * h⁻¹) := by group
  obtain ⟨h_val, h_val_inv⟩ := (h_iff _).1 hhu
  rw [h_inv] at h_val_inv
  exact (h_iff h).2 ⟨hε.val_mem_of_mul_mem hεO hh hu h_val,
    hε.val_mem_of_mul_mem hεO (inv_mem hh) hu' h_val_inv⟩

/-- Let `ε` be an idempotent matrix with entries in `O`, `K = GL_n(O)` and `N` the range of
`hε.radicalHom`. For `g ∈ K N` and `h` commuting with `ε`, the product `g h` lies in `K N` exactly
when `h` lies in `K`. -/
theorem mul_mem_mul_range_radicalHom_iff {k n : Type*} [CommRing k] [Fintype n] [DecidableEq n]
    {O : Subring k} {ε : Matrix n n k} (hε : IsIdempotentElem ε) (hεO : ε ∈ O.matrix)
    {g h : GL n k}
    (hg : g ∈ ((GeneralLinearGroup.map (n := n) O.subtype).range : Set (GL n k)) *
      (hε.radicalHom.range : Set (GL n k)))
    (hh : h ∈ unitsCentralizer (Matrix n n k) ε) :
    g * h ∈ ((GeneralLinearGroup.map (n := n) O.subtype).range : Set (GL n k)) *
        (hε.radicalHom.range : Set (GL n k)) ↔
      h ∈ (GeneralLinearGroup.map O.subtype).range := by
  obtain ⟨a, ha, u, hu, rfl⟩ := hg
  have hu_conj : h⁻¹ * u * h ∈ hε.radicalHom.range :=
    (Subgroup.mem_normalizer_iff''.1 (hε.unitsCentralizer_le_normalizer hh) _).1 hu
  refine ⟨?_, fun h_int ↦ ⟨a * h, mul_mem ha h_int, h⁻¹ * u * h, hu_conj, by group⟩⟩
  rintro ⟨a', ha', u', hu', h_eq⟩
  have h_quot : h * (h⁻¹ * u * h * u'⁻¹) = a⁻¹ * a' := by
    rw [eq_mul_inv_of_mul_eq h_eq]
    group
  refine hε.mem_range_map_subtype_of_mul_mem hεO hh (mul_mem hu_conj (inv_mem hu')) ?_
  rw [h_quot]
  exact mul_mem (inv_mem ha) ha'

/-- If the idempotents `e` and `f` have the same image (`e f = f` and `f e = e`), then
`he.radicalHom (ofAdd (e - f))` is the unit `1 + e - f` of `TauCeti.idempotentConjUnit`. -/
theorem radicalHom_sub_eq_idempotentConjUnit (he : IsIdempotentElem e) {f : A} (hef : e * f = f)
    (hfe : f * e = e) : he.radicalHom (ofAdd (e - f)) = idempotentConjUnit e f hef hfe := by
  have h_mem : e - f ∈ upperBlocks ℕ e :=
    mem_upperBlocks_iff.2 ⟨by rw [mul_sub, he.eq, hef], by rw [sub_mul, he.eq, hfe, sub_self]⟩
  ext
  rw [he.coe_radicalHom_of_mem h_mem, coe_idempotentConjUnit, add_sub_assoc]

/-- If the idempotents `e` and `f` have the same image (`e f = f` and `f e = e`), then the element
`he.radicalHom (ofAdd (e - f))` of the radical of `e` conjugates `e` to `f`. -/
theorem semiconjBy_radicalHom_sub (he : IsIdempotentElem e) {f : A} (hef : e * f = f)
    (hfe : f * e = e) : SemiconjBy (he.radicalHom (ofAdd (e - f)) : A) e f := by
  rw [SemiconjBy, he.radicalHom_sub_eq_idempotentConjUnit hef hfe, ← Units.mul_inv_eq_iff_eq_mul]
  exact idempotentConjUnit_mul_mul_inv e f hef hfe

/-- If `2` is invertible, every element `m` of the range of `he.radicalHom` is conjugate to `m * m`,
by the unit `1 + e`. -/
theorem isConj_mul_self_of_mem_range_radicalHom [Invertible (2 : A)] (he : IsIdempotentElem e)
    {m : Aˣ} (hm : m ∈ he.radicalHom.range) : IsConj m (m * m) := by
  set c : A := ⅟2
  have h_two : e * c = c * e := ((Commute.ofNat_left 2 e).invOf_left).eq.symm
  have h_half : c + c = 1 := by rw [← mul_two]; exact invOf_mul_self 2
  have h_idem : e * e = e := he.eq
  have h_mem : (m : A) - 1 ∈ upperBlocks ℕ e := (he.mem_range_radicalHom_iff (k := ℕ)).1 hm
  obtain ⟨h_left, h_right⟩ := mem_upperBlocks_iff.mp h_mem
  have h_sq : ((m : A) - 1) * ((m : A) - 1) = 0 := mul_eq_zero_of_mem_upperBlocks h_mem h_left
  -- `1 + e` has the inverse `1 - e / 2`, and with `m = 1 + z` both `(1 + e) m` and `m² (1 + e)`
  -- equal `1 + e + 2 z`.
  have h_inv : (1 + e) * (1 - c * e) = 1 := by
    linear_combination (norm := noncomm_ring) -(h_two * e) - c * h_idem - h_half * e
  have h_inv' : (1 - c * e) * (1 + e) = 1 := by
    linear_combination (norm := noncomm_ring) -(c * h_idem) - h_half * e
  have h_semiconj : (1 + e) * (m : A) = m * m * (1 + e) := by
    linear_combination (norm := noncomm_ring) h_left - h_sq - ((m : A) + 1) * h_right
  exact isConj_iff.2 ⟨⟨1 + e, 1 - c * e, h_inv, h_inv'⟩,
    mul_inv_eq_iff_eq_mul.2 (Units.ext h_semiconj)⟩

end Ring

end IsIdempotentElem

namespace Subring.IsValuationPair

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n] {O : Subring F}

omit [DecidableEq n] in
/-- Two square matrices `p` and `q` with `p q = q` and `q p = p` (for idempotents, the same image)
have the same rank. -/
theorem _root_.TauCeti.rank_eq_of_mul_eq_of_mul_eq {R : Type*} [CommRing R] [StrongRankCondition R]
    {p q : Matrix n n R} (hpq : p * q = q) (hqp : q * p = p) : p.rank = q.rank :=
  le_antisymm (by simpa only [hqp] using rank_mul_le_left q p)
    (by simpa only [hpq] using rank_mul_le_left p q)

/-- Two coordinate projectors of equal rank are conjugate by a permutation matrix:
`P⁻¹ (diagonal (s.indicator 1)) P = diagonal (T.indicator 1)` for some `P = permutationGL σ`. -/
theorem _root_.TauCeti.exists_permutationGL_inv_mul_diagonal_indicator_mul {s T : Set n}
    (h : (diagonal (s.indicator 1) : Matrix n n F).rank =
      (diagonal (T.indicator 1) : Matrix n n F).rank) :
    ∃ σ : Equiv.Perm n, (((permutationGL σ)⁻¹ : GL n F) : Matrix n n F) *
      diagonal (s.indicator 1) * ((permutationGL σ : GL n F) : Matrix n n F) =
        diagonal (T.indicator 1) := by
  classical
  have h_card : T.toFinset.card = s.toFinset.card := by
    simpa [rank_diagonal, Set.indicator_apply, Fintype.card_subtype] using h.symm
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h_card
  have h_mem (i : n) : σ i ∈ s ↔ i ∈ T := by
    rw [← Set.mem_toFinset, ← hσ, Finset.mem_map_equiv, Equiv.symm_apply_apply, Set.mem_toFinset]
  refine ⟨σ, ?_⟩
  -- Conjugation by the permutation matrix relabels the coordinates along `σ`.
  simp only [← map_inv, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix, Function.comp_id, Function.id_comp,
    Equiv.Perm.inv_def, Equiv.symm_symm, submatrix_diagonal_equiv]
  refine congrArg diagonal (funext fun i ↦ ?_)
  simp [Set.indicator_apply, h_mem]

/-- **Iwasawa decomposition, for idempotents.** Let `O` be a valuation pair in the field `F` (for
instance a valuation subring), `T` a set of coordinates with coordinate projector
`p_T = diagonal (T.indicator 1)`, and `e` an idempotent matrix of the same rank as `p_T`. Then
`e = g p_T g⁻¹` for some `g` in `GL_n(O) N`, with `N` the range of the `radicalHom` of `p_T`. -/
theorem exists_semiconjBy (hO : O.IsValuationPair) {e : Matrix n n F} (he : IsIdempotentElem e)
    {T : Set n} (hT : (diagonal (T.indicator 1) : Matrix n n F).rank = e.rank) :
    ∃ g ∈ ((GeneralLinearGroup.map (n := n) O.subtype).range : Set (GL n F)) *
        ((isIdempotentElem_diagonal_indicator_one (A := F) T).radicalHom.range : Set (GL n F)),
      SemiconjBy (g : Matrix n n F) (diagonal (T.indicator 1)) e := by
  classical
  have hp := isIdempotentElem_diagonal_indicator_one (A := F) T
  set p : Matrix n n F := diagonal (T.indicator 1)
  -- Diagonalise `e = a₁ d k₂` over `O`; then `e₁ = a₁⁻¹ e a₁ = d m` with `m = k₂ a₁` invertible.
  obtain ⟨k₁, k₂, d, hd⟩ := hO.exists_eq_mul_diagonal_mul e
  set a₁ : GL n F := GeneralLinearGroup.map O.subtype k₁
  set m : GL n F := GeneralLinearGroup.map O.subtype k₂ * a₁
  set e₁ : Matrix n n F := (a₁⁻¹ : GL n F) * e * a₁
  have he₁ : e₁ = diagonal d * m := by
    simp only [e₁, m, hd, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  have he₁_idem : IsIdempotentElem e₁ := by
    simp [IsIdempotentElem, e₁, mul_assoc, ← mul_assoc e, he.eq]
  -- `e₁` has the same image as the coordinate projector `q` onto the support `s` of `d`.
  set s : Set n := {i | d i ≠ 0}
  set q : Matrix n n F := diagonal (s.indicator 1)
  have hq_d : q * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [s, hi]
  have hd_q : diagonal d * diagonal d⁻¹ = q := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [s, hi]
  have he₁_d : e₁ * diagonal d = diagonal d := by
    have h_eq : diagonal d = e₁ * (m⁻¹ : GL n F) := by simp [he₁, mul_assoc]
    rw [h_eq, ← mul_assoc, he₁_idem.eq]
  have hq_e₁ : q * e₁ = e₁ := by rw [he₁, ← mul_assoc, hq_d]
  have he₁_q : e₁ * q = q := by rw [← hd_q, ← mul_assoc, he₁_d]
  -- Hence `q` has the rank of `e`, that is of `p_T`, and a permutation conjugates `q` to `p_T`.
  have h_rank : q.rank = p.rank := by
    rw [← rank_eq_of_mul_eq_of_mul_eq he₁_q hq_e₁, hT]
    simp only [e₁, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units a₁),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units a₁⁻¹)]
  obtain ⟨σ, hσ⟩ := exists_permutationGL_inv_mul_diagonal_indicator_mul h_rank
  set P : GL n F := permutationGL σ
  -- `hσ` restated with the local names `q` and `p` of the two coordinate projectors.
  have hPq : ((P⁻¹ : GL n F) : Matrix n n F) * q * P = p := hσ
  have hP : P ∈ (GeneralLinearGroup.map (n := n) O.subtype).range :=
    ⟨permutationGL σ, map_permutationGL _ σ⟩
  -- `e₂ = P⁻¹ e₁ P` has the image of `p_T`, so the radical of `p_T` conjugates `p_T` to `e₂`.
  set e₂ : Matrix n n F := (P⁻¹ : GL n F) * e₁ * P
  have hp_e₂ : p * e₂ = e₂ := by simp [← hPq, e₂, mul_assoc, ← mul_assoc q, hq_e₁]
  have he₂_p : e₂ * p = p := by simp [← hPq, e₂, mul_assoc, ← mul_assoc e₁, he₁_q]
  refine ⟨a₁ * P * hp.radicalHom (ofAdd (p - e₂)),
    Set.mul_mem_mul (mul_mem ⟨k₁, rfl⟩ hP) ⟨_, rfl⟩, ?_⟩
  have h_conj : SemiconjBy ((a₁ * P : GL n F) : Matrix n n F) e₂ e := by
    simp [SemiconjBy, e₂, e₁, mul_assoc]
  rw [Units.val_mul]
  exact h_conj.mul_left (hp.semiconjBy_radicalHom_sub hp_e₂ he₂_p)

/-- **Iwasawa decomposition.** Let `O` be a valuation pair in the field `F` (for instance a
valuation subring) and `T` a set of coordinates with coordinate projector `p_T`. Every invertible
matrix `g` has `g h ∈ GL_n(O) N` for some `h` commuting with `p_T`, where `N` is the range of the
`radicalHom` of `p_T`: that is, `GL_n(F) = GL_n(O) N H` with `H` the centralizer of `p_T`. -/
theorem exists_mul_mem_mul_range_radicalHom (hO : O.IsValuationPair) (T : Set n) (g : GL n F) :
    ∃ h ∈ unitsCentralizer (Matrix n n F) (diagonal (T.indicator 1)),
      g * h ∈ ((GeneralLinearGroup.map (n := n) O.subtype).range : Set (GL n F)) *
        ((isIdempotentElem_diagonal_indicator_one (A := F) T).radicalHom.range : Set (GL n F)) := by
  have hp := isIdempotentElem_diagonal_indicator_one (A := F) T
  set e : Matrix n n F :=
    (g : Matrix n n F) * diagonal (T.indicator 1) * ((g⁻¹ : GL n F) : Matrix n n F)
  have he : IsIdempotentElem e := by
    simp [IsIdempotentElem, e, mul_assoc, ← mul_assoc (diagonal (T.indicator 1)), hp.eq]
  have h_rank : (diagonal (T.indicator 1) : Matrix n n F).rank = e.rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units g⁻¹),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units g)]
  obtain ⟨u, hu, hu_semiconj⟩ := hO.exists_semiconjBy he h_rank
  have hg : SemiconjBy ((g⁻¹ : GL n F) : Matrix n n F) e (diagonal (T.indicator 1)) := by
    simp [SemiconjBy, e, mul_assoc]
  exact ⟨g⁻¹ * u, hg.mul_left hu_semiconj, by simpa using hu⟩

end Subring.IsValuationPair
