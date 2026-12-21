/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Group.Submonoid.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Indicator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# The Iwasawa decomposition along an idempotent

Let `ε` be an idempotent matrix over a commutative ring `k`, and `N` the range of
`IsIdempotentElem.radicalHom` (for a full matrix algebra over a field, the unipotent radical of the
parabolic subgroup stabilising the image of `ε`). For a subring `O` of `k` containing the entries
of `ε`, write `K` for `GL_n(O)` (the range of `Matrix.GeneralLinearGroup.map O.subtype`). If `h`
commutes with `ε` and `u ∈ N`, then `h u ∈ K` forces `h ∈ K`; so for `g ∈ K N` the product `g h`
lies in `K N` exactly when `h ∈ K`.

For matrices over a field `F` with a subring `O` that is a valuation pair
(`Subring.IsValuationPair`, for instance a valuation subring), let `p_T = diagonal (T.indicator 1)`
be the coordinate projector of a set `T` of coordinates. The **Iwasawa decomposition** says that
every idempotent of the rank of `p_T` is `g p_T g⁻¹` for some `g ∈ K N`
(`Subring.IsValuationPair.exists_mem_mul_range_radicalHom_semiconjBy`), and that every invertible
matrix lies in `K N H`, with `H = (Submonoid.centralizer {p_T}).units` the centralizer of `p_T`
(`Subring.IsValuationPair.exists_mul_mem_mul_range_radicalHom`). The proof diagonalises the
idempotent on both sides over `O`, permutes the coordinates
(`TauCeti.exists_permutationGL_inv_mul_diagonal_indicator_mul`) and conjugates it by an element of
`N` (`IsIdempotentElem.semiconjBy_radicalHom_sub`).

## Main results

* `IsIdempotentElem.mem_range_map_subtype_of_mul_mem`: for an idempotent `ε` with entries in `O`,
  `h` commuting with `ε` and `u ∈ N`, if `h u` lies in `GL_n(O)` then so does `h`.
* `IsIdempotentElem.mul_mem_mul_range_radicalHom_iff`: for an idempotent `ε` with entries in `O`,
  `g ∈ K N` and `h` commuting with `ε`, `g h ∈ K N` exactly when `h ∈ K`.
* `Subring.IsValuationPair.exists_mem_mul_range_radicalHom_semiconjBy` and
  `Subring.IsValuationPair.exists_mul_mem_mul_range_radicalHom`: the Iwasawa decomposition.

## References

* The statements follow `New.mem_intGL_of_mul_radical`, `New.mul_mem_iwasawaSet_iff`,
  `New.exists_mem_iwasawaSet_semiconjBy` and `New.exists_mul_mem_iwasawaSet` in
  `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of the community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
  descended from grh-lean, https://github.com/lsernau/grh-lean). Here the integral conjugator comes
  from a two-sided diagonalisation and a permutation of coordinates instead of column spaces.
-/

public section

open Matrix Multiplicative

open scoped Pointwise

open TauCeti

namespace IsIdempotentElem

/-- **Integrality of the block diagonal factor.** Let `ε` be an idempotent matrix with entries in
the subring `O`, `h` an invertible matrix commuting with `ε` and `u` in the range of
`hε.radicalHom`. If `h u` lies in `GL_n(O)`, so does `h`. -/
theorem mem_range_map_subtype_of_mul_mem {k n : Type*} [CommRing k] [Fintype n] [DecidableEq n]
    {O : Subring k} {ε : Matrix n n k} (hε : IsIdempotentElem ε) (hεO : ε ∈ O.matrix)
    {h u : GL n k} (hh : h ∈ (Submonoid.centralizer {ε}).units) (hu : u ∈ hε.radicalHom.range)
    (hhu : h * u ∈ (GeneralLinearGroup.map O.subtype).range) :
    h ∈ (GeneralLinearGroup.map O.subtype).range := by
  have h_iff (g : GL n k) : g ∈ (GeneralLinearGroup.map O.subtype).range ↔
      (g : Matrix n n k) ∈ O.matrix ∧ ((g⁻¹ : GL n k) : Matrix n n k) ∈ O.matrix :=
    GeneralLinearGroup.mem_range_map_subtype_iff O
  -- `(h u)⁻¹ = h⁻¹ (h u⁻¹ h⁻¹)`, with `h u⁻¹ h⁻¹` again in the range of `radicalHom`.
  have hu' : h * u⁻¹ * h⁻¹ ∈ hε.radicalHom.range :=
    (Subgroup.mem_normalizer_iff.1 (hε.units_centralizer_le_normalizer hh) _).1 (inv_mem hu)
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
    (hh : h ∈ (Submonoid.centralizer {ε}).units) :
    g * h ∈ ((GeneralLinearGroup.map (n := n) O.subtype).range : Set (GL n k)) *
        (hε.radicalHom.range : Set (GL n k)) ↔
      h ∈ (GeneralLinearGroup.map O.subtype).range := by
  obtain ⟨a, ha, u, hu, rfl⟩ := hg
  have hu_conj : h⁻¹ * u * h ∈ hε.radicalHom.range :=
    (Subgroup.mem_normalizer_iff''.1 (hε.units_centralizer_le_normalizer hh) _).1 hu
  refine ⟨?_, fun h_int ↦ ⟨a * h, mul_mem ha h_int, h⁻¹ * u * h, hu_conj, by group⟩⟩
  rintro ⟨a', ha', u', hu', h_eq⟩
  have h_quot : h * (h⁻¹ * u * h * u'⁻¹) = a⁻¹ * a' := by
    rw [eq_mul_inv_of_mul_eq h_eq]
    group
  refine hε.mem_range_map_subtype_of_mul_mem hεO hh (mul_mem hu_conj (inv_mem hu')) ?_
  rw [h_quot]
  exact mul_mem (inv_mem ha) ha'

end IsIdempotentElem

namespace Subring.IsValuationPair

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n] {O : Subring F}

/-- **Iwasawa decomposition, for idempotents.** Let `O` be a valuation pair in the field `F` (for
instance a valuation subring), `T` a set of coordinates with coordinate projector
`p_T = diagonal (T.indicator 1)`, and `e` an idempotent matrix of the same rank as `p_T`. Then
`e = g p_T g⁻¹` for some `g` in `GL_n(O) N`, with `N` the range of the `radicalHom` of `p_T`. -/
theorem exists_mem_mul_range_radicalHom_semiconjBy (hO : O.IsValuationPair)
    {e : Matrix n n F} (he : IsIdempotentElem e) {T : Set n}
    (hT : (diagonal (T.indicator 1) : Matrix n n F).rank = e.rank) :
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
  obtain ⟨σ, hσ⟩ := exists_permutationGL_inv_mul_diagonal_indicator_mul (k := F) (s := s) (T := T)
    (by simpa [q, p, rank_diagonal, Set.indicator_apply, Nat.card_eq_fintype_card] using h_rank)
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
    ∃ h ∈ (Submonoid.centralizer {diagonal (T.indicator 1)}).units,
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
  obtain ⟨u, hu, hu_semiconj⟩ := hO.exists_mem_mul_range_radicalHom_semiconjBy he h_rank
  have hg : SemiconjBy ((g⁻¹ : GL n F) : Matrix n n F) e (diagonal (T.indicator 1)) := by
    simp [SemiconjBy, e, mul_assoc]
  exact ⟨g⁻¹ * u, Submonoid.mem_units_centralizer_singleton_iff.2 (hg.mul_left hu_semiconj),
    by simpa using hu⟩

end Subring.IsValuationPair
