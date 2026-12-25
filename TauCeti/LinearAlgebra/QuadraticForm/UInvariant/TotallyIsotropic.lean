/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Orthogonal.Quotient
public import TauCeti.LinearAlgebra.QuadraticForm.UInvariant
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Totally isotropic subspaces from the `u`-invariant

Let `Q` be a quadratic form on a vector space `V` over a field `K`, of any characteristic and
possibly degenerate. Every form of dimension greater than `u(K)` is isotropic, and splitting off
isotropic lines one at a time produces a totally isotropic subspace `W` with
`dim V ≤ u(K) + 2 dim W`. So `V` has a totally isotropic subspace of dimension `k + 1` as soon as
`dim V > u(K) + 2k`.

Over a finite field `u(K) = 2`, so a quadratic space of dimension greater than `2k` has a totally
isotropic subspace of dimension `k`, and dimension `2k` suffices if the polar form is degenerate. In
particular every quadratic space of dimension at least five
over a finite field has a totally isotropic plane.

## Main results

* `QuadraticForm.exists_isTotallyIsotropic_finrank_le_uInvariant_add_two_mul_finrank`: there is a
  totally isotropic `W` with `dim V ≤ u(K) + 2 dim W`.
* `QuadraticForm.exists_isTotallyIsotropic_finrank_eq_add_one_of_uInvariant_le`: if `u(K) ≤ u`
  and `u + 2k < dim V`, there is a totally isotropic subspace of dimension `k + 1`. The dimension
  of `V` may be infinite.
* `QuadraticForm.exists_isTotallyIsotropic_finrank_eq_of_finite`: over a finite field, if
  `2k < dim V`, there is a totally isotropic subspace of dimension `k`.
* `QuadraticForm.exists_isTotallyIsotropic_finrank_eq_of_finite_of_not_nondegenerate`: over a finite
  field, `2k ≤ dim V` suffices when the polar form is degenerate.

## Implementation notes

The first result is proved by induction on the dimension. If `dim V > u(K)`, there is a nonzero
`v` with `Q v = 0`. The form descends to `Xᗮ / X` for the line `X` spanned by `v`
(`QuadraticMap.orthogonalQuotientForm`), a space of dimension at least `dim V - 2`, and a totally
isotropic subspace of the quotient pulls back to one of dimension one more.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter XI, §6.
-/

public section

open Module TauCeti

namespace QuadraticForm

open _root_.QuadraticMap

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Every quadratic space `V` over a field `K` has a totally isotropic subspace `W` with
`dim V ≤ u(K) + 2 dim W`. The form may be degenerate and the characteristic is arbitrary. If `V`
is infinite-dimensional, `Module.finrank K V = 0` and the inequality holds trivially. -/
theorem exists_isTotallyIsotropic_finrank_le_uInvariant_add_two_mul_finrank
    (Q : QuadraticForm K V) :
    ∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧
      (finrank K V : ℕ∞) ≤ uInvariant K + 2 * finrank K W := by
  induction hn : finrank K V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  subst hn
  by_cases hu : (finrank K V : ℕ∞) ≤ uInvariant K
  · exact ⟨⊥, isTotallyIsotropic_bot, by simpa using hu⟩
  have hpos : 0 < finrank K V := Nat.pos_of_ne_zero fun h ↦ hu (by simp [h])
  have := Module.finite_of_finrank_pos hpos
  obtain ⟨v, hv, hv0⟩ : ∃ v, Q v = 0 ∧ v ≠ 0 := by
    simpa [Anisotropic] using Q.not_anisotropic_of_uInvariant_lt_finrank (not_le.mp hu)
  have hX : Q.IsTotallyIsotropic (K ∙ v) := isTotallyIsotropic_span_singleton_iff.mpr hv
  have hX1 : finrank K (K ∙ v) = 1 := finrank_span_singleton hv0
  have hdim :=
    LinearMap.finrank_symplecticNormal_add_finrank_inf_add_finrank_eq_finrank_add_finrank_inf_ker
      Q.polarBilin (K ∙ v)
  have hker : finrank K ↥((K ∙ v) ⊓ Q.polarBilin.ker) ≤ finrank K (K ∙ v) :=
    Submodule.finrank_mono inf_le_left
  have hXD : K ∙ v ≤ (K ∙ v).orthogonalBilin Q.polarBilin := hX.le_orthogonal_polarBilin
  rw [inf_eq_left.mpr hXD, hX1] at hdim
  obtain ⟨U, hU, hUle⟩ := ih _ (by omega) (Q.orthogonalQuotientForm (K ∙ v) hX) rfl
  refine ⟨_, isTotallyIsotropic_map_comap_orthogonalQuotient hU, ?_⟩
  rw [LinearMap.finrank_map_comap_symplecticNormal hXD U, hX1]
  calc (finrank K V : ℕ∞)
      ≤ finrank K (Q.polarBilin.SymplecticNormal (K ∙ v)) + 2 := by exact_mod_cast by omega
    _ ≤ uInvariant K + 2 * finrank K U + 2 := by gcongr
    _ = uInvariant K + 2 * (finrank K U + 1 : ℕ) := by push_cast; ring

/-- If `u(K) ≤ u` and `u + 2k < dim V`, the quadratic space `V` has a totally isotropic subspace
of dimension `k + 1`. The dimension of `V` may be an infinite cardinal. -/
theorem exists_isTotallyIsotropic_finrank_eq_add_one_of_uInvariant_le (Q : QuadraticForm K V)
    {u k : ℕ} (hu : uInvariant K ≤ u) (h : ((u + 2 * k : ℕ) : Cardinal) < Module.rank K V) :
    ∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ finrank K W = k + 1 := by
  obtain ⟨N, -, hN⟩ := Submodule.exists_le_rank_eq (M := (⊤ : Submodule K V))
    (k := u + 2 * k + 1)
    (by rw [rank_top, Nat.cast_add_one]; exact Cardinal.natCast_add_one_le_iff.mpr h)
  obtain ⟨W, hW, hle⟩ :=
    exists_isTotallyIsotropic_finrank_le_uInvariant_add_two_mul_finrank (Q.restrict N)
  rw [finrank_eq_of_rank_eq hN] at hle
  have hk : k + 1 ≤ finrank K W := by
    have : u + 2 * k + 1 ≤ u + 2 * finrank K W := by
      exact_mod_cast (hle.trans (by gcongr) : ((u + 2 * k + 1 : ℕ) : ℕ∞) ≤ u + 2 * finrank K W)
    omega
  have := Module.finite_of_finrank_pos (Nat.succ_pos k |>.trans_le hk)
  obtain ⟨T, hTW, hT⟩ := Submodule.exists_le_rank_eq (M := W) (k := k + 1)
    (by rw [← finrank_eq_rank]; exact_mod_cast hk)
  exact ⟨T.map N.subtype, isTotallyIsotropic_restrict_iff.mp (hW.mono hTW), by
    rw [Submodule.finrank_map_subtype_eq, finrank_eq_of_rank_eq hT]⟩

/-- Over a finite field, of any characteristic, a quadratic space of dimension greater than `2k`
has a totally isotropic subspace of dimension `k`. The form may be degenerate. -/
theorem exists_isTotallyIsotropic_finrank_eq_of_finite [Finite K] (Q : QuadraticForm K V) {k : ℕ}
    (h : ((2 * k : ℕ) : Cardinal) < Module.rank K V) :
    ∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ finrank K W = k := by
  cases k with
  | zero => exact ⟨⊥, isTotallyIsotropic_bot, finrank_bot K V⟩
  | succ k =>
    exact Q.exists_isTotallyIsotropic_finrank_eq_add_one_of_uInvariant_le
      (uInvariant_of_finite K).le (by rwa [show 2 + 2 * k = 2 * (k + 1) by ring])

/-- Over a finite field, of any characteristic, a quadratic space of dimension at least `2k` whose
polar form is degenerate has a totally isotropic subspace of dimension `k`. For nondegenerate polar
forms the inequality has to be strict, as in
`QuadraticForm.exists_isTotallyIsotropic_finrank_eq_of_finite`. -/
theorem exists_isTotallyIsotropic_finrank_eq_of_finite_of_not_nondegenerate [Finite K]
    {Q : QuadraticForm K V} (hQ : ¬Q.polarBilin.Nondegenerate) {k : ℕ}
    (h : ((2 * k : ℕ) : Cardinal) ≤ Module.rank K V) :
    ∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ finrank K W = k := by
  rcases h.lt_or_eq with h | h
  · exact Q.exists_isTotallyIsotropic_finrank_eq_of_finite h
  obtain _ | k := k
  · exact ⟨⊥, isTotallyIsotropic_bot, finrank_bot K V⟩
  have hV : finrank K V = 2 * (k + 1) := finrank_eq_of_rank_eq h.symm
  have := Module.finite_of_finrank_pos (by omega : 0 < finrank K V)
  -- On a complement `H` of a line `K ∙ r` of the radical, the strict inequality holds for `k`.
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ LinearMap.ker Q.polarBilin, r ≠ 0 :=
    (Submodule.ne_bot_iff _).1 (mt LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.2 hQ)
  have hr' (y : V) : polar Q y r = 0 :=
    (polar_comm Q y r).trans (LinearMap.congr_fun (LinearMap.mem_ker.1 hr) y)
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (K ∙ r)
  have hH1 := Submodule.finrank_add_eq_of_isCompl hH
  rw [finrank_span_singleton hr0] at hH1
  obtain ⟨T, hT, hTk⟩ := exists_isTotallyIsotropic_finrank_eq_of_finite (Q.restrict H) (k := k)
    (by rw [← finrank_eq_rank]; exact_mod_cast (by omega : 2 * k < finrank K H))
  rw [isTotallyIsotropic_restrict_iff] at hT
  rw [← Submodule.finrank_map_subtype_eq] at hTk
  set W := T.map H.subtype
  have hrW : r ∉ W := fun h ↦ hr0 <| Submodule.disjoint_def.1 hH.disjoint r
    (Submodule.mem_span_singleton_self r) (Submodule.map_subtype_le H T h)
  suffices ∃ x ∉ W, (∀ w ∈ W, polar Q w x = 0) ∧ Q x = 0 by
    obtain ⟨x, hxW, hx, hx0⟩ := this
    exact ⟨_, hT.sup_span_singleton hx hx0, by rw [Submodule.finrank_sup_span_singleton hxW, hTk]⟩
  by_cases hQr : Q r = 0
  · exact ⟨r, hrW, fun w _ ↦ hr' w, hQr⟩
  -- Otherwise `K` has characteristic two, and a multiple of `r` makes `y ∈ Wᗮ` isotropic.
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero <|
    (mul_eq_zero.1 (by simpa [polar_self] using hr' r)).resolve_right hQr
  have hP := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Q.polarBilin) W
  obtain ⟨y, hyP, hy⟩ : ∃ y ∈ LinearMap.BilinForm.orthogonal Q.polarBilin W, y ∉ W ⊔ K ∙ r :=
    not_le_iff_exists_mem_notMem.1 fun h ↦ by
      have h1 := Submodule.finrank_mono h
      rw [Submodule.finrank_sup_span_singleton hrW] at h1
      omega
  obtain ⟨a, ha⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) (Q y / Q r)
  refine ⟨y + a • r, fun h ↦ hy ?_, fun w hw ↦ ?_, ?_⟩
  · simpa using sub_mem (Submodule.mem_sup_left (T := K ∙ r) h)
      (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self r)))
  · rw [polar_add_right, polar_smul_right, hr', smul_zero, add_zero]
    exact hyP w hw
  · rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right, hr', ← ha, smul_eq_mul,
      div_mul_cancel₀ _ hQr, smul_zero, add_zero, CharTwo.add_self_eq_zero]

end QuadraticForm
