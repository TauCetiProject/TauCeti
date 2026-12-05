/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal
import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Swap
import TauCeti.Data.Fin.Basic
import TauCeti.Logic.Equiv.Basic

/-!
# The invariant form of a seminormal representation

Let `K` be a field, `q : Kˣ` and `Q = q ^ 2`, and let `μ` be a Young diagram with `n` cells. On the
functions on the standard tableaux of shape `μ`, which carry the seminormal representation
`TauCeti.TypeAHeckeAlgebra.seminormalRep` of `H_n(q)`, this file constructs the bilinear form for
which the generators `T_i` act self-adjointly. It is diagonal in the tableau basis `v_U`:

`⟨v_U, v_V⟩ = δ_(U, V) γ_U`, `γ_U = ∏ Q [e + 1]_Q [e - 1]_Q / [e]_Q ^ 2`,

the product running over the pairs of labels `j < k` of `U` with `e = content j - content k ≥ 2`,
that is, with `k` at least two diagonals below `j`. Each factor is the off-diagonal coefficient
`TauCeti.TypeAHeckeAlgebra.seminormalOffDiag Q e` of the seminormal form. At `Q = 1` the factors
are `1 - 1 / e ^ 2`.

Exchanging the labels `k` and `k + 1` of `U`, at axial distance `d`, changes only the pair
`k, k + 1` among these pairs, which gives `γ_(s_k U) E(-d) = γ_U E(d)` with
`E = seminormalOffDiag Q` (`TauCeti.TypeAHeckeAlgebra.seminormalGamma_swap_mul`). This is
exactly the condition for `T_k` to be self-adjoint on the two-dimensional block spanned by `v_U`
and `v_(s_k U)`.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.seminormalGamma`: the weight `γ_U` of a standard tableau.
* `TauCeti.TypeAHeckeAlgebra.seminormalForm`: the diagonal form with these weights.

## Main results

* `TauCeti.TypeAHeckeAlgebra.isAdjointPair_reverse_of_forall_isSelfAdjoint_T`: for any
  representation of `H_n(q)` and any bilinear form for which the generators act self-adjointly,
  every element and its image under the reversal anti-involution `T_w ↦ T_(w⁻¹)` act as an adjoint
  pair.
* `TauCeti.TypeAHeckeAlgebra.isSelfAdjoint_seminormalForm_seminormalRep_T` and
  `TauCeti.TypeAHeckeAlgebra.isAdjointPair_seminormalForm_seminormalRep_reverse`: the seminormal
  form is invariant.
* `TauCeti.TypeAHeckeAlgebra.forall_isSelfAdjoint_seminormalRep_T_iff`: under the
  split-semisimplicity criterion `[d]_Q ≠ 0` for `0 < d ≤ n`, the invariant forms are exactly the
  scalar multiples of the seminormal form.
* `TauCeti.TypeAHeckeAlgebra.seminormalForm_nondegenerate`: under the same criterion the seminormal
  form is nondegenerate; its Gram determinant in the tableau basis is `∏_U γ_U`
  (`TauCeti.TypeAHeckeAlgebra.det_toMatrix'_seminormalForm`).
* `TauCeti.TypeAHeckeAlgebra.seminormalForm_self_pos`: over an ordered field with `Q > 0` the
  weights are positive and the form is positive definite, so that the seminormal representations
  at a real parameter are unitary, with the generators self-adjoint.

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra 152 (1992), 492–513, for the seminormal form and its weights.
* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*, J. Reine Angew. Math.
  619 (2008), 141–173, Section 3, for the weights `γ` and the Gram determinant.
* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383, for the
  unitarity of the tableau representations at real parameters.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau Matrix

/-! ### Forms for which the generators are self-adjoint -/

section Representation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ} {n : ℕ}
  {ρ : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R M} {B : LinearMap.BilinForm R M}

/-- If the generators of `H_n(q)` act self-adjointly for a bilinear form `B`, then every element `x`
and its reversal `x*`, with `T_w* = T_(w⁻¹)`, act as an adjoint pair:
`B (x • u) v = B u (x* • v)`. -/
theorem isAdjointPair_reverse_of_forall_isSelfAdjoint_T (hB : ∀ i, B.IsSelfAdjoint (ρ (T q i)))
    (x : TypeAHeckeAlgebra R q n) : LinearMap.IsAdjointPair B B (ρ x) (ρ (reverse q x)) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [reverse_T]
    exact hB i
  | algebraMap r =>
    rw [reverse_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact LinearMap.isAdjointPair_one.smul r
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add]
    exact hx.add hy
  | mul x y _ _ hx hy =>
    rw [reverse_mul, map_mul, map_mul]
    exact hx.mul hy

/-- If the generators of `H_n(q)` act self-adjointly for a bilinear form, so do the additive
Jucys–Murphy elements. -/
theorem isSelfAdjoint_additiveJucysMurphy_of_forall_isSelfAdjoint_T
    (hB : ∀ i, B.IsSelfAdjoint (ρ (T q i))) (i : Fin n) :
    B.IsSelfAdjoint (ρ (additiveJucysMurphy q i)) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    have : NeZero n := ⟨by omega⟩
    rw [show (⟨0, hk⟩ : Fin n) = 0 from rfl, additiveJucysMurphy_zero, map_zero]
    exact LinearMap.isAdjointPair_zero
  | succ k ih =>
    have hT := hB ⟨k, by omega⟩
    have h := ((hT.mul (ih (by omega))).mul hT).add (hT.smul (↑q⁻¹ : R))
    rw [← mul_assoc] at h
    rw [additiveJucysMurphy_succ, map_add, map_mul, map_mul, map_smul]
    exact h

end Representation

variable {K : Type*} [Field K] {μ : YoungDiagram}

/-! ### The weights -/

section Weight

variable (Q : K)

/-- The weight `γ_U` of a standard tableau `U` in the seminormal form: the product, over the pairs
of labels `j < k` whose contents differ by `e = content j - content k > 1`, of the off-diagonal
coefficient `seminormalOffDiag Q e = Q [e + 1]_Q [e - 1]_Q / [e]_Q ^ 2`. -/
noncomputable def seminormalGamma (U : StandardYoungTableau μ) : K :=
  ∏ p : Fin μ.card × Fin μ.card with
      p.1 < p.2 ∧ 1 < labelContent U.toTableau p.1 - labelContent U.toTableau p.2,
    seminormalOffDiag Q (labelContent U.toTableau p.1 - labelContent U.toTableau p.2)

theorem seminormalGamma_def (U : StandardYoungTableau μ) :
    seminormalGamma Q U = ∏ p : Fin μ.card × Fin μ.card with
        p.1 < p.2 ∧ 1 < labelContent U.toTableau p.1 - labelContent U.toTableau p.2,
      seminormalOffDiag Q (labelContent U.toTableau p.1 - labelContent U.toTableau p.2) :=
  (rfl)

/-- The factor contributed to `γ` by a pair of labels whose contents differ by `e`. -/
private def pairWeight (e : ℤ) : K :=
  if 1 < e then seminormalOffDiag Q e else 1

/-- `γ_U` as a product over all pairs of labels. -/
private theorem seminormalGamma_eq_prod (U : StandardYoungTableau μ) :
    seminormalGamma Q U = ∏ p : Fin μ.card × Fin μ.card,
      if p.1 < p.2 then pairWeight Q (labelContent U.toTableau p.1 - labelContent U.toTableau p.2)
      else 1 := by
  rw [seminormalGamma_def, Finset.prod_filter]
  simp only [ite_and, pairWeight]

/-- Exchanging two consecutive labels `a ⋖ b` in a content function `c` changes the pair product
only at the pair `a, b`. -/
private theorem prod_pairWeight_comp_swap {m : ℕ} (c : Fin m → ℤ) {a b : Fin m} (hab : a ⋖ b) :
    (∏ p : Fin m × Fin m, if p.1 < p.2 then
        pairWeight Q (c (Equiv.swap a b p.1) - c (Equiv.swap a b p.2)) else 1) *
      pairWeight Q (c a - c b) =
    (∏ p : Fin m × Fin m, if p.1 < p.2 then pairWeight Q (c p.1 - c p.2) else 1) *
      pairWeight Q (c b - c a) := by
  set σ := Equiv.swap a b
  have hne : a ≠ b := hab.lt.ne
  rw [← (σ.prodCongr σ).prod_comp]
  simp only [Equiv.prodCongr_apply, Prod.map, σ, Equiv.swap_apply_self]
  rw [← Fintype.prod_ite_eq' (a, b) fun p : Fin m × Fin m => pairWeight Q (c p.1 - c p.2),
    ← Fintype.prod_ite_eq' (b, a) fun p : Fin m × Fin m => pairWeight Q (c p.1 - c p.2),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ⟨x, y⟩ _ => ?_
  by_cases h₁ : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [hab.lt, hne, hab.lt.not_gt]
  by_cases h₂ : x = b ∧ y = a
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [hab.lt, hne, hab.lt.not_gt]
  -- away from the pairs `(a, b)` and `(b, a)` the exchange preserves the order of the labels
  have hlt : Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
    refine ⟨fun h => ?_, fun h => Equiv.swap_apply_lt_swap_apply hab h h₁⟩
    have := Equiv.swap_apply_lt_swap_apply hab h fun ⟨hx, hy⟩ => h₂
      ⟨by simpa using congrArg (Equiv.swap a b) hx, by simpa using congrArg (Equiv.swap a b) hy⟩
    simpa using this
  simp only [Prod.mk.injEq, hlt, h₁, h₂, ↓reduceIte]

/-- **Exchanging two labels in the weights.** If `d` is the axial distance of the labels `k` and
`k + 1` of `U`, then `γ_(s_k U) E(-d) = γ_U E(d)`, with `E = seminormalOffDiag Q`. Thus
`γ_(s_k U) = γ_U E(d)` when `1 < d`, and `γ_(s_k U) E(-d) = γ_U` when `d < -1`. -/
theorem seminormalGamma_swap_mul (U : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card)
    (h : |axialDistance U.toTableau k hk| ≠ 1) :
    seminormalGamma Q (U.swap k hk h) * seminormalOffDiag Q (-axialDistance U.toTableau k hk) =
      seminormalGamma Q U * seminormalOffDiag Q (axialDistance U.toTableau k hk) := by
  have key := prod_pairWeight_comp_swap Q (labelContent U.toTableau)
    (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩) (Fin.covBy_of_val_add_one_eq rfl)
  rw [seminormalGamma_eq_prod, seminormalGamma_eq_prod]
  simp only [StandardYoungTableau.toTableau_swap, labelContent_relabel, Equiv.swap_inv]
  rw [← neg_sub, ← axialDistance_def] at key
  set d := axialDistance U.toTableau k hk
  simp only [pairWeight] at key ⊢
  rcases lt_or_ge 1 d with hd | hd
  · have hd' : ¬1 < -d := by omega
    simp only [hd, hd', ↓reduceIte, mul_one] at key
    rw [seminormalOffDiag_of_lt_neg_one (by omega), mul_one, key]
  rcases lt_or_ge d (-1) with hd' | hd'
  · have h₁ : 1 < -d := by omega
    have h₂ : ¬1 < d := by omega
    simp only [h₁, h₂, ↓reduceIte, mul_one] at key
    rw [key, seminormalOffDiag_of_lt_neg_one hd', mul_one]
  · rw [seminormalOffDiag_of_abs_le_one (abs_le.mpr ⟨by omega, by omega⟩),
      seminormalOffDiag_of_abs_le_one (abs_le.mpr ⟨by omega, by omega⟩), mul_zero, mul_zero]

/-- **The weights do not vanish** when `Q ≠ 0` and the `Q`-integers `[d]_Q`, `0 < d ≤ n`, are
nonzero, with `n` the number of cells. -/
theorem seminormalGamma_ne_zero {Q : K} (hQ : Q ≠ 0)
    (hn : ∀ d : ℕ, 0 < d → d ≤ μ.card → additiveContent Q d ≠ 0) (U : StandardYoungTableau μ) :
    seminormalGamma Q U ≠ 0 := by
  rw [seminormalGamma_def, Finset.prod_ne_zero_iff]
  intro p hp
  rw [Finset.mem_filter] at hp
  refine seminormalOffDiag_ne_zero hQ hn ?_ (abs_labelContent_sub_lt_card _ _ _)
  rw [abs_of_pos (by omega)]
  exact hp.2.2

/-- **The weights are positive** at a positive parameter of an ordered field. -/
theorem seminormalGamma_pos [LinearOrder K] [IsStrictOrderedRing K] {Q : K} (hQ : 0 < Q)
    (U : StandardYoungTableau μ) : 0 < seminormalGamma Q U := by
  have hpos : ∀ m : ℤ, 0 < m → 0 < additiveContent Q m := fun m hm => by
    simpa using strictMono_additiveContent hQ hm
  rw [seminormalGamma_def]
  refine Finset.prod_pos fun p hp => ?_
  rw [Finset.mem_filter] at hp
  set e := labelContent U.toTableau p.1 - labelContent U.toTableau p.2
  have he := hp.2.2
  rw [seminormalOffDiag_of_one_lt he,
    add_seminormalDiag_mul_seminormalDiag_neg (hpos e (by omega)).ne']
  exact div_pos (mul_pos (mul_pos hQ (hpos _ (by omega))) (hpos _ (by omega)))
    (pow_pos (hpos e (by omega)) 2)

end Weight

/-! ### The form -/

section Form

variable (Q : K)

/-- **The seminormal form**: the symmetric bilinear form on the functions on the standard tableaux
of shape `μ` that is diagonal in the tableau basis, with the weights `γ_U = seminormalGamma Q U` on
the diagonal. With `Q = q ^ 2`, the generators of the seminormal representation act
self-adjointly for it. -/
noncomputable def seminormalForm (Q : K) (μ : YoungDiagram) :
    LinearMap.BilinForm K (StandardYoungTableau μ → K) :=
  Matrix.toBilin' (Matrix.diagonal (seminormalGamma Q))

theorem seminormalForm_def (μ : YoungDiagram) :
    seminormalForm Q μ = Matrix.toBilin' (Matrix.diagonal (seminormalGamma Q)) :=
  (rfl)

/-- The seminormal form is the weighted sum `∑_U γ_U φ(U) ψ(U)`. -/
theorem seminormalForm_apply (φ ψ : StandardYoungTableau μ → K) :
    seminormalForm Q μ φ ψ = ∑ U, seminormalGamma Q U * φ U * ψ U := by
  rw [seminormalForm_def, Matrix.toBilin'_apply']
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The seminormal form on two tableau vectors. -/
@[simp]
theorem seminormalForm_single_single (U V : StandardYoungTableau μ) :
    seminormalForm Q μ (Pi.single U 1) (Pi.single V 1) =
      if U = V then seminormalGamma Q U else 0 := by
  rw [seminormalForm_def, Matrix.toBilin'_single, diagonal_apply]

/-- **The Gram matrix** of the seminormal form in the tableau basis is the diagonal matrix of the
weights. -/
@[simp]
theorem toMatrix'_seminormalForm :
    LinearMap.BilinForm.toMatrix' (seminormalForm Q μ) = Matrix.diagonal (seminormalGamma Q) := by
  rw [seminormalForm_def, LinearMap.BilinForm.toMatrix'_toBilin']

/-- **The Gram determinant** of the seminormal form in the tableau basis is `∏_U γ_U`. -/
theorem det_toMatrix'_seminormalForm :
    (LinearMap.BilinForm.toMatrix' (seminormalForm Q μ)).det =
      ∏ U : StandardYoungTableau μ, seminormalGamma Q U := by
  rw [toMatrix'_seminormalForm, det_diagonal]

/-- The seminormal form is symmetric. -/
theorem seminormalForm_isSymm : (seminormalForm Q μ).IsSymm := by
  rw [seminormalForm_def, Matrix.isSymm_toBilin'_iff_isSymm]
  exact isSymm_diagonal _

/-- The seminormal form is nondegenerate exactly when no weight vanishes. -/
theorem seminormalForm_nondegenerate_iff :
    (seminormalForm Q μ).Nondegenerate ↔ ∀ U : StandardYoungTableau μ, seminormalGamma Q U ≠ 0 := by
  rw [seminormalForm_def, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
    det_diagonal, Finset.prod_ne_zero_iff]
  simp

/-- **The seminormal form is nondegenerate** under the split-semisimplicity criterion `[d]_Q ≠ 0`
for `0 < d ≤ n`, with `n` the number of cells, when `Q ≠ 0`. -/
theorem seminormalForm_nondegenerate {Q : K} (hQ : Q ≠ 0)
    (hn : ∀ d : ℕ, 0 < d → d ≤ μ.card → additiveContent Q d ≠ 0) :
    (seminormalForm Q μ).Nondegenerate :=
  (seminormalForm_nondegenerate_iff Q).mpr (seminormalGamma_ne_zero hQ hn)

/-- **The seminormal form is positive definite** at a positive parameter of an ordered field. -/
theorem seminormalForm_self_pos [LinearOrder K] [IsStrictOrderedRing K] {Q : K} (hQ : 0 < Q)
    {φ : StandardYoungTableau μ → K} (hφ : φ ≠ 0) : 0 < seminormalForm Q μ φ φ := by
  rw [seminormalForm_apply]
  obtain ⟨U, hU⟩ := Function.ne_iff.mp hφ
  refine Finset.sum_pos' (fun V _ => ?_) ⟨U, Finset.mem_univ _, ?_⟩
  · rw [mul_assoc]
    exact mul_nonneg (seminormalGamma_pos hQ V).le (mul_self_nonneg _)
  · rw [mul_assoc]
    exact mul_pos (seminormalGamma_pos hQ U) (mul_self_pos.mpr hU)

end Form

/-! ### Invariance -/

section Invariance

variable {q : Kˣ} {hμ : ∀ d : ℕ, 0 < d → d < μ.card → additiveContent ((q : K) ^ 2) d ≠ 0}

/-- Exchanging the labels `k` and `k + 1` of a standard tableau when their axial distance is not
`±1`, and doing nothing otherwise. -/
private noncomputable def swapOrSelf (k : ℕ) (hk : k + 1 < μ.card) (U : StandardYoungTableau μ) :
    StandardYoungTableau μ :=
  if h : |axialDistance U.toTableau k hk| = 1 then U else U.swap k hk h

private theorem swapOrSelf_involutive (k : ℕ) (hk : k + 1 < μ.card) :
    Function.Involutive (swapOrSelf (μ := μ) k hk) := by
  intro U
  by_cases h : |axialDistance U.toTableau k hk| = 1
  · simp only [swapOrSelf, h, ↓reduceDIte]
  · have h' : ¬|axialDistance (U.swap k hk h).toTableau k hk| = 1 := by
      rwa [StandardYoungTableau.toTableau_swap, axialDistance_relabel_swap, abs_neg]
    simp only [swapOrSelf, h, h', ↓reduceDIte, StandardYoungTableau.swap_swap]

/-- The off-diagonal part `E(d) ψ(s_k U)` of the action of `g_k = q T_k` at a standard tableau `U`,
where `d` is the axial distance of `k` and `k + 1` in `U`; it is `0` when `|d| = 1`. -/
private noncomputable def offDiagPart (Q : K) (k : ℕ) (hk : k + 1 < μ.card)
    (ψ : StandardYoungTableau μ → K) (U : StandardYoungTableau μ) : K :=
  if h : |axialDistance U.toTableau k hk| = 1 then 0
  else seminormalOffDiag Q (axialDistance U.toTableau k hk) * ψ (U.swap k hk h)

private theorem seminormalRep_T_apply_eq (i : Fin (μ.card - 1)) (hk : (i : ℕ) + 1 < μ.card)
    (ψ : StandardYoungTableau μ → K) (U : StandardYoungTableau μ) :
    seminormalRep q μ hμ (T q i) ψ U = (↑q⁻¹ : K) *
      (seminormalDiag ((q : K) ^ 2) (axialDistance U.toTableau i hk) * ψ U +
        offDiagPart ((q : K) ^ 2) i hk ψ U) :=
  seminormalRep_T_apply i ψ U

/-- A generator acts self-adjointly for a diagonal form whose weights satisfy the exchange relation
of `seminormalGamma_swap_mul`. -/
private theorem isSelfAdjoint_seminormalRep_T_of_swap (β : StandardYoungTableau μ → K)
    (hβ : ∀ (U : StandardYoungTableau μ) (k : ℕ) (hk : k + 1 < μ.card)
      (h : |axialDistance U.toTableau k hk| ≠ 1),
      β (U.swap k hk h) * seminormalOffDiag ((q : K) ^ 2) (-axialDistance U.toTableau k hk) =
        β U * seminormalOffDiag ((q : K) ^ 2) (axialDistance U.toTableau k hk))
    (i : Fin (μ.card - 1)) :
    (Matrix.toBilin' (Matrix.diagonal β)).IsSelfAdjoint (seminormalRep q μ hμ (T q i)) := by
  intro φ ψ
  have hk : (i : ℕ) + 1 < μ.card := by omega
  -- the off-diagonal parts are exchanged by the involution `swapOrSelf`
  have hoff : ∑ U, offDiagPart ((q : K) ^ 2) i hk φ U * (β U * ψ U) =
      ∑ U, φ U * (β U * offDiagPart ((q : K) ^ 2) i hk ψ U) := by
    refine (Fintype.sum_equiv ((swapOrSelf_involutive i hk).toPerm _) _ _ fun U => ?_).symm
    simp only [Function.Involutive.coe_toPerm, swapOrSelf, offDiagPart]
    by_cases h : |axialDistance U.toTableau i hk| = 1
    · simp only [h, ↓reduceDIte, zero_mul, mul_zero]
    · simp only [h, ↓reduceDIte, StandardYoungTableau.swap_swap,
        StandardYoungTableau.toTableau_swap, axialDistance_relabel_swap, abs_neg]
      linear_combination -(φ U * ψ (U.swap i hk h)) * hβ U i hk h
  simp only [Matrix.toBilin'_apply', dotProduct, mulVec_diagonal, seminormalRep_T_apply_eq i hk]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ U, (↑q⁻¹ : K) * (offDiagPart ((q : K) ^ 2) i hk φ U * (β U * ψ U) -
        φ U * (β U * offDiagPart ((q : K) ^ 2) i hk ψ U)) :=
        Finset.sum_congr rfl fun U _ => by ring
    _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, hoff, sub_self, mul_zero]

/-- **The generators act self-adjointly** for the seminormal form at `Q = q ^ 2`. -/
theorem isSelfAdjoint_seminormalForm_seminormalRep_T (i : Fin (μ.card - 1)) :
    (seminormalForm ((q : K) ^ 2) μ).IsSelfAdjoint (seminormalRep q μ hμ (T q i)) :=
  isSelfAdjoint_seminormalRep_T_of_swap _ (seminormalGamma_swap_mul _) i

/-- **The seminormal form is invariant**: for every `x` in `H_n(q)` and its reversal `x*`, with
`T_w* = T_(w⁻¹)`, `⟨x φ, ψ⟩ = ⟨φ, x* ψ⟩`. -/
theorem isAdjointPair_seminormalForm_seminormalRep_reverse (x : TypeAHeckeAlgebra K q μ.card) :
    LinearMap.IsAdjointPair (seminormalForm ((q : K) ^ 2) μ) (seminormalForm ((q : K) ^ 2) μ)
      (seminormalRep q μ hμ x) (seminormalRep q μ hμ (reverse q x)) :=
  isAdjointPair_reverse_of_forall_isSelfAdjoint_T isSelfAdjoint_seminormalForm_seminormalRep_T x

/-- For a form making the generators self-adjoint, distinct tableau vectors are orthogonal: the
additive Jucys–Murphy elements are self-adjoint, and their eigenvalues separate the tableaux. -/
private theorem apply_single_single_eq_zero {B : LinearMap.BilinForm K (StandardYoungTableau μ → K)}
    (hB : ∀ i, B.IsSelfAdjoint (seminormalRep q μ hμ (T q i))) {U V : StandardYoungTableau μ}
    (hUV : U ≠ V) : B (Pi.single U 1) (Pi.single V 1) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, labelContent U.toTableau j ≠ labelContent V.toTableau j := by
    by_contra! h
    exact hUV (StandardYoungTableau.labelContent_injective μ (funext h))
  have hsep : additiveContent ((q : K) ^ 2) (labelContent U.toTableau j) ≠
      additiveContent ((q : K) ^ 2) (labelContent V.toTableau j) := by
    rw [ne_eq, additiveContent_inj (pow_ne_zero 2 q.ne_zero) hμ]
    · exact hj
    rw [labelContent_def, labelContent_def]
    exact YoungDiagram.abs_cellContent_sub_lt_card
      ((YoungDiagram.mem_cells _).mp (U.toTableau.symm j).property)
      ((YoungDiagram.mem_cells _).mp (V.toTableau.symm j).property)
  have h := isSelfAdjoint_additiveJucysMurphy_of_forall_isSelfAdjoint_T hB j
    (Pi.single U 1) (Pi.single V 1)
  rw [seminormalRep_additiveJucysMurphy_single, seminormalRep_additiveJucysMurphy_single,
    LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at h
  have h' : (additiveContent ((q : K) ^ 2) (labelContent U.toTableau j) -
      additiveContent ((q : K) ^ 2) (labelContent V.toTableau j)) *
        B (Pi.single U 1) (Pi.single V 1) = 0 := by
    rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hsep)

/-- For a form making the generators self-adjoint, the values on the tableau vectors satisfy the
exchange relation of `seminormalGamma_swap_mul`. -/
private theorem apply_single_swap_mul {B : LinearMap.BilinForm K (StandardYoungTableau μ → K)}
    (hB : ∀ i, B.IsSelfAdjoint (seminormalRep q μ hμ (T q i))) (U : StandardYoungTableau μ)
    (k : ℕ) (hk : k + 1 < μ.card) (h : |axialDistance U.toTableau k hk| ≠ 1) :
    B (Pi.single (U.swap k hk h) 1) (Pi.single (U.swap k hk h) 1) *
        seminormalOffDiag ((q : K) ^ 2) (-axialDistance U.toTableau k hk) =
      B (Pi.single U 1) (Pi.single U 1) *
        seminormalOffDiag ((q : K) ^ 2) (axialDistance U.toTableau k hk) := by
  have h' : |axialDistance (U.swap k hk h).toTableau k hk| ≠ 1 := by
    rwa [StandardYoungTableau.toTableau_swap, axialDistance_relabel_swap, abs_neg]
  have hne := U.swap_ne_self k hk h
  have hT := hB ⟨k, by omega⟩ (Pi.single U 1) (Pi.single (U.swap k hk h) 1)
  rw [seminormalRep_T_single_of_abs_ne_one (i := ⟨k, by omega⟩) U h,
    seminormalRep_T_single_of_abs_ne_one (i := ⟨k, by omega⟩) (U.swap k hk h) h'] at hT
  simp only [StandardYoungTableau.swap_swap, StandardYoungTableau.toTableau_swap,
    axialDistance_relabel_swap, neg_neg, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, apply_single_single_eq_zero hB hne.symm,
    mul_zero, zero_add] at hT
  have hq : (↑q⁻¹ : K) ≠ 0 := q⁻¹.ne_zero
  apply mul_left_cancel₀ hq
  linear_combination hT

/-- **The invariant forms of a seminormal representation.** Under the split-semisimplicity
criterion `[d]_Q ≠ 0` for `0 < d ≤ n`, with `Q = q ^ 2` and `n` the number of cells of `μ`, a
bilinear form makes every generator act self-adjointly exactly when it is a scalar multiple of the
seminormal form. -/
theorem forall_isSelfAdjoint_seminormalRep_T_iff
    (hn : ∀ d : ℕ, 0 < d → d ≤ μ.card → additiveContent ((q : K) ^ 2) d ≠ 0)
    {B : LinearMap.BilinForm K (StandardYoungTableau μ → K)} :
    (∀ i, B.IsSelfAdjoint (seminormalRep q μ hμ (T q i))) ↔
      ∃ c : K, B = c • seminormalForm ((q : K) ^ 2) μ := by
  refine ⟨fun hB => ?_, ?_⟩
  · have hQ : (q : K) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
    set β : StandardYoungTableau μ → K := fun U => B (Pi.single U 1) (Pi.single U 1)
    set T₀ := StandardYoungTableau.rowSuperstandard μ
    have hγ₀ := seminormalGamma_ne_zero hQ hn T₀
    -- the ratio `β / γ` is constant along exchanges, which connect the standard tableaux
    have hβ : ∀ U, β U * seminormalGamma ((q : K) ^ 2) T₀ =
        β T₀ * seminormalGamma ((q : K) ^ 2) U := by
      intro U
      refine Relation.ReflTransGen.head_induction_on
        (StandardYoungTableau.reflTransGen_swap_rowSuperstandard U) rfl ?_
      rintro U _ ⟨k, hk, h, rfl⟩ _ ih
      have hd0 := abs_pos.mpr (U.axialDistance_ne_zero k hk)
      have hY : seminormalOffDiag ((q : K) ^ 2) (axialDistance U.toTableau k hk) ≠ 0 :=
        seminormalOffDiag_ne_zero hQ hn (by omega) (abs_axialDistance_lt_card U.toTableau k hk)
      apply mul_right_cancel₀ hY
      linear_combination (-seminormalGamma ((q : K) ^ 2) T₀) * apply_single_swap_mul hB U k hk h +
        β T₀ * seminormalGamma_swap_mul ((q : K) ^ 2) U k hk h +
        seminormalOffDiag ((q : K) ^ 2) (-axialDistance U.toTableau k hk) * ih
    refine ⟨β T₀ / seminormalGamma ((q : K) ^ 2) T₀,
      LinearMap.BilinForm.ext_basis (Pi.basisFun K _) fun U V => ?_⟩
    rw [Pi.basisFun_apply, Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      seminormalForm_single_single, smul_eq_mul]
    by_cases hUV : U = V
    · subst hUV
      simp only [↓reduceIte]
      field_simp
      linear_combination hβ U
    · simp only [hUV, ↓reduceIte, mul_zero, apply_single_single_eq_zero hB hUV]
  · rintro ⟨c, rfl⟩ i φ ψ
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      isSelfAdjoint_seminormalForm_seminormalRep_T i φ ψ]

end Invariance

end TauCeti.TypeAHeckeAlgebra
