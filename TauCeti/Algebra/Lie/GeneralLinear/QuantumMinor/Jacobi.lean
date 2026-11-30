/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Alternating
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Centrality
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Polynomial
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Row
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Polynomial

/-!
# The quantum Jacobi identity

A difference of two products of complementary cofactors at consecutive spectral parameters
factors as a full quantum determinant times the common minor. We use ordered tuples with
both distinguished rows at the end, so their order already accounts for the cofactor signs.
The proof compares two last-row expansions after adjoining a central indeterminate, then
cancels the resulting monic matrix pencil before specializing back.

The identity and the cancellation argument are from L. Alpöge's formalization of the
Riemann hypothesis for Dirichlet L-functions, `Formalism.FourierDecayAlt.Qr.QJacobi`.
-/

public section

open Polynomial

namespace Matrix

variable {ι K A : Type*} [DecidableEq ι] [CommRing K] [Ring A] [Algebra K A] {n : ℕ}

private theorem jacobi_row_expansions (E : Matrix ι ι A)
    (u : K) (a : Fin n → ι) (i q r : ι)
    (b : Fin (n + 2) → ι) (hr : r ∈ Set.range (Fin.snoc (Fin.snoc a i) q))
    (hcomm : Commute (E.quantumMinor u (Fin.snoc (Fin.snoc a i) q) b)
      (E.quantumMinor u (Fin.snoc a r) (Fin.init b))) :
    E.quantumMinor u (Fin.snoc a i) (Fin.init b) * E.quantumMinor u (Fin.snoc (Fin.snoc a q) r) b -
      E.quantumMinor u (Fin.snoc a q) (Fin.init b) *
        E.quantumMinor u (Fin.snoc (Fin.snoc a i) r) b =
      -(E.quantumMinor u (Fin.snoc (Fin.snoc a i) q) b *
        E.quantumMinor u (Fin.snoc a r) (Fin.init b)) := by
  rcases hr with ⟨k, rfl⟩
  have hvanish {m : ℕ} (c : Fin m → ι) (t : Fin m) (d : Fin (m + 1) → ι) :
      E.quantumMinor u (Fin.snoc c (c t)) d = 0 :=
    E.quantumMinor_eq_zero_of_not_injective_left u _ _
      (fun h ↦ (Fin.castSucc_lt_last t).ne (h (by simp)))
  have hrepeat (x : ι) : E.quantumMinor u (Fin.snoc (Fin.snoc a x) x) b = 0 := by
    simpa only [Fin.snoc_last] using hvanish (Fin.snoc a x) (Fin.last n) b
  -- The commuting factor depends on which row is appended; specialize it in each case.
  revert hcomm
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) k
  · simp only [Fin.snoc_last]
    intro hcomm
    rw [hrepeat, mul_zero, zero_sub, hcomm.eq]
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    intro hcomm
    let e := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
    have he : Fin.snoc (Fin.snoc a q) i = Fin.snoc (Fin.snoc a i) q ∘ e := by
      funext k
      refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) k
      · simp [e, Equiv.swap_apply_right]
      · simp [e, Equiv.swap_apply_left]
      · have h₁ : l.castSucc.castSucc ≠ (Fin.last n).castSucc := by simp
        have h₂ : l.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_lt_last _ |>.ne
        simp [e, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    rw [hrepeat, mul_zero, sub_zero, he, E.quantumMinor_comp_perm_left]
    simp [e, hcomm.eq, Equiv.Perm.sign_swap (Fin.castSucc_lt_last _).ne]
  · simp only [Fin.snoc_castSucc]
    intro _
    have hi := hvanish (Fin.snoc a i) l.castSucc b
    have hq := hvanish (Fin.snoc a q) l.castSucc b
    simp only [Fin.snoc_castSucc] at hi hq
    simp [hi, hq, hvanish a l (Fin.init b)]

private theorem jacobi_vecMul_eq [HasUniqueDiv A] (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) (a : Fin n → ι) (i q r : ι)
    (b : Fin (n + 2) → ι) (hr : r ∈ Set.range (Fin.snoc (Fin.snoc a i) q))
    (hcomm : Commute (E.quantumMinor u (Fin.snoc (Fin.snoc a i) q) b)
      (E.quantumMinor u (Fin.snoc a r) (Fin.init b))) :
    (∑ p : Fin (n + 2), (-1 : ℤ) ^ (n + 1 - p.val) •
      ((E.quantumMinor u (Fin.snoc a i) (Fin.init b) *
          E.quantumMinor (u - 1) (Fin.snoc a q) (p.removeNth b) -
        E.quantumMinor u (Fin.snoc a q) (Fin.init b) *
          E.quantumMinor (u - 1) (Fin.snoc a i) (p.removeNth b)) *
        ((if r = b p then algebraMap K A u else 0) + E r (b p)))) =
    (∑ p : Fin (n + 2), (-1 : ℤ) ^ (n + 1 - p.val) •
      ((E.quantumMinor u (Fin.snoc (Fin.snoc a i) q) b *
        Fin.lastCases 0 (fun k ↦ E.quantumMinor (u - 1) a (k.removeNth (Fin.init b))) p) *
        ((if r = b p then algebraMap K A u else 0) + E r (b p)))) := by
  have hleft (c : Fin (n + 1) → ι) := E.quantumMinor_succ_row_last hE u (Fin.snoc c r) b
  have hright := E.quantumMinor_succ_row_last hE u (Fin.snoc a r) (Fin.init b)
  simp only [Fin.init_snoc, Fin.snoc_last] at hleft hright
  simp_rw [sub_mul, smul_sub, mul_assoc,
    ← mul_smul_comm _ (E.quantumMinor u (Fin.snoc a i) (Fin.init b)),
    ← mul_smul_comm _ (E.quantumMinor u (Fin.snoc a q) (Fin.init b)),
    ← mul_smul_comm _ (E.quantumMinor u (Fin.snoc (Fin.snoc a i) q) b)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hleft, ← hleft, jacobi_row_expansions E u a i q r b hr hcomm, ← mul_neg]
  congr 1
  rw [hright, ← Finset.sum_neg_distrib]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last, zero_mul, smul_zero, add_zero, Fin.lastCases_castSucc,
    Fin.val_castSucc]
  apply Finset.sum_congr rfl
  intro p _
  rw [show n + 1 - p.val = n - p.val + 1 by omega, pow_succ, mul_neg_one, neg_smul]
  rfl

private theorem jacobi_polynomial_cancel [HasUniqueDiv A] (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) (a : Fin n → ι) (i q : ι)
    (e : Equiv.Perm (Fin (n + 2))) (ha : Function.Injective (Fin.snoc (Fin.snoc a i) q)) :
    let rows := Fin.snoc (Fin.snoc a i) q
    let b := rows ∘ e
    let F : Matrix ι ι A[X] := E.map C + diagonal (fun _ ↦ X)
    ∀ p : Fin (n + 2),
      F.quantumMinor u (Fin.snoc a i) (Fin.init b) *
          F.quantumMinor (u - 1) (Fin.snoc a q) (p.removeNth b) -
        F.quantumMinor u (Fin.snoc a q) (Fin.init b) *
          F.quantumMinor (u - 1) (Fin.snoc a i) (p.removeNth b) =
        F.quantumMinor u rows b *
          Fin.lastCases 0 (fun k ↦ F.quantumMinor (u - 1) a (k.removeNth (Fin.init b))) p := by
  intro rows b F
  have hF : F.HasMatrixUnitLieRelations := hE.map_C_add_diagonal_X
  let : HasUniqueDiv A[X] :=
    Function.Injective.hasUniqueDiv
      (AddMonoidAlgebra.coeffAddEquiv : A[X] ≃+ (ℕ →₀ A)).toAddMonoidHom
      AddMonoidAlgebra.coeffAddEquiv.injective
  let L (k : Fin (n + 2)) : A[X] :=
    F.quantumMinor u (Fin.snoc a i) (Fin.init b) *
        F.quantumMinor (u - 1) (Fin.snoc a q) (k.removeNth b) -
      F.quantumMinor u (Fin.snoc a q) (Fin.init b) *
        F.quantumMinor (u - 1) (Fin.snoc a i) (k.removeNth b)
  let R (k : Fin (n + 2)) : A[X] := F.quantumMinor u rows b *
    Fin.lastCases 0 (fun t ↦ F.quantumMinor (u - 1) a (t.removeNth (Fin.init b))) k
  -- Index the appended row by the column tuple so that the linear coefficient is the identity.
  let C₀ : Matrix (Fin (n + 2)) (Fin (n + 2)) A := of fun j k ↦
    (if j = k then algebraMap K A u else 0) + E (b k) (b j)
  let M := C₀.map C + diagonal (fun _ ↦ (X : A[X]))
  have hb : Function.Injective b := ha.comp e.injective
  have hM (j k : Fin (n + 2)) : M j k =
      (if b k = b j then algebraMap K A[X] u else 0) + F (b k) (b j) := by
    by_cases h : j = k
    · subst k
      simp [M, C₀, F, add_assoc]
    · simp [M, C₀, F, h, hb.ne (Ne.symm h)]
  have hmul : vecMul (fun k ↦ (-1 : ℤ) ^ (n + 1 - k.val) • L k) M =
      vecMul (fun k ↦ (-1 : ℤ) ^ (n + 1 - k.val) • R k) M := by
    funext k
    simp only [vecMul, dotProduct, hM, smul_mul_assoc, L, R, rows]
    apply jacobi_vecMul_eq F hF
    · exact ⟨e k, rfl⟩
    · rw [show b = rows ∘ e from rfl, F.quantumMinor_comp_perm_right hF]
      refine Commute.smul_left ?_ _
      apply F.commute_quantumMinor_self_quantumMinor_of_range_subset hF
      · rintro _ ⟨t, rfl⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) t
        · exact ⟨e k, by simp [rows]⟩
        · exact ⟨j.castSucc.castSucc, by simp [rows]⟩
      · rintro _ ⟨t, rfl⟩
        exact ⟨e t.castSucc, rfl⟩
  have h := isRightRegular_iff_vecMul_injective.mp
    (isRightRegular_map_C_add_diagonal_X C₀) hmul
  intro k
  simpa only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] using
    congrArg (fun z : A[X] ↦ (-1 : ℤ) ^ (n + 1 - k.val) • z) (congrFun h k)

/-- The quantum Jacobi identity on an ordered principal block. With the two distinguished
rows placed last and the first deleted column placed last, the difference of the two products
of cofactors is the full quantum minor at `u` times the common minor at `u - 1`. When `p` is the
last column, the difference is zero instead. The column tuple is a permutation of the row tuple,
and both may have repeated entries. -/
theorem quantumMinor_jacobi [HasUniqueDiv A] (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) (a : Fin n → ι) (i q : ι)
    (e : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 2)) :
    let rows := Fin.snoc (Fin.snoc a i) q
    let b := rows ∘ e
    E.quantumMinor u (Fin.snoc a i) (Fin.init b) *
        E.quantumMinor (u - 1) (Fin.snoc a q) (p.removeNth b) -
      E.quantumMinor u (Fin.snoc a q) (Fin.init b) *
        E.quantumMinor (u - 1) (Fin.snoc a i) (p.removeNth b) =
      E.quantumMinor u rows b *
        Fin.lastCases 0 (fun k ↦ E.quantumMinor (u - 1) a (k.removeNth (Fin.init b))) p := by
  intro rows b
  by_cases ha : ¬ Function.Injective rows
  · rw [E.quantumMinor_eq_zero_of_not_injective_left u rows b ha, zero_mul]
    by_cases hi : Function.Injective (Fin.snoc a i)
    · by_cases hq : Function.Injective (Fin.snoc a q)
      · have hmem : q ∈ Set.range (Fin.snoc a i) := not_not.mp fun hn ↦
          ha (Fin.snoc_injective_iff.mpr ⟨hi, hn⟩)
        rw [Fin.range_snoc, Set.mem_insert_iff] at hmem
        replace hq := (Fin.snoc_injective_iff.mp hq).2
        obtain heq | hbad := hmem
        · simp only [heq, sub_self]
        · exact (hq hbad).elim
      · simp [E.quantumMinor_eq_zero_of_not_injective_left _ _ _ hq]
    · simp [E.quantumMinor_eq_zero_of_not_injective_left _ _ _ hi]
  have hp := jacobi_polynomial_cancel E hE u a i q e (not_not.mp ha)
  let ev : A[X] →ₐ[K] A :=
    eval₂AlgHom (AlgHom.id K A) 0 fun x ↦ Commute.zero_right ((AlgHom.id K A) x)
  have hev {m : ℕ} (t s : Fin m → ι) (v : K) :
      ev ((E.map C + diagonal (fun _ ↦ X)).quantumMinor v t s) = E.quantumMinor v t s := by
    dsimp only [ev]
    rw [eval₂AlgHom_apply, AlgHom.id_toRingHom, eval₂_id]
    simpa only [map_zero, add_zero] using
      (eval_quantumMinor_map_C_add_diagonal_X E v (0 : K) t s)
  refine Fin.lastCases ?_ (fun k ↦ ?_) p
  · simpa only [Fin.lastCases_last, map_sub, map_mul, map_zero, mul_zero, hev, rows, b]
      using congrArg ev (hp (Fin.last _))
  · simpa only [Fin.lastCases_castSucc, map_sub, map_mul, hev, rows, b]
      using congrArg ev (hp k.castSucc)

end Matrix
