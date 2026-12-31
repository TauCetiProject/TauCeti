/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Grading.Basic
public import TauCeti.RingTheory.GradedAlgebra.PositivePart

/-!
# Degree bounds for graded balanced tensor products

Let `A` be a `ℤ`-graded algebra with positive part `A⁺`, let `M` be a graded right `A`-module and
`N` a graded left `A`-module. If `M` vanishes above degree `b` and every homogeneous element of `N`
of degree above `e` lies in `A⁺ N`, then the balanced tensor product `M ⊗_A N`, graded by total
degree, vanishes above degree `b + e`. No flatness of either factor is needed.

The hypothesis on `N` is a bound on its coinvariants `N ⧸ A⁺ N`. When `A` has an augmentation `ε`
whose kernel is `A⁺`, these coinvariants are `R ⊗_A N` for the ground ring `R` acting on the right
through `ε`, so the bound reads `deg (M ⊗_A N) ≤ deg M + deg (R ⊗_A N)`. This file states the
comparison for any right module `K` placed in degree zero with an `R`-linear functional
`φ : K → R` intertwining the action with `ε` and an element `κ` of degree zero with `φ κ = 1`: the
pieces of `K ⊗_A N` vanish above `e` exactly when the pieces of `N` above `e` lie in `A⁺ N`.

These estimates control `Tor` over a graded algebra by its lowest terms, as in the proof of
homological stability for Hurwitz spaces of Ellenberg, Venkatesh and Westerland.

## Main results

* `TauCeti.BalancedTensorProduct.grading_piece_eq_bot_of_piece_le_positivePart_smul`: the degree
  bound for `M ⊗_A N` in terms of the degree of `M` and the degrees of `N` outside `A⁺ N`.
* `TauCeti.BalancedTensorProduct.piece_le_positivePart_smul_of_grading_piece_eq_bot`: a vanishing
  piece of `K ⊗_A N` puts the corresponding piece of `N` into `A⁺ N`.
* `TauCeti.BalancedTensorProduct.forall_grading_piece_eq_bot_iff`: for `K` concentrated in degree
  zero, `K ⊗_A N` vanishes above `e` exactly when the pieces of `N` above `e` lie in `A⁺ N`.
* `TauCeti.BalancedTensorProduct.grading_piece_eq_bot_of_forall_grading_piece_eq_bot`:
  `deg (M ⊗_A N) ≤ deg M + deg (K ⊗_A N)`.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and
  the Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), Lemma 4.4.
-/

public section

open MulOpposite DirectSum

namespace TauCeti.BalancedTensorProduct

section

variable {R A M N : Type*} [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  {𝒜 : ℤ → Submodule R A} [Decomposition 𝒜]
  {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G.piece]
  [SetLike.GradedSMul 𝒜 H.piece]

/-- The inductive step of the degree bound. Fix a total degree `t`. If the homogeneous pure tensors
of total degree `t` whose right factor has degree above `p` vanish, then for every element `x` of
`A⁺ N` the component of `x` of degree `t - p` tensors to zero with every element of degree `p`. -/
private theorem tmul_decompose_eq_zero_of_mem_positivePart_smul {t p : ℤ}
    (ih : ∀ i, 0 < i → ∀ {m : M} {n : N}, m ∈ G.piece (p + i) → n ∈ H.piece (t - (p + i)) →
      tmul R A m n = 0)
    {m : M} (hm : m ∈ G.piece p) {x : N} (hx : x ∈ positivePart 𝒜 • (⊤ : Submodule R N)) :
    tmul R A m (decompose H.piece x (t - p) : N) = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha y hy ↦ ?_) fun x y hx hy ↦ ?_
  · -- Reduce to `a` homogeneous of positive degree, then to `y` homogeneous.
    clear hy
    rw [positivePart_eq_iSup] at ha
    induction ha using Submodule.iSup_induction' with
    | zero => simp
    | add a a' _ _ ha ha' => simp [add_smul, tmul_add, ha, ha']
    | mem i a ha =>
      induction ha using Submodule.iSup_induction' with
      | zero => simp
      | add a a' _ _ ha ha' => simp [add_smul, tmul_add, ha, ha']
      | mem hi a ha =>
        induction y using Decomposition.inductionOn H.piece with
        | zero => simp
        | add y y' hy hy' => simp [tmul_add, hy, hy']
        | @homogeneous r y =>
          have hay : a • (y : N) ∈ H.piece (i + r) := SetLike.GradedSMul.smul_mem ha y.property
          by_cases hr : i + r = t - p
          · rw [← hr, decompose_of_mem_same H.piece hay, ← balance]
            exact ih i hi (op_smul_mem_of_mem_graded ha hm) (by convert y.property using 2; omega)
          · rw [decompose_of_mem_ne H.piece hay hr, tmul_zero]
  · simp [tmul_add, hx, hy]

/-- **Degree bound for balanced tensor products** (Ellenberg–Venkatesh–Westerland, Lemma 4.4).
If the graded right module `M` vanishes above degree `b` and every homogeneous element of the
graded left module `N` of degree above `e` lies in `A⁺ N`, then `M ⊗_A N` vanishes above degree
`b + e`. -/
theorem grading_piece_eq_bot_of_piece_le_positivePart_smul {b e : ℤ}
    (hG : ∀ p, b < p → G.piece p = ⊥)
    (hH : ∀ q, e < q → H.piece q ≤ positivePart 𝒜 • (⊤ : Submodule R N))
    {t : ℤ} (ht : b + e < t) : (grading (𝒜 := 𝒜) G H).piece t = ⊥ := by
  -- Downward induction on the degree `p` of the right factor, which is at most `b`.
  have key : ∀ d : ℕ, ∀ {p : ℤ}, b < p + d → ∀ {m : M} {n : N}, m ∈ G.piece p →
      n ∈ H.piece (t - p) → tmul R A m n = 0 := by
    intro d
    induction d with
    | zero =>
      intro p hp m n hm _
      rw [hG p (by omega), Submodule.mem_bot] at hm
      rw [hm, zero_tmul]
    | succ d ih =>
      intro p hp m n hm hn
      by_cases hbp : b < p
      · rw [hG p hbp, Submodule.mem_bot] at hm
        rw [hm, zero_tmul]
      · rw [← decompose_of_mem_same H.piece hn]
        exact tmul_decompose_eq_zero_of_mem_positivePart_smul
          (fun i hi _ _ hm hn ↦ ih (by omega) hm hn) hm (hH _ (by omega) hn)
  rw [eq_bot_iff, grading_piece_eq_iSup]
  refine iSup_le fun p ↦ Submodule.map₂_le.mpr fun m hm n hn ↦ ?_
  rw [Submodule.mem_bot, mk_apply]
  exact key (b - p + 1).toNat (by omega) hm hn

end

section Coinvariants

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  {𝒜 : ℤ → Submodule R A} [Decomposition 𝒜]
  {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G.piece]
  [SetLike.GradedSMul 𝒜 H.piece]
  {K : Type*} [AddCommGroup K] [Module R K] [Module Aᵐᵒᵖ K]
  {G' : InternalGrading R K ℤ}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece G'.piece]
  {ε : A → R} {φ : K →ₗ[R] R} {κ : K}

/-- Let `ε : A → R` satisfy `a - ε a ∈ A⁺` for every `a`, for instance an augmentation with kernel
`A⁺`, and let `φ : K → R` be a functional with `φ (x a) = ε a φ x` and `φ κ = 1` for an element `κ`
of degree zero. If the degree-`q` piece of `K ⊗_A N` vanishes, then the degree-`q` piece of `N`
lies in `A⁺ N`. -/
theorem piece_le_positivePart_smul_of_grading_piece_eq_bot
    (hε : ∀ a, a - algebraMap R A (ε a) ∈ positivePart 𝒜)
    (hφ : ∀ (a : A) (x : K), φ (op a • x) = ε a * φ x) (hκ : κ ∈ G'.piece 0) (hφκ : φ κ = 1)
    {q : ℤ} (h : (grading (𝒜 := 𝒜) G' H).piece q = ⊥) :
    H.piece q ≤ positivePart 𝒜 • (⊤ : Submodule R N) := by
  let P := positivePart 𝒜 • (⊤ : Submodule R N)
  -- The balanced map `x ⊗ n ↦ φ x • [n]` to the coinvariants `N ⧸ A⁺ N`.
  let f : BalancedTensorProduct R A K N →ₗ[R] N ⧸ P :=
    lift (((LinearMap.lsmul R (N ⧸ P)).comp φ).compl₂ P.mkQ) fun a x n ↦ by
      have hn : a • n - ε a • n ∈ P := by
        rw [← algebraMap_smul A (ε a) n, ← sub_smul]
        exact Submodule.smul_mem_smul (hε a) Submodule.mem_top
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.lsmul_apply, hφ,
        Submodule.mkQ_apply, mul_smul]
      rw [(Submodule.Quotient.eq P).2 hn, Submodule.Quotient.mk_smul, smul_comm]
  intro n hn
  have h0 : tmul R A κ n = 0 := by
    have hmem := tmul_mem_grading (𝒜 := 𝒜) G' H hκ hn
    rwa [zero_add, h, Submodule.mem_bot] at hmem
  have hf : f (tmul R A κ n) = Submodule.Quotient.mk n := by
    simp [f, hφκ]
  rw [h0, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at hf
  exact hf

/-- For a right module `K` concentrated in degree zero, with `ε`, `φ` and `κ` as in
`TauCeti.BalancedTensorProduct.piece_le_positivePart_smul_of_grading_piece_eq_bot`, the
balanced tensor product `K ⊗_A N` vanishes above degree `e` exactly when every homogeneous element
of `N` of degree above `e` lies in `A⁺ N`. -/
theorem forall_grading_piece_eq_bot_iff (hG' : ∀ p, 0 < p → G'.piece p = ⊥)
    (hε : ∀ a, a - algebraMap R A (ε a) ∈ positivePart 𝒜)
    (hφ : ∀ (a : A) (x : K), φ (op a • x) = ε a * φ x) (hκ : κ ∈ G'.piece 0) (hφκ : φ κ = 1)
    (e : ℤ) :
    (∀ q, e < q → (grading (𝒜 := 𝒜) G' H).piece q = ⊥) ↔
      ∀ q, e < q → H.piece q ≤ positivePart 𝒜 • (⊤ : Submodule R N) :=
  ⟨fun h q hq ↦ piece_le_positivePart_smul_of_grading_piece_eq_bot hε hφ hκ hφκ (h q hq),
    fun h _ hq ↦ grading_piece_eq_bot_of_piece_le_positivePart_smul hG' h (by omega)⟩

/-- **Degree bound for balanced tensor products, coinvariant form.** With `ε`, `φ` and `κ` as in
`TauCeti.BalancedTensorProduct.piece_le_positivePart_smul_of_grading_piece_eq_bot`, if `M`
vanishes above degree `b` and `K ⊗_A N` vanishes above degree `e`, then `M ⊗_A N` vanishes above
degree `b + e`: `deg (M ⊗_A N) ≤ deg M + deg (K ⊗_A N)`. -/
theorem grading_piece_eq_bot_of_forall_grading_piece_eq_bot
    (hε : ∀ a, a - algebraMap R A (ε a) ∈ positivePart 𝒜)
    (hφ : ∀ (a : A) (x : K), φ (op a • x) = ε a * φ x) (hκ : κ ∈ G'.piece 0) (hφκ : φ κ = 1)
    {b e : ℤ} (hG : ∀ p, b < p → G.piece p = ⊥)
    (hK : ∀ q, e < q → (grading (𝒜 := 𝒜) G' H).piece q = ⊥)
    {t : ℤ} (ht : b + e < t) : (grading (𝒜 := 𝒜) G H).piece t = ⊥ :=
  grading_piece_eq_bot_of_piece_le_positivePart_smul hG
    (fun q hq ↦ piece_le_positivePart_smul_of_grading_piece_eq_bot hε hφ hκ hφκ (hK q hq)) ht

end Coinvariants

end TauCeti.BalancedTensorProduct
