/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDA

/-!
# Associativity of box tensor products of type `DA` bimodules

Gluing a bordered three-manifold to two bordered cobordisms in turn can be done in either order, and
the bordered invariants reflect this as the associativity of box tensor products. This file proves
it for two type `DA` bimodules `P = ^B P_A` and `Q = ^A Q_C` (`TauCeti.TypeDAStructure`), over
ungraded differential algebras and a ring of characteristic two, the operations of `P` and `Q`
vanishing from some arity on:

* with an `A∞` right module `M` over `B` whose operations vanish from some arity on,
  `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)` as type `A` modules over `C`
  (`TauCeti.TypeDAStructure.typeABoxAct_typeABoxModule_apply` and
  `TauCeti.TypeDAStructure.typeABoxModule_typeABoxModule_act_apply`). For a differential module
  `M` this is `TauCeti.TypeDAStructure.typeABoxModule_boxModule_act_apply`;
* with a third type `DA` bimodule `W = ^C W_D`, `(P ⊠ Q) ⊠ W = P ⊠ (Q ⊠ W)` as type `DA`
  bimodules over `B` and `D` (`TauCeti.TypeDAStructure.boxTypeDACoeff_boxTypeDA`).

The tensor products are taken over `R` on all the generator pairs, as in
`TauCeti.TypeDAStructure.boxTypeDA`.

Both sides of the first identity are twisted differentials. The operation `m_{n+1}(·, c)` of a
box tensor product with `Q` is the component at `n` of the differential of a matrix module over
`0, …, n`, twisted by the block matrix of `c`
(`TauCeti.TypeDAStructure.typeABoxAct_apply_eq_twistedDifferential`). Flattening the matrices of
matrices, both sides become twisted differentials of matrix modules of `M`, over the generators
`y ⊗ (z ⊗ i)` and `(y ⊗ z) ⊗ i` with `i ∈ {0, …, n}`:

* on the left, the matrix module of `M ⊠ P` over the pairs `(z, i)` twisted by the block matrix
  of `Q` is that of `M` twisted by the matrix whose entries sum the operations of `P` on the
  entries of the block matrix of `Q` along the paths of pairs
  (`TauCeti.TypeDAStructure.twistedDifferential_matrix_typeABoxModule_apply`);
* on the right, the matrix module of `M` is twisted by the block matrix of `P ⊠ Q`, whose entry
  from `i` to `i' ≥ i` sums the operations of `P` on the coefficient matrices of `Q` along the cuts
  of the block of `c` between `i` and `i'` (`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum`).

A path of pairs from `(z, i)` to `(z', i')` contributes only if its second components do not
decrease, since the block matrix of `Q` vanishes below the diagonal; these are the paths of
generators of `Q` together with the cuts of the block between `i` and `i'`. So the two matrices
agree.

The coefficient matrices of a box tensor product of type `DA` bimodules are read off the
operations of the type `A` module `B ⊠ P` on the unit rows
(`TauCeti.TypeDAStructure.boxTypeDACoeff_apply`). So the second identity follows from the first
for the `A∞` module `M = B ⊠ P`, together with `(B ⊠ P) ⊠ Q = B ⊠ (P ⊠ Q)`.

## Main results

* `TauCeti.TypeDAStructure.typeABoxAct_typeABoxModule_apply`: associativity
  `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)` with `A∞` modules, on the operations.
* `TauCeti.TypeDAStructure.typeABoxModule_typeABoxModule_act_apply`: the same for the type `A`
  modules.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_boxTypeDA`: associativity
  `(P ⊠ Q) ⊠ W = P ⊠ (Q ⊠ W)` of box tensor products of type `DA` bimodules.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `DA` bimodules, their boundedness hypotheses, and the associativity
  of box tensor products).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  (P : TypeDAStructure dA dB ιB Y) (Q : TypeDAStructure dC dA ιA Z)

/-! ### Paths along the block matrix -/

section Paths

variable {W : Type*} [AddCommGroup W] [Module R W]

omit [DecidableEq Z] in
/-- A path from `i` to `i'` along the block matrix of `c` with a decreasing step contributes
nothing to a multilinear map of its entries. -/
private theorem apply_blockMatrix_eq_zero_of_not_monotone {n k : ℕ} (c : Fin n → C)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Z Z A) W)
    {x : Fin (k + 1) → Fin (n + 1)} (hx : ¬ Monotone x) :
    g (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : Fin k, x t.succ < x t.castSucc := by
    by_contra! h
    exact hx (Fin.monotone_iff_le_succ.mpr h)
  exact g.map_coord_zero t (Q.blockMatrix_apply_of_lt c ht)

omit [DecidableEq Z] in
/-- **Paths along the block matrix are cuts of a block.** Summing a multilinear map `g` over the
paths `i = x₀ → x₁ → ⋯ → x_k = i'` along the block matrix of `c₁, …, cₙ`, for `i ≤ i'`, is
summing it over the cuts of the block `c_{i+1}, …, c_{i'}` into `k` consecutive, possibly empty,
blocks: a path with a decreasing step contributes nothing, and a nondecreasing path stays between
`i` and `i'`, where the block matrix of `c` is that of the block. -/
private theorem sum_blockMatrix_path {n k : ℕ} (c : Fin n → C)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Z Z A) W) {i i' : Fin (n + 1)}
    (h : (i : ℕ) ≤ i') :
    ∑ x : Fin (k + 1) → Fin (n + 1), (if x 0 = i ∧ x (Fin.last k) = i' then
      g (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)) else 0) =
    ∑ x : Fin (k + 1) → Fin ((i' : ℕ) - i + 1), if x 0 = 0 ∧ x (Fin.last k) = Fin.last _ then
      g (fun t => Q.blockMatrix (fun l : Fin ((i' : ℕ) - i) => c ⟨i + l, by omega⟩)
        (x t.castSucc) (x t.succ)) else 0 := by
  symm
  refine Fintype.sum_of_injective
    (fun (x : Fin (k + 1) → Fin ((i' : ℕ) - i + 1)) t => (⟨i + x t, by omega⟩ : Fin (n + 1)))
    (fun x x' hxx => funext fun t =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val (congrFun hxx t))))
    _ _ (fun x hx => ?_) fun x => ?_
  · split_ifs with hxi
    swap
    · rfl
    refine Q.apply_blockMatrix_eq_zero_of_not_monotone c g fun hm => hx ?_
    -- A nondecreasing path from `i` to `i'` stays between `i` and `i'`.
    have hbound (t : Fin (k + 1)) : (i : ℕ) ≤ x t ∧ (x t : ℕ) ≤ i' := by
      have h0 := Fin.le_def.mp (hm (Fin.zero_le t))
      have hl := Fin.le_def.mp (hm (Fin.le_last t))
      rw [hxi.1] at h0
      rw [hxi.2] at hl
      exact ⟨h0, hl⟩
    exact ⟨fun t => ⟨x t - i, by have := hbound t; omega⟩,
      funext fun t => Fin.ext (by have := hbound t; simp only; omega)⟩
  · have hc : ((⟨i + x 0, by omega⟩ : Fin (n + 1)) = i ∧
        (⟨i + x (Fin.last k), by omega⟩ : Fin (n + 1)) = i') ↔
          (x 0 = 0 ∧ x (Fin.last k) = Fin.last _) := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega
    refine (if_congr hc.symm (congrArg g (funext fun t => ?_)) rfl).trans rfl
    exact Q.blockMatrix_comp_add c (by omega) _ _

omit [DecidableEq Z] in
/-- There is no nonzero contribution of a path along the block matrix from `i` to `i' < i`. -/
private theorem sum_blockMatrix_path_of_lt {n k : ℕ} (c : Fin n → C)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Z Z A) W) {i i' : Fin (n + 1)}
    (h : i' < i) :
    ∑ x : Fin (k + 1) → Fin (n + 1), (if x 0 = i ∧ x (Fin.last k) = i' then
      g (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)) else 0) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · refine Q.apply_blockMatrix_eq_zero_of_not_monotone c g fun hm => ?_
    have := hm (Fin.zero_le (Fin.last k))
    rw [hx.1, hx.2] at this
    exact absurd h (not_lt.mpr this)
  · rfl

variable [CharP R 2]

/-- **The block matrix of `P ⊠ Q` along the paths of pairs.** The entry of the block matrix of
`P ⊠ Q` from `i` to `i'`, at the generators `(y, z)` and `(y', z')`, is the sum, over the lengths
`k < L` and the paths of pairs `(z, i) = r₀ → ⋯ → r_k = (z', i')`, of the `(y, y')` entry of the
operation `δ_k` of `P` on the entries of the block matrix of `Q` along the path. -/
private theorem sum_coeff_blockMatrix_eq_blockMatrix_boxTypeDA (hdB : IsUngradedDGAlgebra dB)
    {L : ℕ} (hL : ∀ l, L ≤ l → P.coeff l = 0) {n : ℕ} (c : Fin n → C) (y y' : Y) (z z' : Z)
    (i i' : Fin (n + 1)) :
    ∑ k ∈ range L, ∑ r : Fin (k + 1) → Z × Fin (n + 1) with
        r 0 = (z, i) ∧ r (Fin.last k) = (z', i'),
      P.coeff k (fun t => Q.blockMatrix c (r t.castSucc).2 (r t.succ).2 (r t.castSucc).1
        (r t.succ).1) y y' =
      (P.boxTypeDA Q hdB ⟨L, hL⟩).blockMatrix c i i' (y, z) (y', z') := by
  -- The multilinear map of the entries of the block matrix of `Q` along a path `w` of generators.
  let g (k : ℕ) (w : Fin (k + 1) → Z) :
      MultilinearMap (RingHom.id R) (fun _ : Fin k => Matrix Z Z A) B :=
    (Matrix.entryLinearMap R B y y').compMultilinearMap
      ((P.coeff k).compLinearMap fun t => Matrix.entryLinearMap R A (w t.castSucc) (w t.succ))
  have hg (k : ℕ) (w : Fin (k + 1) → Z) (F : Fin k → Matrix Z Z A) :
      g k w F = P.coeff k (fun t => F t (w t.castSucc) (w t.succ)) y y' := rfl
  -- Split the paths of pairs into paths of generators and paths along the block matrix.
  have hsplit (k : ℕ) :
      ∑ r : Fin (k + 1) → Z × Fin (n + 1) with r 0 = (z, i) ∧ r (Fin.last k) = (z', i'),
        P.coeff k (fun t => Q.blockMatrix c (r t.castSucc).2 (r t.succ).2 (r t.castSucc).1
          (r t.succ).1) y y' =
      ∑ w : Fin (k + 1) → Z, if w 0 = z ∧ w (Fin.last k) = z' then
        ∑ x : Fin (k + 1) → Fin (n + 1), (if x 0 = i ∧ x (Fin.last k) = i' then
          g k w (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ)) else 0) else 0 := by
    rw [Finset.sum_filter,
      ← (Equiv.arrowProdEquivProdArrow _ (fun _ => Z) (fun _ => Fin (n + 1))).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, hw.1, hw.2,
        true_and, hg]
    · refine Finset.sum_eq_zero fun x _ => ?_
      simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff]
      rw [ite_eq_right fun h => absurd ⟨h.1.1, h.2.1⟩ hw]
  simp only [hsplit]
  rcases le_or_gt (i : ℕ) i' with hii | hii
  · rw [blockMatrix_apply_of_le _ _ hii, boxTypeDA_coeff, P.boxTypeDACoeff_eq_sum Q hdB hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [Q.sum_blockMatrix_path c (g k w) hii]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hw.1, hw.2, and_true, hg]
    · refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [ite_eq_right fun h => absurd ⟨h.2.2.1, h.2.2.2⟩ hw]
  · rw [blockMatrix_apply_of_lt _ _ (Fin.lt_def.mpr hii), Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun w _ => ?_
    split_ifs
    · exact Q.sum_blockMatrix_path_of_lt c (g k w) (Fin.lt_def.mpr hii)
    · rfl

/-- Regrouping the generators, the matrix over the triples `(y, z, i)` of the sums of the operations
of `P` on the entries of the block matrix of `Q` along the paths of pairs `(z, i)` is the block
matrix of `P ⊠ Q`, flattened to a matrix over the triples `((y, z), i)`. -/
private theorem pathSum_eq_reindex_blockMatrix_boxTypeDA (hdB : IsUngradedDGAlgebra dB) {L : ℕ}
    (hL : ∀ l, L ≤ l → P.coeff l = 0) {n : ℕ} (c : Fin n → C) :
    (Matrix.of fun (p q : Y × (Z × Fin (n + 1))) => ∑ k ∈ range L,
      ∑ r : Fin (k + 1) → Z × Fin (n + 1) with r 0 = p.2 ∧ r (Fin.last k) = q.2,
        P.coeff k (fun t => (Matrix.of fun p q : Z × Fin (n + 1) =>
          Q.blockMatrix c p.2 q.2 p.1 q.1) (r t.castSucc) (r t.succ)) p.1 q.1) =
      Matrix.reindex (Equiv.prodAssoc Y Z (Fin (n + 1))) (Equiv.prodAssoc Y Z (Fin (n + 1)))
        (Matrix.of fun p q => (P.boxTypeDA Q hdB ⟨L, hL⟩).blockMatrix c p.2 q.2 p.1 q.1) := by
  ext ⟨y₀, z₀, i₀⟩ ⟨y₁, z₁, i₁⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.prodAssoc_symm_apply]
  exact P.sum_coeff_blockMatrix_eq_blockMatrix_boxTypeDA Q hdB hL c y₀ y₁ z₀ z₁ i₀ i₁

end Paths

/-! ### Associativity with `A∞` modules -/

section Module

variable {M : Type*} [AddCommGroup M] [Module R M] (Mm : UngradedAInfinityRightModule dB M)
  [CharP R 2]

/-- **Associativity `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)`, on row vectors.** For an `A∞` right module `M`
over `B` and type `DA` bimodules `^B P_A` and `^A Q_C`, the operations of `M` and `P` vanishing
from some arity on, the operation `m_{n+1}(·, c₁, …, cₙ)` of the type `A` module `(M ⊠ P) ⊠ Q` is
that of `M ⊠ (P ⊠ Q)`, on a row vector `ψ` standing for `∑ ψ z y ⊗ y ⊗ z`. -/
theorem typeABoxAct_typeABoxModule_apply (hdB : IsUngradedDGAlgebra dB)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hP : ∃ L, ∀ l, L ≤ l → P.coeff l = 0) (n : ℕ)
    (c : Fin n → C) (ψ : Z → Y → M) (z : Z) (y : Y) :
    Q.typeABoxAct (P.typeABoxModule Mm hM) n c ψ z y =
      (P.boxTypeDA Q hdB hP).typeABoxAct Mm n c (fun p => ψ p.2 p.1) (y, z) := by
  obtain ⟨K', hK'⟩ := P.exists_forall_ge_typeABoxModule_act_eq_zero Mm hM hP
  obtain ⟨K, hK⟩ := hM
  obtain ⟨L, hL⟩ := hP
  -- The block matrices of `Q` and of `P ⊠ Q`, flattened to matrices over pairs.
  let Γ : Matrix (Z × Fin (n + 1)) (Z × Fin (n + 1)) A :=
    Matrix.of fun p q => Q.blockMatrix c p.2 q.2 p.1 q.1
  let H : Matrix ((Y × Z) × Fin (n + 1)) ((Y × Z) × Fin (n + 1)) B :=
    Matrix.of fun p q => (P.boxTypeDA Q hdB ⟨L, hL⟩).blockMatrix c p.2 q.2 p.1 q.1
  have hΓ : Q.blockMatrix c = Matrix.of fun x x' => Γ.submatrix (·, x) (·, x') := by
    ext
    simp [Γ]
  have hH : (P.boxTypeDA Q hdB ⟨L, hL⟩).blockMatrix c =
      Matrix.of fun x x' => H.submatrix (·, x) (·, x') := by
    ext
    simp [H]
  -- The left side is the twisted differential of the matrix module of `M` along the sums of the
  -- operations of `P` on `Γ` along the paths of pairs.
  have hl : Q.typeABoxAct (P.typeABoxModule Mm ⟨K, hK⟩) n c ψ z y =
      (Mm.matrix (Y × (Z × Fin (n + 1)))).twistedDifferential
        (Matrix.of fun p q => ∑ k ∈ range L,
          ∑ r : Fin (k + 1) → Z × Fin (n + 1) with r 0 = p.2 ∧ r (Fin.last k) = q.2,
            P.coeff k (fun t => Γ (r t.castSucc) (r t.succ)) p.1 q.1)
        (fun p => Pi.single (M := fun _ => Z → Y → M) 0 ψ p.2.2 p.2.1 p.1)
        (y, (z, Fin.last n)) := by
    rw [Q.typeABoxAct_apply_eq_twistedDifferential _ hK' n c ψ, hΓ]
    refine (congrFun (UngradedAInfinityRightModule.twistedDifferential_matrix_prod_apply
      (P.typeABoxModule Mm ⟨K, hK⟩) Γ (fun q => Pi.single (M := fun _ => Z → Y → M) 0 ψ q.2 q.1)
        z (Fin.last n)).symm y).trans ?_
    exact P.twistedDifferential_matrix_typeABoxModule_apply Γ Mm ⟨K, hK⟩ hL _ _ _
  -- The right side is the twisted differential of the matrix module of `M` along `H`.
  have hr : (P.boxTypeDA Q hdB ⟨L, hL⟩).typeABoxAct Mm n c (fun p => ψ p.2 p.1) (y, z) =
      (Mm.matrix ((Y × Z) × Fin (n + 1))).twistedDifferential H
        (fun p => Pi.single (M := fun _ => Z → Y → M) 0 ψ p.2 p.1.2 p.1.1)
        ((y, z), Fin.last n) := by
    have hφ : (Pi.single 0 fun p : Y × Z => ψ p.2 p.1 : Fin (n + 1) → Y × Z → M) =
        fun x p => Pi.single (M := fun _ => Z → Y → M) 0 ψ x p.2 p.1 := by
      funext x p
      simp only [Pi.single_apply]
      split_ifs <;> rfl
    rw [(P.boxTypeDA Q hdB ⟨L, hL⟩).typeABoxAct_apply_eq_twistedDifferential _ hK n c, hH, hφ]
    exact (UngradedAInfinityRightModule.twistedDifferential_matrix_prod_apply Mm H
      (fun p => Pi.single (M := fun _ => Z → Y → M) 0 ψ p.2 p.1.2 p.1.1) (y, z) (Fin.last n)).symm
  -- Regrouping the generators identifies the two twisted matrices.
  rw [hl, hr, P.pathSum_eq_reindex_blockMatrix_boxTypeDA Q hdB hL c]
  exact UngradedAInfinityRightModule.twistedDifferential_matrix_reindex_apply Mm
    (Equiv.prodAssoc Y Z (Fin (n + 1))) H
    (fun p => Pi.single (M := fun _ => Z → Y → M) 0 ψ p.2 p.1.2 p.1.1) ((y, z), Fin.last n)

/-- **Associativity `(M ⊠ P) ⊠ Q = M ⊠ (P ⊠ Q)` of type `A` modules.** For an `A∞` right module
`M` over `B` and type `DA` bimodules `^B P_A` and `^A Q_C`, the operations of `M` and `P` vanishing
from some arity on, the operations of the type `A` module `(M ⊠ P) ⊠ Q` are those of
`M ⊠ (P ⊠ Q)`, under the identification of the row vectors `Z → Y → M` with the row vectors
`Y × Z → M`. -/
theorem typeABoxModule_typeABoxModule_act_apply (hdB : IsUngradedDGAlgebra dB)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hP : ∃ L, ∀ l, L ≤ l → P.coeff l = 0) (n : ℕ)
    (c : Fin n → C) (ψ : Z → Y → M) (z : Z) (y : Y) :
    (Q.typeABoxModule (P.typeABoxModule Mm hM)
        (P.exists_forall_ge_typeABoxModule_act_eq_zero Mm hM hP)).act n c ψ z y =
      ((P.boxTypeDA Q hdB hP).typeABoxModule Mm hM).act n c (fun p => ψ p.2 p.1) (y, z) := by
  rw [typeABoxModule_act, typeABoxModule_act, P.typeABoxAct_typeABoxModule_apply Q Mm hdB hM hP]

end Module

/-! ### Associativity of box tensor products of type `DA` bimodules -/

section Bimodule

variable {D : Type*} [Ring D] [Algebra R D] {dD : D →ₗ[R] D} {U : Type*} {ιC : U → C}
  {V : Type*} [Fintype V] [DecidableEq V] (W : TypeDAStructure dD dC ιC V) [CharP R 2]

/-- **Associativity `(P ⊠ Q) ⊠ W = P ⊠ (Q ⊠ W)` of type `DA` bimodules.** For type `DA` bimodules
`^B P_A`, `^A Q_C` and `^C W_D`, the operations of `P` and `Q` vanishing from some arity on, the
coefficient matrix `δ_n(d₁, …, dₙ)` of `(P ⊠ Q) ⊠ W` from `(y ⊗ z) ⊗ v` to `(y' ⊗ z') ⊗ v'` is
that of `P ⊠ (Q ⊠ W)` from `y ⊗ (z ⊗ v)` to `y' ⊗ (z' ⊗ v')`. Both are read on the unit rows of
the type `A` modules `(B ⊠ (P ⊠ Q)) ⊠ W` and `(B ⊠ P) ⊠ (Q ⊠ W)`, and
`B ⊠ (P ⊠ Q) = (B ⊠ P) ⊠ Q`. -/
theorem boxTypeDACoeff_boxTypeDA (hdA : IsUngradedDGAlgebra dA) (hdB : IsUngradedDGAlgebra dB)
    (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hQ : ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) (n : ℕ)
    (d : Fin n → D) (y y' : Y) (z z' : Z) (v v' : V) :
    (P.boxTypeDA Q hdB hP).boxTypeDACoeff W hdB n d ((y, z), v) ((y', z'), v') =
      P.boxTypeDACoeff (Q.boxTypeDA W hdA hQ) hdB n d (y, (z, v)) (y', (z', v')) := by
  have hB := hdB.isUngradedDGRightModule
  have hBP := P.exists_forall_ge_boxModule_act_eq_zero hB hP
  obtain ⟨K, hK⟩ := Q.exists_forall_ge_typeABoxModule_act_eq_zero (P.boxModule hB) hBP hQ
  -- The identification of the row vectors of `(B ⊠ P) ⊠ Q` with those of `B ⊠ (P ⊠ Q)`.
  let e : (Z → Y → B) ≃ₗ[R] Y × Z → B :=
    (LinearEquiv.curry R B Z Y).symm.trans (LinearEquiv.funCongrLeft R B (Equiv.prodComm Y Z))
  have he (ψ : Z → Y → B) : e ψ = fun p => ψ p.2 p.1 := rfl
  rw [boxTypeDACoeff_apply, boxTypeDACoeff_apply]
  -- Pass from `B ⊠ (P ⊠ Q)` to `(B ⊠ P) ⊠ Q`.
  have hrow : (fun v₀ (p : Y × Z) =>
      Pi.single (M := fun _ : (Y × Z) × V => B) ((y, z), v) 1 (p, v₀)) =
        fun v₀ => e fun z₀ y₀ => Pi.single (M := fun _ : (Y × Z) × V => B) ((y, z), v) 1
          ((y₀, z₀), v₀) := rfl
  rw [hrow, W.typeABoxAct_map _ ((P.boxTypeDA Q hdB hP).boxModule hB) e
    (fun m b ψ => by
      funext p
      rw [he, ← P.typeABoxModule_boxModule_act_apply Q hdB hB hP]
      rfl) hK, he]
  beta_reduce
  rw [Q.typeABoxAct_typeABoxModule_apply W (P.boxModule hB) hdA hBP hQ]
  -- The two unit rows agree once the generators are regrouped.
  have hrow' : (fun (q : Z × V) (u : Y) =>
      Pi.single (M := fun _ : (Y × Z) × V => B) ((y, z), v) 1 ((u, q.1), q.2)) =
      fun q u => Pi.single (M := fun _ : Y × (Z × V) => B) (y, (z, v)) 1 (u, q) := by
    funext q u
    simp only [Pi.single_apply, Prod.ext_iff, and_assoc]
  rw [hrow']

end Bimodule

end TypeDAStructure

end TauCeti
