/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Hom
import TauCeti.Data.Fin.Crossing
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The homomorphism `P ⊠ g` induced on box tensor products in the second factor

For type `DA` bimodules `^B P_A`, `^A Q_C` and `^A Q'_C` over a ring of characteristic two, the
operations of `P` vanishing from some arity on, a homomorphism `g : Q → Q'` (`TauCeti.TypeDAHom`)
induces a homomorphism `P ⊠ g` from the box tensor product `P ⊠ Q` to `P ⊠ Q'`
(`TauCeti.TypeDAStructure.boxTypeDA`). This is the action of `P ⊠ –` on homomorphisms in the
second factor; the first factor is `TauCeti.LowDimTopology.Bordered.TypeDA.Box.Hom`.

* **Boxing a mapping cone.** The mapping cone of `g` (`TauCeti.TypeDAHom.cone`) is the type `DA`
  bimodule on `Z ⊕ Z'` with the coefficient matrices `fromBlocks δₙ gₙ 0 δ'ₙ`, so its block matrix
  has the blocks of `Q` and `Q'` on the diagonal, those of `g` in the corner and none from `Z'` to
  `Z` (`TauCeti.TypeDAHom.blockMatrix_cone_inl_inl` and its companions). The coefficients of
  `P ⊠ cone g`, on the generators `Y × (Z ⊕ Z')`, are sums over paths of generators of the cone
  (`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum`). A path can never return from `Z'` to `Z`, so
  the paths from `Z` to `Z` stay in `Z`, those from `Z'` to `Z'` stay in `Z'`, and there are none
  from `Z'` to `Z`: the diagonal blocks of `P ⊠ cone g` are `P ⊠ Q` and `P ⊠ Q'`, and its lower
  corner vanishes (`TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inl_inl`,
  `TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inr_inr`,
  `TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inr_inl`).
* **The homomorphism `P ⊠ g`** (`TauCeti.TypeDAStructure.boxTypeDAHom`) is therefore the corner of
  `P ⊠ cone g`, a homomorphism by `TauCeti.TypeDAHom.ofCorner`, and `P ⊠ cone g` is, up to the
  relabelling `Y × (Z ⊕ Z') ≃ (Y × Z) ⊕ (Y × Z')`, the mapping cone of `P ⊠ g`
  (`TauCeti.TypeDAStructure.boxTypeDACoeff_cone_eq_cone_coeff`). Its coefficient from `(y, z)` to
  `(y', z')` is the sum, over the cuts of `c₁, …, cₙ` into consecutive blocks and the paths of
  generators of the cone from `z` to `z'` along them, of the operation of `P` on the entries of
  the block matrix of the cone (`TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`). Only the
  paths crossing from `Z` to `Z'` in exactly one step contribute: at that step the operation of
  `P` reads a coefficient of `g`, and elsewhere coefficients of `Q` and `Q'`. This is the
  formula `δ¹_{k+1}(y, δ_Q, …, δ_Q, g, δ_{Q'}, …, δ_{Q'})` of Lipshitz, Ozsváth and Thurston.
* **Sums.** Since the operations of `P` are multilinear and only one input of each contributing
  term involves `g`, `P ⊠ (g₁ + g₂) = P ⊠ g₁ + P ⊠ g₂`
  (`TauCeti.TypeDAStructure.boxTypeDAHom_add`) and `P ⊠ 0 = 0`
  (`TauCeti.TypeDAStructure.boxTypeDAHom_zero`).
* **The identity.** If `P` is strictly unital (`TauCeti.TypeDAStructure.IsStrictlyUnital`) and the
  idempotents `ιA s` are idempotent cycles, `P ⊠ id` is the diagonal matrix of the idempotents
  `ιB (idem y)` on the generators `(y, z)` with `idemA y = idem z`, and zero on the others
  (`TauCeti.TypeDAStructure.IsStrictlyUnital.boxTypeDAHom_id_coeff_apply`): the identity has only
  the coefficient `ιA (idem z)` of length zero, an operation of `P` with an idempotent input
  vanishes unless it is `δ¹₂`, and `δ¹₂(y, ιA s)` is `ιB (idem y) ⊗ y` or zero. So `P ⊠ id` is the
  identity on the generators with matching idempotents, which span the box tensor product
  `P ⊠_I Q` over the idempotents (`TauCeti.TypeDAStructure.boxTensorTypeDA`), and zero on the
  others, as for type `D` structures
  (`TauCeti.TypeDAStructure.IsStrictlyUnital.boxMorphism_idMorphism_apply`).

## Main definitions

* `TauCeti.TypeDAStructure.boxTypeDAHom`: the homomorphism `P ⊠ g` from `P ⊠ Q` to `P ⊠ Q'`.

## Main results

* `TauCeti.TypeDAStructure.boxTypeDACoeff_cone_eq_cone_coeff`: `P ⊠ cone g` is the mapping cone of
  `P ⊠ g`.
* `TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`: the coefficients of `P ⊠ g` as sums over
  cuts and paths.
* `TauCeti.TypeDAStructure.boxTypeDAHom_add` and `TauCeti.TypeDAStructure.boxTypeDAHom_zero`:
  `P ⊠ –` is additive.
* `TauCeti.TypeDAStructure.IsStrictlyUnital.boxTypeDAHom_id_coeff_apply`: `P ⊠ id` for strictly
  unital `P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `DA` bimodules and the morphisms they induce).
-/

public section

open Finset

namespace TauCeti

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Z Z' : Type*}

namespace TypeDAHom

/-! ### The block matrix of a mapping cone -/

section BlockMatrix

variable [Fintype Z] [Fintype Z'] {Q : TypeDAStructure dC dA ιA Z}
  {Q' : TypeDAStructure dC dA ιA Z'} (g : TypeDAHom Q Q') {n : ℕ} (c : Fin n → C)
  (x x' : Fin (n + 1))

/-- The block matrix of the mapping cone of `g` has the block matrix of `Q` on the generators of
`Q`. -/
@[simp]
theorem blockMatrix_cone_inl_inl (z z₁ : Z) :
    g.cone.blockMatrix c x x' (.inl z) (.inl z₁) = Q.blockMatrix c x x' z z₁ := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- The block matrix of the mapping cone of `g` has the block matrix of `Q'` on the generators of
`Q'`. -/
@[simp]
theorem blockMatrix_cone_inr_inr (z' z₁' : Z') :
    g.cone.blockMatrix c x x' (.inr z') (.inr z₁') = Q'.blockMatrix c x x' z' z₁' := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- The block matrix of the mapping cone of `g` has no entries from the generators of `Q'` to
those of `Q`. -/
@[simp]
theorem blockMatrix_cone_inr_inl (z' : Z') (z : Z) :
    g.cone.blockMatrix c x x' (.inr z') (.inl z) = 0 := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- The block matrix of the mapping cone of `g`, from the generators of `Q` to those of `Q'`: the
coefficients of `g` on the blocks of inputs on and above the diagonal, and zero below it. -/
theorem blockMatrix_cone_inl_inr (z : Z) (z' : Z') :
    g.cone.blockMatrix c x x' (.inl z) (.inr z') = if h : (x : ℕ) ≤ x' then
      g.coeff ((x' : ℕ) - x) (fun l => c ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) z z'
    else 0 := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- Off the corner from `Z` to `Z'`, the block matrix of the mapping cone of `g` does not depend
on `g`. -/
private theorem blockMatrix_cone_eq_of_not {g₁ g₂ : TypeDAHom Q Q'} {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) {u v : Z ⊕ Z'} (h : ¬(u.isLeft ∧ v.isRight)) :
    g₁.cone.blockMatrix c x x' u v = g₂.cone.blockMatrix c x x' u v := by
  rcases u with u | u <;> rcases v with v | v <;> simp_all

/-- In the corner from `Z` to `Z'`, the block matrix of the mapping cone is additive in the
homomorphism. -/
private theorem blockMatrix_cone_add_of {g₁ g₂ : TypeDAHom Q Q'} {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) {u v : Z ⊕ Z'} (h : u.isLeft ∧ v.isRight) :
    (g₁ + g₂).cone.blockMatrix c x x' u v =
      g₁.cone.blockMatrix c x x' u v + g₂.cone.blockMatrix c x x' u v := by
  obtain ⟨a, rfl⟩ := Sum.isLeft_iff.mp h.1
  obtain ⟨b, rfl⟩ := Sum.isRight_iff.mp h.2
  simp only [blockMatrix_cone_inl_inr]
  split_ifs <;> simp

end BlockMatrix

section IdentityBlock

variable [Fintype Z] [DecidableEq Z] [CharP R 2] (Q : TypeDAStructure dC dA ιA Z)
  (hι : ∀ s, IsIdempotentElem (ιA s)) (hdι : ∀ s, dA (ιA s) = 0)

/-- The block matrix of the mapping cone of the identity, from the generators of the source to
those of the target, has entries `0` or an idempotent `ιA s`: the identity has only the diagonal
coefficient of length zero. -/
private theorem blockMatrix_cone_id_inl_inr_eq_zero_or {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) (z z' : Z) :
    (id Q hι hdι).cone.blockMatrix c x x' (.inl z) (.inr z') = 0 ∨
      ∃ s, (id Q hι hdι).cone.blockMatrix c x x' (.inl z) (.inr z') = ιA s := by
  rw [blockMatrix_cone_inl_inr]
  split_ifs
  · rw [id_coeff_apply]
    split_ifs
    · rw [Matrix.diagonal_apply]
      split_ifs
      exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
    · exact Or.inl rfl
  · exact Or.inl rfl

end IdentityBlock

end TypeDAHom

/-! ### Paths of generators of a mapping cone -/

/-- A path of generators of a mapping cone either steps back from the target block to the source
block, or never leaves the target block once it has entered it. -/
private theorem exists_isRight_castSucc_and_isLeft_succ_or_monotone {k : ℕ}
    (w : Fin (k + 1) → Z ⊕ Z') :
    (∃ t : Fin k, (w t.castSucc).isRight ∧ (w t.succ).isLeft) ∨
      Monotone fun m => (w m).isRight := by
  by_cases h : ∃ t : Fin k, (w t.castSucc).isRight ∧ (w t.succ).isLeft
  · exact Or.inl h
  · refine Or.inr (Fin.monotone_iff_le_succ.mpr fun t => ?_)
    push Not at h
    have ht := h t
    revert ht
    cases (w t.castSucc).isRight <;> cases hs : (w t.succ).isRight <;>
      simp [← Sum.not_isRight, hs]

/-- A path of generators of a mapping cone from the source block to the target block has a step
from the source block to the target block. -/
private theorem exists_isLeft_castSucc_and_isRight_succ {k : ℕ} (w : Fin (k + 1) → Z ⊕ Z')
    (h₀ : (w 0).isLeft) (hk : (w (Fin.last k)).isRight) :
    ∃ t : Fin k, (w t.castSucc).isLeft ∧ (w t.succ).isRight := by
  obtain ⟨t, h₁, h₂⟩ := Fin.exists_castSucc_le_and_lt_succ (fun m => (w m).isRight) (c := false)
    (Bool.le_iff_imp.mpr fun h => absurd h (Sum.not_isRight.mpr h₀)) (Bool.lt_iff.mpr ⟨rfl, hk⟩)
  exact ⟨t, Sum.not_isRight.mp fun h => Bool.false_ne_true (Bool.le_iff_imp.mp h₁ h),
    (Bool.lt_iff.mp h₂).2⟩

/-- A generator of a mapping cone that is not in the target block is in the source block. -/
private theorem exists_eq_inl_of_isRight_le_false {u : Z ⊕ Z'} (h : u.isRight ≤ false) :
    ∃ a, u = .inl a := by
  rcases u with a | a <;> simp_all [Bool.le_iff_imp]

/-- A generator of a mapping cone that is in the target block is a generator of the target. -/
private theorem exists_eq_inr_of_true_le_isRight {u : Z ⊕ Z'} (h : true ≤ u.isRight) :
    ∃ b, u = .inr b := by
  rcases u with a | a <;> simp_all [Bool.le_iff_imp]

namespace TypeDAStructure

variable [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  [CharP R 2] (P : TypeDAStructure dA dB ιB Y) (hdB : IsUngradedDGAlgebra dB)
  (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {Q : TypeDAStructure dC dA ιA Z}
  {Q' : TypeDAStructure dC dA ιA Z'} (g : TypeDAHom Q Q')

/-! ### The box tensor product of a mapping cone -/

section ConeBlocks

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- An operation of `P` vanishes on the entries of the block matrix of a mapping cone along a path
of generators that steps back from the target block to the source block. -/
private theorem coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft {n k : ℕ} (c : Fin n → C)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z') (t : Fin k)
    (ht₁ : (w t.castSucc).isRight) (ht₂ : (w t.succ).isLeft) :
    P.coeff k (fun t => g.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      0 := by
  obtain ⟨a, ha⟩ := Sum.isRight_iff.mp ht₁
  obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp ht₂
  exact MultilinearMap.map_coord_zero _ t (by simp [ha, hb])

include hP in
/-- **The block of `P ⊠ cone g` on the generators of `P ⊠ Q` is `P ⊠ Q`**: a path of generators of
the cone from `Z` to `Z` either stays in `Z` or steps back from `Z'` to `Z`, where the block matrix
of the cone vanishes. -/
theorem boxTypeDACoeff_cone_inl_inl (n : ℕ) (c : Fin n → C) (y y₁ : Y) (z z₁ : Z) :
    P.boxTypeDACoeff g.cone hdB n c (y, .inl z) (y₁, .inl z₁) =
      P.boxTypeDACoeff Q hdB n c (y, z) (y₁, z₁) := by
  obtain ⟨K, hK⟩ := hP
  rw [boxTypeDACoeff_eq_sum P _ hdB hK, boxTypeDACoeff_eq_sum P _ hdB hK]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  -- Reindex the paths in `Z` as the paths in `Z ⊕ Z'` through `Z` alone.
  refine (Fintype.sum_of_injective (fun v => Sum.inl ∘ v)
    (fun v v' h => funext fun m => Sum.inl_injective (congrFun h m)) _ _ (fun w hw => ?_)
    (fun v => by simp)).symm
  split_ifs with hc
  · rcases exists_isRight_castSucc_and_isLeft_succ_or_monotone w with ⟨t, ht₁, ht₂⟩ | hmono
    · rw [P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft g c x w t ht₁ ht₂,
        Matrix.zero_apply]
    · -- A path that never steps back and ends in `Z` stays in `Z`.
      refine absurd ?_ hw
      have hleft (m : Fin (k + 1)) : ∃ a, w m = .inl a := by
        have := hmono (Fin.le_last m)
        simp only [hc.2.2.2, Sum.isRight_inl] at this
        exact exists_eq_inl_of_isRight_le_false this
      choose v hv using hleft
      exact ⟨v, funext fun m => (hv m).symm⟩
  · rfl

include hP in
/-- **The block of `P ⊠ cone g` on the generators of `P ⊠ Q'` is `P ⊠ Q'`**: a path of generators
of the cone from `Z'` to `Z'` either stays in `Z'` or steps back from `Z'` to `Z`, where the block
matrix of the cone vanishes. -/
theorem boxTypeDACoeff_cone_inr_inr (n : ℕ) (c : Fin n → C) (y y₁ : Y) (z' z₁' : Z') :
    P.boxTypeDACoeff g.cone hdB n c (y, .inr z') (y₁, .inr z₁') =
      P.boxTypeDACoeff Q' hdB n c (y, z') (y₁, z₁') := by
  obtain ⟨K, hK⟩ := hP
  rw [boxTypeDACoeff_eq_sum P _ hdB hK, boxTypeDACoeff_eq_sum P _ hdB hK]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  -- Reindex the paths in `Z'` as the paths in `Z ⊕ Z'` through `Z'` alone.
  refine (Fintype.sum_of_injective (fun v => Sum.inr ∘ v)
    (fun v v' h => funext fun m => Sum.inr_injective (congrFun h m)) _ _ (fun w hw => ?_)
    (fun v => by simp)).symm
  split_ifs with hc
  · rcases exists_isRight_castSucc_and_isLeft_succ_or_monotone w with ⟨t, ht₁, ht₂⟩ | hmono
    · rw [P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft g c x w t ht₁ ht₂,
        Matrix.zero_apply]
    · -- A path that never steps back and starts in `Z'` stays in `Z'`.
      refine absurd ?_ hw
      have hright (m : Fin (k + 1)) : ∃ a, w m = .inr a := by
        have := hmono (Fin.zero_le m)
        simp only [hc.2.2.1, Sum.isRight_inr] at this
        exact exists_eq_inr_of_true_le_isRight this
      choose v hv using hright
      exact ⟨v, funext fun m => (hv m).symm⟩
  · rfl

include hP in
/-- **`P ⊠ cone g` has no coefficients from the generators of `P ⊠ Q'` to those of `P ⊠ Q`**: a
path of generators of the cone from `Z'` to `Z` steps back from `Z'` to `Z`, where the block matrix
of the cone vanishes. -/
theorem boxTypeDACoeff_cone_inr_inl (n : ℕ) (c : Fin n → C) (y y₁ : Y) (z' : Z') (z₁ : Z) :
    P.boxTypeDACoeff g.cone hdB n c (y, .inr z') (y₁, .inl z₁) = 0 := by
  obtain ⟨K, hK⟩ := hP
  rw [boxTypeDACoeff_eq_sum P _ hdB hK]
  refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => sum_eq_zero fun w _ => ?_
  split_ifs with hc
  · rcases exists_isRight_castSucc_and_isLeft_succ_or_monotone w with ⟨t, ht₁, ht₂⟩ | hmono
    · rw [P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft g c x w t ht₁ ht₂,
        Matrix.zero_apply]
    · have := hmono (Fin.zero_le (Fin.last k))
      simp [hc.2.2.1, hc.2.2.2, Bool.le_iff_imp] at this
  · rfl

end ConeBlocks

/-! ### The homomorphism `P ⊠ g` -/

section Hom

/-- **The homomorphism `P ⊠ g` induced on box tensor products of type `DA` bimodules** by a
homomorphism `g : Q → Q'` in the second factor, from `P ⊠ Q` to `P ⊠ Q'`, for `P` with operations
vanishing from some arity on. It is the corner of the box tensor product of `P` with the mapping
cone of `g`, whose diagonal blocks are `P ⊠ Q` and `P ⊠ Q'`; its coefficients are the sums over
cuts and paths of `TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`. -/
noncomputable def boxTypeDAHom : TypeDAHom (P.boxTypeDA Q hdB hP) (P.boxTypeDA Q' hdB hP) :=
  TypeDAHom.ofCorner (P.boxTypeDA g.cone hdB hP) (Equiv.prodSumDistrib Y Z Z').symm
    (fun _ => by simp) (fun _ => by simp)
    (fun n c p p₁ => by simpa using P.boxTypeDACoeff_cone_inl_inl hdB hP g n c p.1 p₁.1 p.2 p₁.2)
    (fun n c p p₁ => by simpa using P.boxTypeDACoeff_cone_inr_inr hdB hP g n c p.1 p₁.1 p.2 p₁.2)

/-- The coefficients of `P ⊠ g` are the corner of `P ⊠ cone g`. -/
theorem boxTypeDAHom_coeff_apply (n : ℕ) (c : Fin n → C) (p : Y × Z) (q : Y × Z') :
    (P.boxTypeDAHom hdB hP g).coeff n c p q =
      P.boxTypeDACoeff g.cone hdB n c (p.1, .inl p.2) (q.1, .inr q.2) := by
  simp [boxTypeDAHom]

/-- **`P ⊠ cone g` is the mapping cone of `P ⊠ g`**, up to the relabelling
`(Y × Z) ⊕ (Y × Z') ≃ Y × (Z ⊕ Z')` of the generators: boxing with `P` commutes with mapping
cones. -/
theorem boxTypeDACoeff_cone_eq_cone_coeff (n : ℕ) (c : Fin n → C) (i j : (Y × Z) ⊕ (Y × Z')) :
    P.boxTypeDACoeff g.cone hdB n c ((Equiv.prodSumDistrib Y Z Z').symm i)
        ((Equiv.prodSumDistrib Y Z Z').symm j) =
      (P.boxTypeDAHom hdB hP g).cone.coeff n c i j := by
  rcases i with ⟨y, z⟩ | ⟨y, z'⟩ <;> rcases j with ⟨y₁, z₁⟩ | ⟨y₁, z₁'⟩
  · simpa using P.boxTypeDACoeff_cone_inl_inl hdB hP g n c y y₁ z z₁
  · simp [boxTypeDAHom_coeff_apply]
  · simpa using P.boxTypeDACoeff_cone_inr_inl hdB hP g n c y y₁ z' z₁
  · simpa using P.boxTypeDACoeff_cone_inr_inr hdB hP g n c y y₁ z' z₁'

/-- **The coefficients of `P ⊠ g` as sums over cuts and paths.** If the operations of `P` vanish
from arity `K` on, the coefficient of `P ⊠ g` on `c₁, …, cₙ` from `(y, z)` to `(y', z')` is the
sum, over the lengths `k < K`, the paths `0 = x₀ → x₁ → ⋯ → x_k = n` and the paths
`inl z = w₀ → w₁ → ⋯ → w_k = inr z'` of generators of the mapping cone of `g`, of the entry from
`y` to `y'` of `δ_k` of `P` on the entries from `wₜ` to `wₜ₊₁` of the block matrix of the cone from
`xₜ` to `xₜ₊₁`. Only the paths crossing from `Z` to `Z'` in exactly one step contribute, the
block matrix of the cone giving a coefficient of `g` at that step and coefficients of `Q` and `Q'`
before and after it (`TauCeti.TypeDAHom.blockMatrix_cone_inl_inl` and its companions). -/
theorem boxTypeDAHom_coeff_eq_sum {K : ℕ} (hK : ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ)
    (c : Fin n → C) (p : Y × Z) (q : Y × Z') :
    (P.boxTypeDAHom hdB hP g).coeff n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z ⊕ Z',
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = .inl p.2 ∧ w (Fin.last k) = .inr q.2 then
          P.coeff k
            (fun t => g.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  rw [boxTypeDAHom_coeff_apply, boxTypeDACoeff_eq_sum P _ hdB hK]

end Hom

/-! ### Sums -/

section Add

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- Along a path of generators of mapping cones from `Z` to `Z'`, the operation of `P` on the
entries of the block matrix is additive in the homomorphism: either the path steps back from `Z'`
to `Z` and all three operations vanish, or it crosses from `Z` to `Z'` in exactly one step, the
only input that depends on the homomorphism. -/
private theorem coeff_blockMatrix_cone_add (g₁ g₂ : TypeDAHom Q Q') {n k : ℕ} (c : Fin n → C)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z') (h₀ : (w 0).isLeft)
    (hk : (w (Fin.last k)).isRight) :
    P.coeff k (fun t =>
        (g₁ + g₂).cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      P.coeff k (fun t =>
          g₁.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) +
        P.coeff k (fun t =>
          g₂.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) := by
  by_cases hback : ∃ t : Fin k, (w t.castSucc).isRight ∧ (w t.succ).isLeft
  · -- A step back from `Z'` to `Z`.
    obtain ⟨t, ht₁, ht₂⟩ := hback
    rw [P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft _ c x w t ht₁ ht₂,
      P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft _ c x w t ht₁ ht₂,
      P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft _ c x w t ht₁ ht₂, add_zero]
  push Not at hback
  obtain ⟨t₀, ht₀, huniq⟩ := Fin.existsUnique_isLeft_castSucc_and_isRight_succ w h₀ hk
    fun t h => by simpa using hback t h
  -- The single crossing step `t₀`: the inputs at the other steps do not depend on the
  -- homomorphism, and the input at `t₀` is additive in it.
  set a := fun t : Fin k =>
    g₁.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)
  have hsum : (fun t : Fin k =>
      (g₁ + g₂).cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      Function.update a t₀
        (a t₀ + g₂.cone.blockMatrix c (x t₀.castSucc) (x t₀.succ) (w t₀.castSucc)
          (w t₀.succ)) := by
    funext t
    by_cases ht : t = t₀
    · subst ht
      rw [Function.update_self, TypeDAHom.blockMatrix_cone_add_of c _ _ ht₀]
    · rw [Function.update_of_ne ht,
        TypeDAHom.blockMatrix_cone_eq_of_not c _ _ fun h => ht (huniq t h)]
  have h₂ : (fun t : Fin k =>
      g₂.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      Function.update a t₀
        (g₂.cone.blockMatrix c (x t₀.castSucc) (x t₀.succ) (w t₀.castSucc) (w t₀.succ)) := by
    funext t
    by_cases ht : t = t₀
    · subst ht
      rw [Function.update_self]
    · rw [Function.update_of_ne ht,
        TypeDAHom.blockMatrix_cone_eq_of_not c _ _ fun h => ht (huniq t h)]
  rw [hsum, h₂, MultilinearMap.map_update_add, Function.update_eq_self]

include hP in
/-- **`P ⊠ –` is additive**: `P ⊠ (g₁ + g₂) = P ⊠ g₁ + P ⊠ g₂`. -/
theorem boxTypeDAHom_add (g₁ g₂ : TypeDAHom Q Q') :
    P.boxTypeDAHom hdB hP (g₁ + g₂) = P.boxTypeDAHom hdB hP g₁ + P.boxTypeDAHom hdB hP g₂ := by
  obtain ⟨K, hK⟩ := hP
  ext n c p q
  rw [TypeDAHom.add_coeff, add_apply, Matrix.add_apply, boxTypeDAHom_coeff_eq_sum P _ _ _ hK,
    boxTypeDAHom_coeff_eq_sum P _ _ _ hK, boxTypeDAHom_coeff_eq_sum P _ _ _ hK,
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hc
  · rw [P.coeff_blockMatrix_cone_add g₁ g₂ c x w (by simp [hc.2.2.1]) (by simp [hc.2.2.2]),
      Matrix.add_apply]
  · rw [add_zero]

include hP in
/-- **`P ⊠ 0 = 0`**: along each path of generators of the mapping cone of `0` from `Z` to `Z'`,
the block matrix vanishes at a step crossing from `Z` to `Z'`. -/
@[simp]
theorem boxTypeDAHom_zero : P.boxTypeDAHom hdB hP (0 : TypeDAHom Q Q') = 0 := by
  obtain ⟨K, hK⟩ := hP
  ext n c p q
  rw [TypeDAHom.zero_coeff, zero_apply, Matrix.zero_apply, boxTypeDAHom_coeff_eq_sum P _ _ _ hK]
  refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => sum_eq_zero fun w _ => ?_
  split_ifs with hc
  · obtain ⟨t, ht₁, ht₂⟩ := exists_isLeft_castSucc_and_isRight_succ w (by simp [hc.2.2.1])
      (by simp [hc.2.2.2])
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp ht₁
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp ht₂
    rw [MultilinearMap.map_coord_zero _ t (by
      simp only [ha, hb, TypeDAHom.blockMatrix_cone_inl_inr, TypeDAHom.zero_coeff, zero_apply,
        Matrix.zero_apply, dite_eq_ite, ite_self]), Matrix.zero_apply]
  · rfl

end Add

/-! ### The identity -/

section Identity

variable [DecidableEq T] {idemA : Y → T} (hι : ∀ s, IsIdempotentElem (ιA s))
  (hdι : ∀ s, dA (ιA s) = 0)

include hP in
/-- **`P ⊠ id` for a strictly unital bimodule.** If `P` is strictly unital with right idempotents
`idemA` and the idempotents `ιA s` are idempotent cycles, the coefficient of `P ⊠ id` on
`c₁, …, cₙ` from `(y, z)` to `(y', z')` is `ιB (idem y)` when `n = 0`, the two generators agree
and `idemA y = idem z`, and `0` otherwise. A path of generators of the mapping cone of the identity
crosses to the target in a step whose entry is `0` or an idempotent `ιA s`, which the operations
`δ¹_{k+1}` of `P` with `k ≥ 2` annihilate; only the single step through `δ¹₂(y, ιA (idem z))`
survives. So `P ⊠ id` is the identity on the generators with matching idempotents. -/
theorem IsStrictlyUnital.boxTypeDAHom_id_coeff_apply (hPu : P.IsStrictlyUnital ιA idemA) (n : ℕ)
    (c : Fin n → C) (p q : Y × Z) :
    (P.boxTypeDAHom hdB hP (TypeDAHom.id Q hι hdι)).coeff n c p q =
      if n = 0 ∧ p = q ∧ idemA p.1 = Q.idem p.2 then ιB (P.idem p.1) else 0 := by
  obtain ⟨K, hK⟩ := hP
  rw [boxTypeDAHom_coeff_eq_sum P hdB _ _ (K := K + 2) (fun k hk => hK k (by omega)),
    sum_eq_single 1 (fun k _ hk1 => ?_) (by simp)]
  · -- The single step from `inl z` to `inr z'`, through the whole tuple `c`.
    set x₀ : Fin 2 → Fin (n + 1) := ![0, Fin.last n]
    set w₀ : Fin 2 → Z ⊕ Z := ![.inl p.2, .inr q.2]
    rw [Fintype.sum_eq_single x₀ fun x hx => sum_eq_zero fun w _ => ite_eq_right_iff.mpr
        fun h => absurd (funext fun t => by fin_cases t; exacts [h.1, h.2.1]) hx,
      Fintype.sum_eq_single w₀ fun w hw => ite_eq_right_iff.mpr
        fun h => absurd (funext fun t => by fin_cases t; exacts [h.2.2.1, h.2.2.2]) hw,
      ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
    obtain ⟨y, z⟩ := p
    obtain ⟨y', z'⟩ := q
    have hstep : (fun t : Fin 1 => (TypeDAHom.id Q hι hdι).cone.blockMatrix c (x₀ t.castSucc)
        (x₀ t.succ) (w₀ t.castSucc) (w₀ t.succ)) =
        fun _ => if n = 0 ∧ z = z' then ιA (Q.idem z) else 0 := by
      funext t
      rw [Fin.fin_one_eq_zero t]
      simp only [x₀, w₀, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [TypeDAHom.blockMatrix_cone_inl_inr, dite_eq_left (by simp), TypeDAHom.id_coeff_apply]
      by_cases hn : n = 0
      · subst hn
        simp [Matrix.diagonal_apply]
      · simp [hn]
    rw [hstep]
    by_cases h : n = 0 ∧ z = z'
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true, hPu.coeff_one_apply, true_and, Prod.mk.injEq, and_true]
    · rw [ite_eq_right h, MultilinearMap.map_coord_zero _ 0 rfl, Matrix.zero_apply,
        ite_eq_right fun h' => h ⟨h'.1, congrArg Prod.snd h'.2.1⟩]
  · -- Paths of length `0` do not reach the target, and longer ones cross to it in a step whose
    -- entry is `0` or an idempotent input of `δ¹_{k+1}` with `k ≥ 2`.
    refine sum_eq_zero fun x _ => sum_eq_zero fun w _ => ite_eq_right_iff.mpr fun hc => ?_
    obtain ⟨t, ht₁, ht₂⟩ := exists_isLeft_castSucc_and_isRight_succ w (by simp [hc.2.2.1])
      (by simp [hc.2.2.2])
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp ht₁
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp ht₂
    have hk2 : 2 ≤ k := by
      have := t.isLt
      omega
    rcases TypeDAHom.blockMatrix_cone_id_inl_inr_eq_zero_or Q hι hdι c (x t.castSucc) (x t.succ)
      a b with h0 | ⟨s, hs⟩
    · rw [MultilinearMap.map_coord_zero _ t (by simpa [ha, hb] using h0), Matrix.zero_apply]
    · rw [hPu.coeff_eq_zero hk2 _ t s (by simpa [ha, hb] using hs), Matrix.zero_apply]

end Identity

end TypeDAStructure

end TauCeti
