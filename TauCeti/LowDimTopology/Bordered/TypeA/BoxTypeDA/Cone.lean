/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Hom
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The block matrix of a mapping cone

For a homomorphism `g : Q → Q'` of type `DA` bimodules (`TauCeti.TypeDAHom`), the mapping cone of
`g` (`TauCeti.TypeDAHom.cone`) is the type `DA` bimodule on `Z ⊕ Z'` with the coefficient matrices
`fromBlocks δₙ gₙ 0 δ'ₙ`. This file computes the blocks of its block matrix
(`TauCeti.TypeDAStructure.blockMatrix`), which the box tensor products `M ⊠ cone g` and
`P ⊠ cone g` sum along paths of generators: the block matrices of `Q` and `Q'` on the diagonal,
those of `g` in the corner from `Z` to `Z'` and none from `Z'` to `Z`.

Since a path from `Z` to `Z'` crosses from `Z` to `Z'` in exactly one step unless it steps back,
where the entries vanish, multilinear maps of the entries along such a path are additive in the
homomorphism (`TauCeti.TypeDAHom.map_blockMatrix_cone_add`). This gives the additivity of both
`M ⊠ –` and `P ⊠ –` on homomorphisms.

## Main results

* `TauCeti.TypeDAHom.blockMatrix_cone_inl_inl`, `TauCeti.TypeDAHom.blockMatrix_cone_inr_inr`,
  `TauCeti.TypeDAHom.blockMatrix_cone_inr_inl` and `TauCeti.TypeDAHom.blockMatrix_cone_inl_inr`:
  the blocks of the block matrix of a mapping cone.
* `TauCeti.TypeDAHom.map_blockMatrix_cone_add`: along a path from `Z` to `Z'`, multilinear maps of
  the entries of the block matrix of a mapping cone are additive in the homomorphism.
* `TauCeti.TypeDAHom.blockMatrix_cone_id_inl_inr_eq_zero_or`: the corner of the block matrix of the
  mapping cone of the identity has entries `0` or an idempotent.
* `TauCeti.TypeDAHom.blockMatrix_cone_id_inl_inr_zero_last`: on the whole tuple of inputs, that
  corner is the diagonal of idempotents when there are no inputs, and `0` otherwise.
* `TauCeti.TypeDAHom.map_blockMatrix_cone_id_eq_zero`: along a path from the source to the target
  of length other than one, multilinear maps vanishing on idempotent inputs vanish on the entries
  of the block matrix of the mapping cone of the identity.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (mapping cones of homomorphisms of type `DA` bimodules and the maps they induce on box tensor
  products).
-/

public section

namespace TauCeti

variable {R A C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
  {dA : A →ₗ[R] A} {dC : C →ₗ[R] C} {T : Type*} {ιA : T → A} {Z Z' : Type*}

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

/-- **Along a path from `Z` to `Z'`, a multilinear map of the entries of the block matrix of a
mapping cone is additive in the homomorphism.** Either the path steps back from `Z'` to `Z`, where
the entries vanish, or it crosses from `Z` to `Z'` in exactly one step, the only entry that depends
on the homomorphism. -/
theorem map_blockMatrix_cone_add {N : Type*} [AddCommGroup N] [Module R N] {k : ℕ}
    (Φ : MultilinearMap (RingHom.id R) (fun _ : Fin k => A) N) (g₁ g₂ : TypeDAHom Q Q') {n : ℕ}
    (c : Fin n → C) (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z')
    (h₀ : (w 0).isLeft) (hk : (w (Fin.last k)).isRight) :
    Φ (fun t => (g₁ + g₂).cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      Φ (fun t => g₁.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) +
        Φ (fun t => g₂.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) := by
  by_cases hback : ∃ t : Fin k, (w t.castSucc).isRight ∧ (w t.succ).isLeft
  · -- A step back from `Z'` to `Z`, where every block matrix of a mapping cone vanishes.
    obtain ⟨t, ht₁, ht₂⟩ := hback
    obtain ⟨a, ha⟩ := Sum.isRight_iff.mp ht₁
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp ht₂
    have h₀ (g : TypeDAHom Q Q') :
        Φ (fun t => g.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
          0 :=
      Φ.map_coord_zero t (by simp only [ha, hb, blockMatrix_cone_inr_inl])
    rw [h₀, h₀, h₀, add_zero]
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
      rw [Function.update_self, blockMatrix_cone_add_of c _ _ ht₀]
    · rw [Function.update_of_ne ht, blockMatrix_cone_eq_of_not c _ _ fun h => ht (huniq t h)]
  have h₂ : (fun t : Fin k =>
      g₂.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      Function.update a t₀
        (g₂.cone.blockMatrix c (x t₀.castSucc) (x t₀.succ) (w t₀.castSucc) (w t₀.succ)) := by
    funext t
    by_cases ht : t = t₀
    · subst ht
      rw [Function.update_self]
    · rw [Function.update_of_ne ht, blockMatrix_cone_eq_of_not c _ _ fun h => ht (huniq t h)]
  rw [hsum, h₂, MultilinearMap.map_update_add, Function.update_eq_self]

end BlockMatrix

section IdentityBlock

variable [Fintype Z] [DecidableEq Z] [CharP R 2] (Q : TypeDAStructure dC dA ιA Z)
  (hι : ∀ s, IsIdempotentElem (ιA s)) (hdι : ∀ s, dA (ιA s) = 0)

/-- The block matrix of the mapping cone of the identity, from the generators of the source to
those of the target, has entries `0` or an idempotent `ιA s`: the identity has only the diagonal
coefficient of length zero. -/
theorem blockMatrix_cone_id_inl_inr_eq_zero_or {n : ℕ} (c : Fin n → C)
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

/-- The block matrix of the mapping cone of the identity on the whole tuple of inputs, from a
generator `z` of the source to a generator `z'` of the target, is `ιA (idem z)` when there are no
inputs and `z = z'`, and `0` otherwise: the identity has only the diagonal coefficient of length
zero. -/
theorem blockMatrix_cone_id_inl_inr_zero_last {n : ℕ} (c : Fin n → C) (z z' : Z) :
    (id Q hι hdι).cone.blockMatrix c 0 (Fin.last n) (.inl z) (.inr z') =
      if n = 0 ∧ z = z' then ιA (Q.idem z) else 0 := by
  rw [blockMatrix_cone_inl_inr, dite_eq_left (by simp), id_coeff_apply]
  by_cases hn : n = 0
  · subst hn
    simp [Matrix.diagonal_apply]
  · simp [hn]

/-- **Along a path from the source to the target of length `k ≠ 1`, a multilinear map of the
entries of the block matrix of the mapping cone of the identity vanishes**, if it vanishes on
tuples of length at least two containing an idempotent. Such a path has length at least two, and
reads at its crossing step `0` or an idempotent. -/
theorem map_blockMatrix_cone_id_eq_zero {N : Type*} [AddCommGroup N] [Module R N] {k : ℕ}
    (Φ : MultilinearMap (RingHom.id R) (fun _ : Fin k => A) N)
    (hΦ : 2 ≤ k → ∀ (v : Fin k → A) (t : Fin k) (s : T), v t = ιA s → Φ v = 0) (hk : k ≠ 1)
    {n : ℕ} (c : Fin n → C) (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z)
    (h₀ : (w 0).isLeft) (hl : (w (Fin.last k)).isRight) :
    Φ (fun t => (id Q hι hdι).cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
      (w t.succ)) = 0 := by
  obtain ⟨t, ht₁, ht₂⟩ := Fin.exists_isLeft_castSucc_and_isRight_succ w h₀ hl
  obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp ht₁
  obtain ⟨b, hb⟩ := Sum.isRight_iff.mp ht₂
  have hk2 : 2 ≤ k := by
    have := t.isLt
    omega
  rcases blockMatrix_cone_id_inl_inr_eq_zero_or Q hι hdι c (x t.castSucc) (x t.succ) a b
    with h | ⟨s, h⟩
  · exact Φ.map_coord_zero t (by simp only [ha, hb, h])
  · exact hΦ hk2 _ t s (by simp only [ha, hb, h])

end IdentityBlock

end TypeDAHom

end TauCeti
