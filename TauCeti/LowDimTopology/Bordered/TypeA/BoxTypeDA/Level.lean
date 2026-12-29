/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA

/-!
# The box tensor product with a type `DA` bimodule that does not lower a level

Let `D` be a type `DA` bimodule and `ℓ` a level on its generators which the coefficients of `D`
never lower. The operations of the box tensor product `M ⊠ D` with a type `A` module `M`
(`TauCeti.TypeDAStructure.typeABoxAct`) are sums over paths of generators of `D`, and a path along
which the level drops contributes nothing
(`TauCeti.TypeDAStructure.apply_blockMatrix_eq_zero_of_not_monotone_comp`). So the operations of
`M ⊠ D` do not lower the level either, and between generators of `D` they only see the generators
whose levels lie in between.

A mapping cone of a homomorphism does not lower the level which is `0` on the source and `1` on the
target. For homomorphisms between mapping cones this reads off the blocks of the box tensor product
with their mapping cones, which carry the homotopies between composites
(`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.SecondFactor`).

As for the box tensor product itself, either the bimodules are left bounded
(`TauCeti.TypeDAStructure.IsLeftBounded`), with no condition on `M`, or the operations of `M` vanish
from some arity on.

## Main results

* `TauCeti.TypeDAStructure.typeABoxAct_apply_eq_zero_of_lt`: `M ⊠ D` does not lower a level that
  `D` does not lower.
* `TauCeti.TypeDAStructure.typeABoxAct_apply_eq_of_restrict`: the operations of `M ⊠ D` on an
  interval of levels of `D`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DA` bimodules, and their boundedness
  hypotheses).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {M : Type*} [AddCommGroup M]
  [Module R M] (Mm : UngradedAInfinityRightModule dB M) {V W : Type*} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {D : TypeDAStructure dA dB ιB V}

omit [DecidableEq V] [DecidableEq W] in
/-- The entries of the block matrix of `D` between the images of a map `e` along which the
coefficients of `D` are those of `D'` are the entries of the block matrix of `D'`. -/
theorem blockMatrix_apply_eq_of_restrict {e : W → V} {D' : TypeDAStructure dA dB ιB W}
    (hDD' : ∀ n a u u', D.coeff n a (e u) (e u') = D'.coeff n a u u') {n : ℕ} (a : Fin n → A)
    (x x' : Fin (n + 1)) (u u' : W) :
    D.blockMatrix a x x' (e u) (e u') = D'.blockMatrix a x x' u u' := by
  rw [blockMatrix_apply, blockMatrix_apply]
  split_ifs <;> simp [hDD']

variable {α : Type*} [LinearOrder α] (ℓ : V → α)
  (hD : ∀ n a v v', ℓ v' < ℓ v → D.coeff n a v v' = 0)
include hD

omit [DecidableEq V] in
/-- The entries of the block matrix of `D` vanish between generators of decreasing level `ℓ`, when
the coefficients of `D` do. -/
theorem blockMatrix_eq_zero_of_level_lt {n : ℕ} (a : Fin n → A) (x x' : Fin (n + 1)) {v v' : V}
    (h : ℓ v' < ℓ v) : D.blockMatrix a x x' v v' = 0 := by
  rw [blockMatrix_apply]
  split_ifs <;> simp [hD _ _ _ _ h]

omit [DecidableEq V] in
/-- **A path of generators lowering the level contributes nothing.** If the coefficients of `D`
never lower a level `ℓ`, a multilinear map of the entries of the block matrix of `D` along a path
`w` of generators vanishes unless `ℓ` weakly increases along `w`. -/
theorem apply_blockMatrix_eq_zero_of_not_monotone_comp {X : Type*} [AddCommGroup X] [Module R X]
    {n k : ℕ} (a : Fin n → A) (g : MultilinearMap (RingHom.id R) (fun _ : Fin k => B) X)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → V) (hw : ¬Monotone (ℓ ∘ w)) :
    g (fun t => D.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) = 0 := by
  rw [Fin.monotone_iff_le_succ] at hw
  push Not at hw
  obtain ⟨t, ht⟩ := hw
  exact g.map_coord_zero t (blockMatrix_eq_zero_of_level_lt ℓ hD a _ _ ht)

/-- **`M ⊠ D` does not lower a level that `D` does not lower.** Let `D` be left bounded or the
operations of `M` vanish from some arity on. If the coefficients of `D` never lower a level `ℓ`, the
component at `v` of an operation of `M ⊠ D` on a row vector `φ` vanishes when `φ` is supported on
generators of level higher than that of `v`: a path of generators from the support of `φ` to `v`
lowers the level. -/
theorem typeABoxAct_apply_eq_zero_of_lt (h : D.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (φ : V → M) (v : V) (hφ : ∀ v₀, φ v₀ ≠ 0 → ℓ v < ℓ v₀) :
    D.typeABoxAct Mm n a φ v = 0 := by
  obtain ⟨K, hK⟩ := D.exists_forall_ge_typeABoxAct_apply Mm h n
  rw [hK K le_rfl, Finset.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  rw [Finset.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_apply]
    refine sum_eq_zero fun w _ => ite_eq_right_iff.2 fun hwl => ?_
    by_cases h0 : φ (w 0) = 0
    · rw [h0, map_zero]
    rw [D.apply_blockMatrix_eq_zero_of_not_monotone_comp ℓ hD a (Mm.act k) x w fun hm => ?_,
      LinearMap.zero_apply]
    have := hm (Fin.zero_le (Fin.last k))
    simp only [Function.comp_apply, hwl] at this
    exact not_le.2 (hφ _ h0) this
  · rfl

/-- **`M ⊠ D` on an interval of levels.** Let `D` and `D'` be type `DA` bimodules, each left bounded
unless the operations of `M` vanish from some arity on, and let the coefficients of `D` never lower
a level `ℓ`. Let `e : W → V` be an injective map of generators along which the coefficients of `D`
restrict to those of `D'`. Let `φ` be a row vector and `u` a generator of `D'` such that every
generator of `D` whose level lies between that of a generator in the support of `φ` and that of
`e u` is in the image of `e`. Then the component at `e u` of an operation of `M ⊠ D` on `φ` is the
component at `u` of the operation of `M ⊠ D'` on `φ ∘ e`: the paths of generators of `D` along
which the level weakly increases, from the support of `φ` to `e u`, stay in the image of `e`, and
the others contribute nothing. -/
theorem typeABoxAct_apply_eq_of_restrict {D' : TypeDAStructure dA dB ιB W}
    (h : D.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : D'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    {e : W → V} (he : Function.Injective e)
    (hDD' : ∀ n a u u', D.coeff n a (e u) (e u') = D'.coeff n a u u') (n : ℕ) (a : Fin n → A)
    (φ : V → M) (u : W)
    (hconv : ∀ v₀ v, φ v₀ ≠ 0 → ℓ v₀ ≤ ℓ v → ℓ v ≤ ℓ (e u) → v ∈ Set.range e) :
    D.typeABoxAct Mm n a φ (e u) = D'.typeABoxAct Mm n a (φ ∘ e) u := by
  obtain ⟨K, hK⟩ := D.exists_forall_ge_typeABoxAct_apply Mm h n
  obtain ⟨K', hK'⟩ := D'.exists_forall_ge_typeABoxAct_apply Mm h' n
  rw [hK (max K K') (le_max_left _ _), hK' (max K K') (le_max_right _ _), Finset.sum_apply,
    Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrix_act,
      UngradedAInfinityRightModule.matrixAct_apply, UngradedAInfinityRightModule.matrixAct_apply]
    refine (Fintype.sum_of_injective (fun r => e ∘ r) he.comp_left _ _ (fun w hw => ?_)
      fun r => ?_).symm
    · refine ite_eq_right_iff.2 fun hwl => ?_
      by_cases hφ : φ (w 0) = 0
      · rw [hφ, map_zero]
      by_cases hm : Monotone (ℓ ∘ w)
      · -- A path from the support of `φ` along which the level weakly increases stays in the
        -- image of `e`.
        refine absurd ?_ hw
        have hw' (t : Fin (k + 1)) : w t ∈ Set.range e :=
          hconv (w 0) (w t) hφ (hm (Fin.zero_le t)) (by simpa [hwl] using hm (Fin.le_last t))
        choose r hr using hw'
        exact ⟨r, funext hr⟩
      · rw [D.apply_blockMatrix_eq_zero_of_not_monotone_comp ℓ hD a (Mm.act k) x w hm,
          LinearMap.zero_apply]
    · simp only [Function.comp_apply, he.eq_iff, blockMatrix_apply_eq_of_restrict hDD']
  · rfl

end TypeDAStructure

end TauCeti
