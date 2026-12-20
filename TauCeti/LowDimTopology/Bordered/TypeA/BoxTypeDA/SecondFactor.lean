/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.SecondFactor
import TauCeti.Data.Fin.Tuple.Basic

/-!
# `M ⊠ P` on homomorphisms of the type `DA` bimodule

Let `M` be an `A∞` right module over `B` whose operations vanish from some arity on, over a ring
of characteristic two. Its box tensor product `M ⊠ P` with a type `DA` bimodule `P = ^B P_A` is the
`A∞` module over `A` on the row vectors `Y → M` of
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA` (`TauCeti.TypeDAStructure.typeABoxModule`), where
`Y` is the set of generators of `P`. This file makes `M ⊠ –` act on homomorphisms of type `DA`
bimodules (`TauCeti.TypeDAHom`): a homomorphism `f : P → P'` induces a morphism of `A∞` modules
`M ⊠ f` from `M ⊠ P` to `M ⊠ P'` (`TauCeti.TypeDAHom.typeABoxHom`), additively, and the identity
induces the action of the idempotents of the generators. This is the
action of `M ⊠ –` in its second factor; the first factor is
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Hom`.

* **Boxing a mapping cone.** The mapping cone of `f` (`TauCeti.TypeDAHom.cone`) is the type `DA`
  bimodule on `Y ⊕ Y'` with the coefficient matrices `fromBlocks δₙ fₙ 0 δ'ₙ`, so its block
  matrix has no entries from `Y'` to `Y` (`TauCeti.TypeDAHom.blockMatrix_cone_inr_inl`). The
  operations of `M ⊠ cone f` are sums over paths of generators of the cone along that block matrix,
  and a path can never return from `Y'` to `Y`. So on a row vector `ψ : Y ⊕ Y' → M` they are those
  of `M ⊠ P` at `Y`, and at `Y'` those of `M ⊠ P'` on the `Y'`-components of `ψ` plus the
  **components of `M ⊠ f`** on its `Y`-components (`TauCeti.TypeDAHom.typeABoxAct_cone_apply_inl`,
  `TauCeti.TypeDAHom.typeABoxAct_cone_apply_inr`). These components
  (`TauCeti.TypeDAHom.typeABoxMap`) are the operations of `M` along the paths from `Y` to `Y'`,
  which cross from `Y` to `Y'` in exactly one step, through a coefficient of `f`: the formula
  `m_{k+1}(ψ, δ_P, …, δ_P, f, δ_{P'}, …, δ_{P'})` of Lipshitz, Ozsváth and Thurston.
* **The morphism `M ⊠ f`.** Since `M ⊠ cone f` is an `A∞` module and its operations are block
  triangular, its off-diagonal components form a morphism of `A∞` modules
  (`TauCeti.UngradedAInfinityRightModuleHom.ofCone`), after identifying the row vectors on
  `Y ⊕ Y'` with pairs of row vectors on `Y` and on `Y'`.
* **Sums.** The only input of each such path that depends on `f` is the one at the crossing step,
  and the operations of `M` are multilinear, so `M ⊠ (f + g) = M ⊠ f + M ⊠ g`
  (`TauCeti.TypeDAHom.typeABoxHom_add`); and `M ⊠ 0` has zero components
  (`TauCeti.TypeDAHom.typeABoxMap_zero`), since the crossing step of each path reads a zero
  coefficient.
* **The identity.** If `M` is strictly unital for the idempotents of `B`
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`), the identity of `P`
  (`TauCeti.TypeDAHom.id`) induces the strict morphism `ψ ↦ (y ↦ m₂(ψ y, ιB (idem y)))`
  (`TauCeti.TypeDAHom.typeABoxMap_id_apply`): the identity has only the diagonal coefficient
  `ιB (idem y)` of length zero, and the operations of `M` with at least two inputs vanish on it.
  So `M ⊠ id` is the identity on the row vectors fixed by the idempotents of their generators,
  which form the box tensor product over the ring of idempotents.
* **Boundedness.** When the coefficients of `P`, `P'` and `f` vanish from some arity on, so do the
  components of `M ⊠ f` (`TauCeti.TypeDAHom.exists_forall_ge_typeABoxHom_map_eq_zero`), so that
  `M ⊠ f` can be composed and paired again.

## Main definitions

* `TauCeti.TypeDAHom.typeABoxMap`: the components of `M ⊠ f`.
* `TauCeti.TypeDAHom.typeABoxHom`: the morphism `M ⊠ f` from `M ⊠ P` to `M ⊠ P'`.

## Main results

* `TauCeti.TypeDAHom.typeABoxAct_cone_apply_inl` and
  `TauCeti.TypeDAHom.typeABoxAct_cone_apply_inr`: the operations of the box tensor product with a
  mapping cone are block triangular.
* `TauCeti.TypeDAHom.typeABoxMap_apply_eq_sum`: the components of `M ⊠ f` as sums over cuts and
  paths of generators.
* `TauCeti.TypeDAHom.typeABoxHom_add` and `TauCeti.TypeDAHom.typeABoxMap_zero`: `M ⊠ –` is
  additive.
* `TauCeti.TypeDAHom.typeABoxMap_id_apply`: `M ⊠ id` for a strictly unital module `M`.
* `TauCeti.TypeDAHom.exists_forall_ge_typeABoxHom_map_eq_zero`: `M ⊠ f` is bounded when `P`, `P'`
  and `f` are.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DA` bimodules and the maps induced by
  morphisms of the bimodule).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAHom

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y Y' : Type*} [Fintype Y]
  [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {P : TypeDAStructure dA dB ιB Y}
  {P' : TypeDAStructure dA dB ιB Y'} {M : Type*} [AddCommGroup M] [Module R M]
  (Mm : UngradedAInfinityRightModule dB M)

/-! ### The box tensor product with a mapping cone -/

section Cone

variable (f : TypeDAHom P P')

omit [DecidableEq Y] [DecidableEq Y'] in
/-- The block matrix of the mapping cone of `f`, restricted to the generators of `P`, is the block
matrix of `P`. -/
private theorem toBlocks₁₁_blockMatrix_cone {n : ℕ} (a : Fin n → A) (x x' : Fin (n + 1)) :
    (f.cone.blockMatrix a x x').toBlocks₁₁ = P.blockMatrix a x x' :=
  Matrix.ext fun _ _ => blockMatrix_cone_inl_inl f a x x' _ _

omit [DecidableEq Y] [DecidableEq Y'] in
/-- The block matrix of the mapping cone of `f`, restricted to the generators of `P'`, is the block
matrix of `P'`. -/
private theorem toBlocks₂₂_blockMatrix_cone {n : ℕ} (a : Fin n → A) (x x' : Fin (n + 1)) :
    (f.cone.blockMatrix a x x').toBlocks₂₂ = P'.blockMatrix a x x' :=
  Matrix.ext fun _ _ => blockMatrix_cone_inr_inr f a x x' _ _

/-- **The box tensor product with a mapping cone, at the generators of the source.** If the
operations of `M` vanish from arity `K` on, then at the generators of `P` the operations of
`M ⊠ cone f` are those of `M ⊠ P` on the components of the row vector at the generators of `P`:
no path of generators of the mapping cone returns from those of `P'` to those of `P`. -/
theorem typeABoxAct_cone_apply_inl {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ)
    (a : Fin n → A) (ψ : Y ⊕ Y' → M) (y : Y) :
    f.cone.typeABoxAct Mm n a ψ (.inl y) = P.typeABoxAct Mm n a (ψ ∘ Sum.inl) y := by
  rw [f.cone.typeABoxAct_apply Mm hK, P.typeABoxAct_apply Mm hK]
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrix_act,
      Mm.matrixAct_apply_inl _ (fun t _ _ => blockMatrix_cone_inr_inl f a _ _ _ _)]
    simp only [toBlocks₁₁_blockMatrix_cone]
  · rfl

/-- **The box tensor product with a mapping cone, at the generators of the target.** If the
operations of `M` vanish from arity `K` on, then on row vectors vanishing at the generators of `P`
the operations of `M ⊠ cone f` at the generators of `P'` are those of `M ⊠ P'`: a path of
generators of the mapping cone starting at those of `P'` stays there. -/
theorem typeABoxAct_cone_sumElim_zero_apply_inr {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : Y' → M) (y : Y') :
    f.cone.typeABoxAct Mm n a (Sum.elim 0 ψ) (.inr y) = P'.typeABoxAct Mm n a ψ y := by
  rw [f.cone.typeABoxAct_apply Mm hK, P'.typeABoxAct_apply Mm hK]
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrix_act,
      Mm.matrixAct_sumElim_zero_apply_inr _ (fun t _ _ => blockMatrix_cone_inr_inl f a _ _ _ _)]
    simp only [toBlocks₂₂_blockMatrix_cone]
  · rfl

/-- The **components of `M ⊠ f`**, for a homomorphism `f : P → P'` of type `DA` bimodules: the
components at the generators of `P'` of the operations of the box tensor product of `M` with the
mapping cone of `f`, on row vectors at the generators of `P`. When the operations of `M` are
bounded, the component `(M ⊠ f)_{n+1}(ψ, a₁, …, aₙ)` sums, over the cuts of `a₁, …, aₙ` into
consecutive, possibly empty, blocks and the paths of generators of the cone from those of `P` to
those of `P'`, the operations of `M` on `ψ` and the entries of the block matrix of the cone along
the path (`TauCeti.TypeDAHom.typeABoxMap_apply_eq_sum`). -/
noncomputable def typeABoxMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y' → M) where
  toFun a := LinearMap.funLeft R M Sum.inr ∘ₗ f.cone.typeABoxAct Mm n a ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow Y Y' R M).symm.toLinearMap ∘ₗ
      LinearMap.inl R (Y → M) (Y' → M)
  map_update_add' := by
    intro inst a i u v
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    ext φ y
    simp [MultilinearMap.map_update_add]
  map_update_smul' := by
    intro inst a i c u
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    ext φ y
    simp [MultilinearMap.map_update_smul]

theorem typeABoxMap_apply (n : ℕ) (a : Fin n → A) (φ : Y → M) (y : Y') :
    f.typeABoxMap Mm n a φ y = f.cone.typeABoxAct Mm n a (Sum.elim φ 0) (.inr y) :=
  (rfl)

/-- **The components of `M ⊠ f` as sums over cuts and paths.** If the operations of `M` vanish
from arity `K` on, `(M ⊠ f)_{n+1}(φ, a₁, …, aₙ)` has `y`-component the sum, over the lengths
`k < K`, the paths `0 = x₀ → ⋯ → x_k = n` cutting `a₁, …, aₙ` into blocks and the paths
`w₀ → ⋯ → w_k = y` of generators of the mapping cone of `f` starting at a generator `w₀` of `P`, of
`m_{k+1}(φ w₀, …)` on the entries of the block matrix of the cone along the two paths. -/
theorem typeABoxMap_apply_eq_sum {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ)
    (a : Fin n → A) (φ : Y → M) (y : Y') :
    f.typeABoxMap Mm n a φ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y ⊕ Y',
        if w (Fin.last k) = .inr y then
          Mm.act k (fun t => f.cone.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc)
            (w t.succ)) (Sum.elim φ 0 (w 0))
        else 0
      else 0 := by
  rw [typeABoxMap_apply, f.cone.typeABoxAct_apply Mm hK, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_apply]
  · rfl

/-- **The box tensor product with a mapping cone, at the generators of the target.** If the
operations of `M` vanish from arity `K` on, then at the generators of `P'` the operations of
`M ⊠ cone f` are those of `M ⊠ P'` on the components of the row vector at the generators of `P'`,
plus the components of `M ⊠ f` on its components at the generators of `P`. -/
theorem typeABoxAct_cone_apply_inr {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ)
    (a : Fin n → A) (ψ : Y ⊕ Y' → M) (y : Y') :
    f.cone.typeABoxAct Mm n a ψ (.inr y) =
      P'.typeABoxAct Mm n a (ψ ∘ Sum.inr) y + f.typeABoxMap Mm n a (ψ ∘ Sum.inl) y := by
  have hψ : ψ = Sum.elim (ψ ∘ Sum.inl) (0 : Y' → M) + Sum.elim (0 : Y → M) (ψ ∘ Sum.inr) := by
    funext u
    rcases u with u | u <;> simp
  conv_lhs => rw [hψ]
  rw [map_add, Pi.add_apply, f.typeABoxAct_cone_sumElim_zero_apply_inr Mm hK, typeABoxMap_apply,
    add_comm]

/-- The operations of the box tensor product of `M` with the mapping cone of `f`, read on pairs of
row vectors at the generators of `P` and of `P'`, are block triangular, with off-diagonal
components those of `M ⊠ f`. -/
private theorem sumArrowLequivProdArrow_typeABoxAct_cone (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : Y ⊕ Y' → M) :
    LinearEquiv.sumArrowLequivProdArrow Y Y' R M (f.cone.typeABoxAct Mm n a ψ) =
      (P.typeABoxAct Mm n a (LinearEquiv.sumArrowLequivProdArrow Y Y' R M ψ).1,
        P'.typeABoxAct Mm n a (LinearEquiv.sumArrowLequivProdArrow Y Y' R M ψ).2 +
          f.typeABoxMap Mm n a (LinearEquiv.sumArrowLequivProdArrow Y Y' R M ψ).1) := by
  obtain ⟨K, hK⟩ := hM
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · exact f.typeABoxAct_cone_apply_inl Mm hK n a ψ y
  · exact f.typeABoxAct_cone_apply_inr Mm hK n a ψ y

/-- The **morphism `M ⊠ f`** induced by a homomorphism `f : P → P'` of type `DA` bimodules, from
`M ⊠ P` to `M ⊠ P'`, for an `A∞` module `M` whose operations vanish from some arity on: the
off-diagonal components (`TauCeti.TypeDAHom.typeABoxMap`) of the block triangular `A∞` module
`M ⊠ cone f`. -/
noncomputable def typeABoxHom [CharP R 2] (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    UngradedAInfinityRightModuleHom (P.typeABoxModule Mm hM) (P'.typeABoxModule Mm hM) :=
  UngradedAInfinityRightModuleHom.ofCone (f.cone.typeABoxModule Mm hM)
    (LinearEquiv.sumArrowLequivProdArrow Y Y' R M) (f.typeABoxMap Mm)
    (fun n a ψ => by
      simpa only [TypeDAStructure.typeABoxModule_act] using
        f.sumArrowLequivProdArrow_typeABoxAct_cone Mm hM n a ψ)

@[simp]
theorem typeABoxHom_map [CharP R 2] (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    (f.typeABoxHom Mm hM).map = f.typeABoxMap Mm :=
  UngradedAInfinityRightModuleHom.ofCone_map _ _ _ _

end Cone

/-! ### Sums -/

section Add

/-- **`M ⊠ –` is additive on components**: `(M ⊠ (f + g))_{n+1} = (M ⊠ f)_{n+1} + (M ⊠ g)_{n+1}`,
when the operations of `M` vanish from some arity on. Along each path from the generators of `P`
to those of `P'`, only the input at the single crossing step depends on the homomorphism
(`TauCeti.TypeDAHom.map_blockMatrix_cone_add`). -/
theorem typeABoxMap_add (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (f g : TypeDAHom P P') (n : ℕ) :
    (f + g).typeABoxMap Mm n = f.typeABoxMap Mm n + g.typeABoxMap Mm n := by
  obtain ⟨K, hK⟩ := hM
  refine MultilinearMap.ext fun a => LinearMap.ext fun φ => funext fun y => ?_
  rw [_root_.add_apply, LinearMap.add_apply, Pi.add_apply,
    typeABoxMap_apply_eq_sum _ _ hK, typeABoxMap_apply_eq_sum _ _ hK,
    typeABoxMap_apply_eq_sum _ _ hK, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rcases hw₀ : w 0 with u | u
      · rw [map_blockMatrix_cone_add (Mm.act k) f g a x w (by simp [hw₀]) (by simp [hw]),
          LinearMap.add_apply]
      · simp
    · rw [add_zero]
  · rw [add_zero]

/-- **`M ⊠ –` is additive**: `M ⊠ (f + g) = M ⊠ f + M ⊠ g`. -/
@[simp]
theorem typeABoxHom_add [CharP R 2] (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (f g : TypeDAHom P P') :
    (f + g).typeABoxHom Mm hM = f.typeABoxHom Mm hM + g.typeABoxHom Mm hM :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => by
    rw [UngradedAInfinityRightModuleHom.add_map, typeABoxHom_map, typeABoxHom_map, typeABoxHom_map,
      typeABoxMap_add Mm hM f g n]

/-- **`M ⊠ 0` has zero components**: along each path from the generators of `P` to those of `P'`,
the block matrix of the mapping cone of `0` vanishes at a step crossing from the first to the
second. -/
@[simp]
theorem typeABoxMap_zero (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    (0 : TypeDAHom P P').typeABoxMap Mm n = 0 := by
  obtain ⟨K, hK⟩ := hM
  refine MultilinearMap.ext fun a => LinearMap.ext fun φ => funext fun y => ?_
  rw [typeABoxMap_apply_eq_sum _ _ hK, _root_.zero_apply, LinearMap.zero_apply,
    Pi.zero_apply]
  refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => ?_
  split_ifs
  · refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rcases hw₀ : w 0 with u | u
      · obtain ⟨t, ht₁, ht₂⟩ := Fin.exists_isLeft_castSucc_and_isRight_succ w (by simp [hw₀])
          (by simp [hw])
        obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp ht₁
        obtain ⟨c, hc⟩ := Sum.isRight_iff.mp ht₂
        rw [(Mm.act k).map_coord_zero t (by
          simp only [hb, hc, blockMatrix_cone_inl_inr, zero_coeff, _root_.zero_apply,
            Matrix.zero_apply, dite_eq_ite, ite_self]), LinearMap.zero_apply]
      · simp
    · rfl
  · rfl

end Add

/-! ### The identity -/

section Identity

variable [CharP R 2] (P) (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0)

/-- Along a path of generators of the mapping cone of the identity from those of the source to
those of the target, of length `k ≠ 1`, the operation of a strictly unital module vanishes: a path
of length zero cannot cross from the source to the target, and a longer one reads at its crossing
step `0` or an idempotent, on which the operations of `M` with at least two inputs vanish. -/
private theorem act_blockMatrix_cone_id_eq_zero (hMu : Mm.IsStrictlyUnital ιB) {k n : ℕ}
    (hk : k ≠ 1) (a : Fin n → A) (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Y ⊕ Y)
    {y : Y} (hw : w (Fin.last k) = .inr y) (φ : Y → M) :
    Mm.act k (fun t => (id P hι hdι).cone.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc)
      (w t.succ)) (Sum.elim φ 0 (w 0)) = 0 := by
  rcases hw₀ : w 0 with z | z
  · obtain ⟨t, ht₁, ht₂⟩ := Fin.exists_isLeft_castSucc_and_isRight_succ w (by simp [hw₀])
      (by simp [hw])
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp ht₁
    obtain ⟨c, hc⟩ := Sum.isRight_iff.mp ht₂
    have hk2 : 2 ≤ k := by
      have := t.isLt
      omega
    rcases blockMatrix_cone_id_inl_inr_eq_zero_or P hι hdι a (x t.castSucc) (x t.succ) b c
      with h | ⟨s, h⟩
    · rw [(Mm.act k).map_coord_zero t (by simp only [hb, hc, h]), LinearMap.zero_apply]
    · rw [hMu.act_eq_zero hk2 (i := t) (s := s) (by simp only [hb, hc, h]), LinearMap.zero_apply]
  · simp

/-- **`M ⊠ id` for a strictly unital module.** If `M` is strictly unital for the idempotents `ιB`
and its operations vanish from some arity on, the identity of `P` induces the strict morphism
`(M ⊠ id)₁ ψ = (y ↦ m₂(ψ y, ιB (idem y)))`, with no higher components: the identity has only the
diagonal coefficient `ιB (idem y)` of length zero, and an operation `m_{k+1}` of `M` with `k ≥ 2`
inputs vanishes on it. -/
theorem typeABoxMap_id_apply (hMu : Mm.IsStrictlyUnital ιB) (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (φ : Y → M) (y : Y) :
    (id P hι hdι).typeABoxMap Mm n a φ y =
      if n = 0 then Mm.act 1 (fun _ => ιB (P.idem y)) (φ y) else 0 := by
  obtain ⟨K, hK⟩ := hM
  rw [typeABoxMap_apply_eq_sum _ _ (K := K + 2) fun k hk => hK k (by omega),
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · -- Paths of length one: the single step reads the block of all the inputs, from a generator
    -- of the source to one of the target, which is `ιB (idem y)` from `y` to `y` if `n = 0`.
    rw [Fintype.sum_eq_single ![0, Fin.last n], ite_eq_left ⟨rfl, rfl⟩,
      Fintype.sum_eq_single ![.inl y, .inr y], ite_eq_left (by simp)]
    · have he : (id P hι hdι).cone.blockMatrix a 0 (Fin.last n) (.inl y) (.inr y) =
          if n = 0 then ιB (P.idem y) else 0 := by
        rw [blockMatrix_cone_inl_inr, dite_eq_left (by simp), id_coeff_apply]
        split_ifs <;> simp_all
      split_ifs with hn
      · simp only [Matrix.cons_val_zero, Sum.elim_inl]
        congr 2
        funext t
        rw [Fin.fin_one_eq_zero t]
        simpa [hn] using he
      · rw [(Mm.act 1).map_coord_zero 0 (by simpa [hn] using he), LinearMap.zero_apply]
    · intro w hw
      split_ifs with hw₁
      · rcases hw₀ : w 0 with z | z
        · have hzy : z ≠ y := fun h => hw (funext fun i => by
            fin_cases i
            · simp [hw₀, h]
            · simpa using hw₁)
          rw [(Mm.act 1).map_coord_zero 0 (by
            simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hw₀]
            rw [show w 1 = .inr y from hw₁, blockMatrix_cone_inl_inr]
            split_ifs
            · exact id_coeff_apply_eq_zero_of_ne P hι hdι _ _ hzy
            · rfl), LinearMap.zero_apply]
        · simp
      · rfl
    · intro x hx
      refine ite_eq_right_iff.mpr fun h => absurd h ?_
      rintro ⟨h₀, h₁⟩
      exact hx (funext fun i => by
        fin_cases i
        · simpa using h₀
        · simpa using h₁)
  · -- Paths of other lengths contribute nothing.
    intro k _ hk
    refine sum_eq_zero fun x _ => ?_
    split_ifs
    · refine sum_eq_zero fun w _ => ?_
      split_ifs with hw
      · exact act_blockMatrix_cone_id_eq_zero P Mm hι hdι hMu hk a x w hw φ
      · rfl
    · rfl

end Identity

/-! ### Boundedness -/

/-- **`M ⊠ f` is bounded.** If the operations of `M` and the coefficients of `P`, `P'` and `f`
vanish from some arity on, so do the components of `M ⊠ f`, which are components of the operations
of `M ⊠ cone f`. -/
theorem exists_forall_ge_typeABoxHom_map_eq_zero [CharP R 2] (f : TypeDAHom P P')
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    ∃ K, ∀ k, K ≤ k → (f.typeABoxHom Mm hM).map k = 0 := by
  obtain ⟨K, hK⟩ := hM
  obtain ⟨L, hL⟩ := f.exists_forall_ge_cone_coeff_eq_zero hP hP' hf
  refine ⟨K * L + 1, fun k hk => MultilinearMap.ext fun a => LinearMap.ext fun φ => ?_⟩
  ext y
  rw [typeABoxHom_map, typeABoxMap_apply, f.cone.typeABoxAct_eq_zero_of_mul_lt Mm hK hL (by omega)]
  rfl

end TypeDAHom

end TauCeti
