/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.ConeHom
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.Restrict
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Cone
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Tensor.Basic
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Level

/-!
# `M ⊠ P` on homomorphisms of the type `DA` bimodule

Let `M` be an `A∞` right module over `B`, over a ring of characteristic two. Its box tensor product
`M ⊠ P` with a type `DA` bimodule `P = ^B P_A` is the `A∞` module over `A` on the row vectors
`Y → M` of `TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA`
(`TauCeti.TypeDAStructure.typeABoxModule`), where `Y` is the set of generators of `P`; it is defined
when `P` is left bounded (`TauCeti.TypeDAStructure.IsLeftBounded`) or the operations of `M` vanish
from some arity on. This file makes `M ⊠ –` act on homomorphisms of type `DA` bimodules
(`TauCeti.TypeDAHom`): a homomorphism `f : P → P'` induces a morphism of `A∞` modules `M ⊠ f` from
`M ⊠ P` to `M ⊠ P'` (`TauCeti.TypeDAHom.typeABoxHom`), additively, and the identity induces the
action of the idempotents of the generators. Restricted to the box tensor products over the
idempotents `M ⊠_I P` (`TauCeti.TypeDAStructure.typeABoxTensorModule`), these maps send identities
to identities, homotopies to homotopies and composites to composites up to homotopy, so a homotopy
equivalence from `P` to `P'` induces one from `M ⊠_I P` to `M ⊠_I P'`. This is the action of `M ⊠ –`
in its second factor; the first factor is `TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Hom`.

All of this holds under the hypotheses that define the box tensor products involved: either the
bimodules are left bounded, with no condition on `M`, or the operations of `M` vanish from some
arity on, with no condition on the bimodules. No bound is asked of the homomorphisms and homotopies:
the mapping cone of a homomorphism is left bounded as soon as its source and target are
(`TauCeti.TypeDAHom.isLeftBounded_cone_iff`), and `M ⊠ f` and `M ⊠_I H` are read off box tensor
products with mapping cones.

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
  (`TauCeti.TypeDAHom.typeABoxHom_add`); taking `f = g = 0`, `M ⊠ 0` has zero components
  (`TauCeti.TypeDAHom.typeABoxMap_zero`).
* **The identity.** If `M` is strictly unital for the idempotents of `B`
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`), the identity of `P`
  (`TauCeti.TypeDAHom.id`) induces the strict morphism `ψ ↦ (y ↦ m₂(ψ y, ιB (idem y)))`
  (`TauCeti.TypeDAHom.typeABoxMap_id_apply`): the identity has only the diagonal coefficient
  `ιB (idem y)` of length zero, and the operations of `M` with at least two inputs vanish on it.
  So `M ⊠ id` is the identity on the row vectors fixed by the idempotents of their generators,
  which form the box tensor product over the ring of idempotents. When the `ιB s` are idempotent
  cycles it is the projection of `M ⊠ P` onto `M ⊠_I P`, which therefore commutes with the
  operations (`TauCeti.TypeDAStructure.typeABoxTensorProj_typeABoxAct`) and makes `M ⊠_I P` a direct
  summand of the `A∞` module `M ⊠ P`
  (`TauCeti.TypeDAStructure.typeABoxModuleToTypeABoxTensor_comp_typeABoxTensorToTypeABoxModule`).
* **Boundedness.** When the operations of `M` and the coefficients of `P`, `P'` and `f` vanish from
  some arity on, so do the components of `M ⊠ f`
  (`TauCeti.TypeDAHom.exists_forall_ge_typeABoxHom_map_eq_zero`), so that `M ⊠ f` can be paired
  again in a further box tensor product.
* **Over the idempotents.** For a strictly unital `M` and idempotents `ιB s` that are cycles, the
  components of `M ⊠ f` are components of the operations of `M ⊠ cone f`, which preserve
  `M ⊠_I cone f`, so they send `M ⊠_I P` to `M ⊠_I P'`
  (`TauCeti.TypeDAHom.typeABoxMap_mem_typeABoxTensor`), and restrict to a morphism `M ⊠_I f`
  (`TauCeti.TypeDAHom.typeABoxTensorHom`). It is additive, and `M ⊠_I id = id`
  (`TauCeti.TypeDAHom.typeABoxTensorHom_id`).
* **Homotopies.** A homotopy `H` between `f` and `g` is the homomorphism `(id, h)` from `P` to the
  mapping cone of `f + g` (`TauCeti.TypeDAHom.Homotopy.toConeHom`). The mapping cone of `(id, h)`
  does not lower the levels `0`, `1`, `2` of the generators of `P`, of the copy of `P` in
  `cone (f + g)` and of `P'`, and on the interval `[0, 1]` it is the mapping cone of the identity;
  so the components of `M ⊠_I (id, h)` at the copy of `P` are those of `M ⊠_I id`, the identity
  (`TauCeti.TypeDAStructure.typeABoxAct_apply_eq_of_restrict`). Since `M ⊠_I cone (f + g)` is block
  triangular with off-diagonal part `M ⊠_I f + M ⊠_I g`, the components at `P'` form a homotopy
  `M ⊠_I H` between `M ⊠_I f` and `M ⊠_I g` (`TauCeti.TypeDAHom.typeABoxTensorHomotopy`).
* **Composites.** For `g : P' → P''`, the homomorphism `fromBlocks (g ∘ f) 0 0 g` from `cone f` to
  `cone id` (`TauCeti.TypeDAHom.compConeHom`) induces a morphism from `M ⊠_I cone f` to
  `M ⊠_I cone id`. Reading levels as for homotopies, it has the diagonal blocks `M ⊠_I (g ∘ f)` and
  `M ⊠_I g` and no block from `M ⊠_I P'` to the first copy of `M ⊠_I P''`, so its corner is a
  homotopy between `(M ⊠_I g) ∘ (M ⊠_I f)` and `M ⊠_I (g ∘ f)`
  (`TauCeti.TypeDAHom.typeABoxTensorHomCompHomotopy`). Together with `M ⊠_I H` this gives the
  homotopy invariance of `M ⊠_I P` in `P`
  (`TauCeti.TypeDAHom.nonempty_homotopy_comp_typeABoxTensorHom_id`).

## Main definitions

* `TauCeti.TypeDAHom.typeABoxMap`: the components of `M ⊠ f`.
* `TauCeti.TypeDAHom.typeABoxHom`: the morphism `M ⊠ f` from `M ⊠ P` to `M ⊠ P'`.
* `TauCeti.TypeDAHom.typeABoxTensorHom`: the morphism `M ⊠_I f` from `M ⊠_I P` to `M ⊠_I P'`.
* `TauCeti.TypeDAStructure.typeABoxTensorToTypeABoxModule` and
  `TauCeti.TypeDAStructure.typeABoxModuleToTypeABoxTensor`: the inclusion of `M ⊠_I P` into
  `M ⊠ P` and the projection onto it, as strict morphisms.
* `TauCeti.TypeDAHom.typeABoxTensorHomotopy`: the homotopy `M ⊠_I H`.
* `TauCeti.TypeDAHom.typeABoxTensorHomCompHomotopy`: the homotopy between
  `(M ⊠_I g) ∘ (M ⊠_I f)` and `M ⊠_I (g ∘ f)`.

## Main results

* `TauCeti.TypeDAHom.typeABoxAct_cone_apply_inl` and
  `TauCeti.TypeDAHom.typeABoxAct_cone_apply_inr`: the operations of the box tensor product with a
  mapping cone are block triangular.
* `TauCeti.TypeDAHom.exists_forall_ge_typeABoxMap_apply` and
  `TauCeti.TypeDAHom.typeABoxMap_apply_eq_sum`: the components of `M ⊠ f` as sums over cuts and
  paths of generators, under either hypothesis and for a bounded `M`.
* `TauCeti.TypeDAHom.typeABoxHom_add` and `TauCeti.TypeDAHom.typeABoxMap_zero`: `M ⊠ –` is
  additive.
* `TauCeti.TypeDAHom.typeABoxMap_id_apply`: `M ⊠ id` for a strictly unital module `M`.
* `TauCeti.TypeDAHom.exists_forall_ge_typeABoxHom_map_eq_zero`: the components of `M ⊠ f` vanish
  from some arity on when the operations of `M`, `P` and `P'` and the coefficients of `f` do.
* `TauCeti.TypeDAHom.typeABoxTensorHom_add`, `TauCeti.TypeDAHom.typeABoxTensorHom_zero_map` and
  `TauCeti.TypeDAHom.typeABoxTensorHom_id`: `M ⊠_I –` is additive and sends the identity to the
  identity.
* `TauCeti.TypeDAHom.nonempty_homotopy_comp_typeABoxTensorHom_id`: homotopy invariance of
  `M ⊠_I P` in `P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DA` bimodules, the maps induced by
  morphisms of the bimodule, their boundedness hypotheses and their homotopy invariance).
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

/-- **The box tensor product with a mapping cone, at the generators of the source.** If `P` and `P'`
are left bounded or the operations of `M` vanish from some arity on, then at the generators of `P`
the operations of `M ⊠ cone f` are those of `M ⊠ P` on the components of the row vector at the
generators of `P`: no path of generators of the mapping cone returns from those of `P'` to those of
`P`. -/
theorem typeABoxAct_cone_apply_inl (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : Y ⊕ Y' → M) (y : Y) :
    f.cone.typeABoxAct Mm n a ψ (.inl y) = P.typeABoxAct Mm n a (ψ ∘ Sum.inl) y := by
  obtain ⟨K, hK⟩ :=
    f.cone.exists_forall_ge_typeABoxAct_apply Mm (f.isLeftBounded_cone_or h h') n
  obtain ⟨K', hK'⟩ := P.exists_forall_ge_typeABoxAct_apply Mm h n
  rw [hK (max K K') (le_max_left _ _), hK' (max K K') (le_max_right _ _)]
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrix_act,
      Mm.matrixAct_apply_inl _ (fun t _ _ => blockMatrix_cone_inr_inl f a _ _ _ _)]
    simp only [toBlocks₁₁_blockMatrix_cone]
  · rfl

/-- On row vectors vanishing at the generators of `P`, the operations of `M ⊠ cone f` at the
generators of `P'` are those of `M ⊠ P'`: a path of generators of the mapping cone starting at those
of `P'` stays there. -/
private theorem typeABoxAct_cone_sumElim_zero_apply_inr
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : Y' → M) (y : Y') :
    f.cone.typeABoxAct Mm n a (Sum.elim 0 ψ) (.inr y) = P'.typeABoxAct Mm n a ψ y := by
  obtain ⟨K, hK⟩ :=
    f.cone.exists_forall_ge_typeABoxAct_apply Mm (f.isLeftBounded_cone_or h h') n
  obtain ⟨K', hK'⟩ := P'.exists_forall_ge_typeABoxAct_apply Mm h' n
  rw [hK (max K K') (le_max_left _ _), hK' (max K K') (le_max_right _ _)]
  simp only [Finset.sum_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrix_act,
      Mm.matrixAct_sumElim_zero_apply_inr _ (fun t _ _ => blockMatrix_cone_inr_inl f a _ _ _ _)]
    simp only [toBlocks₂₂_blockMatrix_cone]
  · rfl

/-- The **components of `M ⊠ f`**, for a homomorphism `f : P → P'` of type `DA` bimodules: the
components at the generators of `P'` of the operations of the box tensor product of `M` with the
mapping cone of `f`, on row vectors at the generators of `P`. When `P` and `P'` are left bounded or
the operations of `M` vanish from some arity on, the component `(M ⊠ f)_{n+1}(ψ, a₁, …, aₙ)` sums,
over the cuts of `a₁, …, aₙ` into consecutive, possibly empty, blocks and the paths of generators of
the cone from those of `P` to those of `P'`, the operations of `M` on `ψ` and the entries of the
block matrix of the cone along the path (`TauCeti.TypeDAHom.exists_forall_ge_typeABoxMap_apply`). -/
noncomputable def typeABoxMap (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y' → M) :=
  (LinearMap.llcomp R (Y → M) (Y ⊕ Y' → M) (Y' → M) (LinearMap.funLeft R M Sum.inr) ∘ₗ
    LinearMap.lcomp R (Y ⊕ Y' → M)
      ((LinearEquiv.sumArrowLequivProdArrow Y Y' R M).symm.toLinearMap ∘ₗ
        LinearMap.inl R (Y → M) (Y' → M))).compMultilinearMap (f.cone.typeABoxAct Mm n)

theorem typeABoxMap_apply (n : ℕ) (a : Fin n → A) (φ : Y → M) (y : Y') :
    f.typeABoxMap Mm n a φ y = f.cone.typeABoxAct Mm n a (Sum.elim φ 0) (.inr y) := by
  have : (LinearEquiv.sumArrowLequivProdArrow Y Y' R M).symm (φ, 0) = Sum.elim φ 0 := by
    ext (_ | _) <;> simp
  simp [typeABoxMap, LinearMap.funLeft_apply, this]

/-- The sum formula for the components of `M ⊠ f`, from that for the operations of
`M ⊠ cone f`. -/
private theorem typeABoxMap_apply_eq_sum_of_cone {K n : ℕ} {a : Fin n → A}
    (h : ∀ ψ : Y ⊕ Y' → M, f.cone.typeABoxAct Mm n a ψ =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
          (Mm.matrix (Y ⊕ Y')).act k
            (fun t => f.cone.blockMatrix a (x t.castSucc) (x t.succ)) ψ else 0)
    (φ : Y → M) (y : Y') :
    f.typeABoxMap Mm n a φ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y ⊕ Y',
        if w (Fin.last k) = .inr y then
          Mm.act k (fun t => f.cone.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc)
            (w t.succ)) (Sum.elim φ 0 (w 0))
        else 0
      else 0 := by
  rw [typeABoxMap_apply, h, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_apply]
  · rfl

/-- **The components of `M ⊠ f` as sums over cuts and paths.** If `P` and `P'` are left bounded or
the operations of `M` vanish from some arity on, then for each `n` there is a `K₀` such that, for
every `K ≥ K₀`, `(M ⊠ f)_{n+1}(φ, a₁, …, aₙ)` has `y`-component the sum, over the lengths `k < K`,
the paths `0 = x₀ → ⋯ → x_k = n` cutting `a₁, …, aₙ` into blocks and the paths `w₀ → ⋯ → w_k = y` of
generators of the mapping cone of `f` starting at a generator `w₀` of `P`, of `m_{k+1}(φ w₀, …)` on
the entries of the block matrix of the cone along the two paths. When the operations of `M` vanish
from arity `K` on, this holds for that `K` and all `n`
(`TauCeti.TypeDAHom.typeABoxMap_apply_eq_sum`). -/
theorem exists_forall_ge_typeABoxMap_apply
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (a : Fin n → A) (φ : Y → M) (y : Y'),
      f.typeABoxMap Mm n a φ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y ⊕ Y',
          if w (Fin.last k) = .inr y then
            Mm.act k (fun t => f.cone.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc)
              (w t.succ)) (Sum.elim φ 0 (w 0))
          else 0
        else 0 :=
  let ⟨K₀, hK₀⟩ :=
    f.cone.exists_forall_ge_typeABoxAct_apply Mm (f.isLeftBounded_cone_or h h') n
  ⟨K₀, fun K hK a => f.typeABoxMap_apply_eq_sum_of_cone Mm (hK₀ K hK a)⟩

/-- **The components of `M ⊠ f` as sums over cuts and paths, for a bounded `M`.** If the operations
of `M` vanish from arity `K` on, the formula of
`TauCeti.TypeDAHom.exists_forall_ge_typeABoxMap_apply` holds for that `K` in every arity. -/
theorem typeABoxMap_apply_eq_sum {K : ℕ} (hK : ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ)
    (a : Fin n → A) (φ : Y → M) (y : Y') :
    f.typeABoxMap Mm n a φ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y ⊕ Y',
        if w (Fin.last k) = .inr y then
          Mm.act k (fun t => f.cone.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc)
            (w t.succ)) (Sum.elim φ 0 (w 0))
        else 0
      else 0 :=
  f.typeABoxMap_apply_eq_sum_of_cone Mm (f.cone.typeABoxAct_apply Mm hK n a) φ y

/-- **The box tensor product with a mapping cone, at the generators of the target.** If `P` and `P'`
are left bounded or the operations of `M` vanish from some arity on, then at the generators of `P'`
the operations of `M ⊠ cone f` are those of `M ⊠ P'` on the components of the row vector at the
generators of `P'`, plus the components of `M ⊠ f` on its components at the generators of `P`. -/
theorem typeABoxAct_cone_apply_inr (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : Y ⊕ Y' → M) (y : Y') :
    f.cone.typeABoxAct Mm n a ψ (.inr y) =
      P'.typeABoxAct Mm n a (ψ ∘ Sum.inr) y + f.typeABoxMap Mm n a (ψ ∘ Sum.inl) y := by
  have hψ : ψ = Sum.elim (ψ ∘ Sum.inl) (0 : Y' → M) + Sum.elim (0 : Y → M) (ψ ∘ Sum.inr) := by
    funext u
    rcases u with u | u <;> simp
  conv_lhs => rw [hψ]
  rw [map_add, Pi.add_apply, f.typeABoxAct_cone_sumElim_zero_apply_inr Mm h h',
    typeABoxMap_apply, add_comm]

/-- The operations of the box tensor product of `M` with the mapping cone of `f`, read on pairs of
row vectors at the generators of `P` and of `P'`, are block triangular, with off-diagonal
components those of `M ⊠ f`. -/
private theorem sumArrowLequivProdArrow_typeABoxAct_cone
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : Y ⊕ Y' → M) :
    LinearEquiv.sumArrowLequivProdArrow Y Y' R M (f.cone.typeABoxAct Mm n a ψ) =
      (P.typeABoxAct Mm n a (LinearEquiv.sumArrowLequivProdArrow Y Y' R M ψ).1,
        P'.typeABoxAct Mm n a (LinearEquiv.sumArrowLequivProdArrow Y Y' R M ψ).2 +
          f.typeABoxMap Mm n a (LinearEquiv.sumArrowLequivProdArrow Y Y' R M ψ).1) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · exact f.typeABoxAct_cone_apply_inl Mm h h' n a ψ y
  · exact f.typeABoxAct_cone_apply_inr Mm h h' n a ψ y

/-- The **morphism `M ⊠ f`** induced by a homomorphism `f : P → P'` of type `DA` bimodules, from
`M ⊠ P` to `M ⊠ P'`, when `P` and `P'` are left bounded or the operations of `M` vanish from some
arity on: the off-diagonal components (`TauCeti.TypeDAHom.typeABoxMap`) of the block triangular `A∞`
module `M ⊠ cone f`. -/
noncomputable def typeABoxHom [CharP R 2]
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    UngradedAInfinityRightModuleHom (P.typeABoxModule Mm h) (P'.typeABoxModule Mm h') :=
  UngradedAInfinityRightModuleHom.ofCone
    (f.cone.typeABoxModule Mm (f.isLeftBounded_cone_or h h'))
    (LinearEquiv.sumArrowLequivProdArrow Y Y' R M) (f.typeABoxMap Mm)
    (fun n a ψ => by
      simpa only [TypeDAStructure.typeABoxModule_act] using
        f.sumArrowLequivProdArrow_typeABoxAct_cone Mm h h' n a ψ)

@[simp]
theorem typeABoxHom_map [CharP R 2]
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    (f.typeABoxHom Mm h h').map = f.typeABoxMap Mm :=
  UngradedAInfinityRightModuleHom.ofCone_map _ _ _ _

end Cone

/-! ### Sums -/

section Add

/-- **`M ⊠ –` is additive on components**: `(M ⊠ (f + g))_{n+1} = (M ⊠ f)_{n+1} + (M ⊠ g)_{n+1}`,
when `P` and `P'` are left bounded or the operations of `M` vanish from some arity on. Along each
path from the generators of `P` to those of `P'`, only the input at the single crossing step depends
on the homomorphism (`TauCeti.TypeDAHom.map_blockMatrix_cone_add`). -/
theorem typeABoxMap_add (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (f g : TypeDAHom P P') (n : ℕ) :
    (f + g).typeABoxMap Mm n = f.typeABoxMap Mm n + g.typeABoxMap Mm n := by
  obtain ⟨K₁, h₁⟩ := (f + g).exists_forall_ge_typeABoxMap_apply Mm h h' n
  obtain ⟨K₂, h₂⟩ := f.exists_forall_ge_typeABoxMap_apply Mm h h' n
  obtain ⟨K₃, h₃⟩ := g.exists_forall_ge_typeABoxMap_apply Mm h h' n
  refine MultilinearMap.ext fun a => LinearMap.ext fun φ => funext fun y => ?_
  rw [_root_.add_apply, LinearMap.add_apply, Pi.add_apply,
    h₁ (K₁ + K₂ + K₃) (by omega), h₂ (K₁ + K₂ + K₃) (by omega), h₃ (K₁ + K₂ + K₃) (by omega),
    ← sum_add_distrib]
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
theorem typeABoxHom_add [CharP R 2]
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (f g : TypeDAHom P P') :
    (f + g).typeABoxHom Mm h h' = f.typeABoxHom Mm h h' + g.typeABoxHom Mm h h' :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => by
    rw [UngradedAInfinityRightModuleHom.add_map, typeABoxHom_map, typeABoxHom_map, typeABoxHom_map,
      typeABoxMap_add Mm h h' f g n]

/-- **`M ⊠ 0` has zero components**, the special case `0 + 0 = 0` of
`TauCeti.TypeDAHom.typeABoxMap_add`. -/
theorem typeABoxMap_zero (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    (0 : TypeDAHom P P').typeABoxMap Mm n = 0 := by
  have h00 : (0 : TypeDAHom P P') + 0 = 0 :=
    TypeDAHom.ext <| funext fun k => by rw [add_coeff, zero_coeff, add_zero]
  refine MultilinearMap.ext fun a => LinearMap.ext fun φ => funext fun y => ?_
  have h₀ := congrArg (fun F => F a φ y) (typeABoxMap_add Mm h h' (0 : TypeDAHom P P') 0 n)
  simpa [h00] using h₀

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
  · rw [map_blockMatrix_cone_id_eq_zero P hι hdι (Mm.act k)
      (fun hk2 _ _ _ h => hMu.act_eq_zero hk2 h) hk a x w (by simp [hw₀]) (by simp [hw]),
      LinearMap.zero_apply]
  · simp

/-- **`M ⊠ id` for a strictly unital module.** If `M` is strictly unital for the idempotents `ιB`,
and `P` is left bounded or the operations of `M` vanish from some arity on, the identity of `P`
induces the strict morphism `(M ⊠ id)₁ ψ = (y ↦ m₂(ψ y, ιB (idem y)))`, with no higher components:
the identity has only the diagonal coefficient `ιB (idem y)` of length zero, and an operation
`m_{k+1}` of `M` with `k ≥ 2` inputs vanishes on it. -/
theorem typeABoxMap_id_apply (hMu : Mm.IsStrictlyUnital ιB)
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (n : ℕ) (a : Fin n → A) (φ : Y → M) (y : Y) :
    (id P hι hdι).typeABoxMap Mm n a φ y =
      if n = 0 then Mm.act 1 (fun _ => ιB (P.idem y)) (φ y) else 0 := by
  obtain ⟨K, hK⟩ := (id P hι hdι).exists_forall_ge_typeABoxMap_apply Mm h h n
  rw [hK (K + 2) (by omega),
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · -- Paths of length one: the single step reads the block of all the inputs, from a generator
    -- of the source to one of the target, which is `ιB (idem y)` from `y` to `y` if `n = 0`.
    set x₀ : Fin 2 → Fin (n + 1) := ![0, Fin.last n]
    have hstep (w : Fin 2 → Y ⊕ Y) {z : Y} (h₀ : w 0 = .inl z) (h₁ : w (Fin.last 1) = .inr y) :
        (fun t : Fin 1 => (id P hι hdι).cone.blockMatrix a (x₀ t.castSucc) (x₀ t.succ)
          (w t.castSucc) (w t.succ)) = fun _ => if n = 0 ∧ z = y then ιB (P.idem z) else 0 := by
      funext t
      rw [Fin.fin_one_eq_zero t]
      simp only [x₀, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, h₀]
      rw [(by simpa using h₁ : w 1 = .inr y), blockMatrix_cone_id_inl_inr_zero_last]
    rw [Fintype.sum_eq_single x₀ fun x hx => ite_eq_right_iff.mpr
        fun h => absurd (funext fun t => by fin_cases t; exacts [h.1, h.2]) hx,
      ite_eq_left ⟨rfl, rfl⟩,
      Fintype.sum_eq_single ![.inl y, .inr y] fun w hw => ite_eq_right_iff.mpr fun hw₁ => ?_,
      ite_eq_left (by simp), hstep _ rfl (by simp)]
    · by_cases hn : n = 0
      · simp [hn]
      · rw [ite_eq_right hn, (Mm.act 1).map_coord_zero 0 (ite_eq_right fun h => hn h.1),
          LinearMap.zero_apply]
    · -- Any other step from the source to `y` starts at a generator `z ≠ y`.
      rcases hw₀ : w 0 with z | z
      · rw [hstep w hw₀ hw₁, (Mm.act 1).map_coord_zero 0 (ite_eq_right fun h =>
          hw (funext fun t => by
            fin_cases t
            · simp [hw₀, h.2]
            · simpa using hw₁)), LinearMap.zero_apply]
      · simp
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
    ∃ K, ∀ k, K ≤ k → (f.typeABoxHom Mm (Or.inr hM) (Or.inr hM)).map k = 0 := by
  obtain ⟨K, hK⟩ := hM
  obtain ⟨L, hL⟩ := f.exists_forall_ge_cone_coeff_eq_zero hP hP' hf
  refine ⟨K * L + 1, fun k hk => MultilinearMap.ext fun a => LinearMap.ext fun φ => ?_⟩
  ext y
  rw [typeABoxHom_map, typeABoxMap_apply, f.cone.typeABoxAct_eq_zero_of_mul_lt Mm hK hL (by omega)]
  simp

/-! ### The box tensor product over the idempotents -/

section BoxTensor

open TypeDAStructure

variable [CharP R 2] {Mm} (hMu : Mm.IsStrictlyUnital ιB) (hdι : ∀ s, dB (ιB s) = 0)

include hMu hdι in
/-- **`M ⊠ f` preserves the box tensor products over the idempotents**: its components send row
vectors of `M ⊠_I P` to row vectors of `M ⊠_I P'`, because they are components of the operations of
`M ⊠ cone f`, which preserve `M ⊠_I cone f`. -/
theorem typeABoxMap_mem_typeABoxTensor (f : TypeDAHom P P')
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) (a : Fin n → A) {φ : Y → M}
    (hφ : φ ∈ P.typeABoxTensor Mm) : f.typeABoxMap Mm n a φ ∈ P'.typeABoxTensor Mm := by
  rw [mem_typeABoxTensor_iff] at hφ
  have hc := typeABoxAct_mem_typeABoxTensor (P := f.cone) hMu hdι
    (f.isLeftBounded_cone_or h h') n a (ψ := Sum.elim φ 0)
    ((mem_typeABoxTensor_iff _ _).2 (by rintro (y | y) <;> simp [hφ]))
  rw [mem_typeABoxTensor_iff] at hc ⊢
  intro y
  simpa [typeABoxMap_apply] using hc (.inr y)

/-- The row vectors of `M ⊠_I cone f` are the pairs of row vectors of `M ⊠_I P` and of
`M ⊠_I P'`. -/
private def typeABoxTensorConeEquiv (f : TypeDAHom P P') :
    f.cone.typeABoxTensor Mm ≃ₗ[R] P.typeABoxTensor Mm × P'.typeABoxTensor Mm where
  toFun ψ :=
    (⟨(ψ : Y ⊕ Y' → M) ∘ Sum.inl, (mem_typeABoxTensor_iff _ _).2 fun y => by
        simpa using (mem_typeABoxTensor_iff _ _).1 ψ.property (.inl y)⟩,
      ⟨(ψ : Y ⊕ Y' → M) ∘ Sum.inr, (mem_typeABoxTensor_iff _ _).2 fun y => by
        simpa using (mem_typeABoxTensor_iff _ _).1 ψ.property (.inr y)⟩)
  invFun p := ⟨Sum.elim p.1 p.2, (mem_typeABoxTensor_iff _ _).2 <| by
    rintro (y | y)
    · simpa using (mem_typeABoxTensor_iff _ _).1 p.1.property y
    · simpa using (mem_typeABoxTensor_iff _ _).1 p.2.property y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := Subtype.ext (funext fun u => by rcases u with u | u <;> rfl)
  right_inv _ := rfl

omit [DecidableEq Y] [DecidableEq Y'] [CharP R 2] in
@[simp]
private theorem coe_typeABoxTensorConeEquiv_fst (f : TypeDAHom P P')
    (ψ : f.cone.typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv f ψ).1 : Y → M) = (ψ : Y ⊕ Y' → M) ∘ Sum.inl :=
  rfl

omit [DecidableEq Y] [DecidableEq Y'] [CharP R 2] in
@[simp]
private theorem coe_typeABoxTensorConeEquiv_snd (f : TypeDAHom P P')
    (ψ : f.cone.typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv f ψ).2 : Y' → M) = (ψ : Y ⊕ Y' → M) ∘ Sum.inr :=
  rfl

omit [DecidableEq Y] [DecidableEq Y'] [CharP R 2] in
@[simp]
private theorem coe_typeABoxTensorConeEquiv_symm_apply (f : TypeDAHom P P')
    (p : P.typeABoxTensor Mm × P'.typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv f).symm p : Y ⊕ Y' → M) = Sum.elim p.1 p.2 :=
  rfl

variable (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
  (h' : P'.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)

/-- **The morphism `M ⊠_I f` of box tensor products over the idempotents** induced by a homomorphism
`f : P → P'` of type `DA` bimodules, from `M ⊠_I P` to `M ⊠_I P'`
(`TauCeti.TypeDAStructure.typeABoxTensorModule`), for a strictly unital `M` over idempotents `ιB s`
that are cycles, when `P` and `P'` are left bounded or the operations of `M` vanish from some arity
on: the restriction of `M ⊠ f` (`TauCeti.TypeDAHom.typeABoxHom`). -/
noncomputable def typeABoxTensorHom (f : TypeDAHom P P') :
    UngradedAInfinityRightModuleHom (P.typeABoxTensorModule hMu hdι h)
      (P'.typeABoxTensorModule hMu hdι h') :=
  (f.typeABoxHom Mm h h').restrict
    (fun n a ψ => by rw [coe_typeABoxTensorModule_act_apply, typeABoxModule_act])
    (fun n a ψ => by rw [coe_typeABoxTensorModule_act_apply, typeABoxModule_act])
    fun n a _ hφ => by
      rw [typeABoxHom_map]
      exact f.typeABoxMap_mem_typeABoxTensor hMu hdι h h' n a hφ

/-- The components of `M ⊠_I f` are those of `M ⊠ f`. -/
@[simp]
theorem coe_typeABoxTensorHom_map_apply (f : TypeDAHom P P') (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor Mm) :
    ((f.typeABoxTensorHom hMu hdι h h').map n a ψ : Y' → M) = f.typeABoxMap Mm n a ψ := by
  rw [typeABoxTensorHom, UngradedAInfinityRightModuleHom.coe_restrict_map_apply, typeABoxHom_map]

/-- The operations of `M ⊠_I cone f`, read on pairs of row vectors of `M ⊠_I P` and of `M ⊠_I P'`,
are block triangular, with off-diagonal components those of `M ⊠_I f`. -/
private theorem typeABoxTensorConeEquiv_act (f : TypeDAHom P P') (n : ℕ) (a : Fin n → A)
    (ψ : f.cone.typeABoxTensor Mm) :
    typeABoxTensorConeEquiv f
        ((f.cone.typeABoxTensorModule hMu hdι (f.isLeftBounded_cone_or h h')).act n a ψ) =
      ((P.typeABoxTensorModule hMu hdι h).act n a (typeABoxTensorConeEquiv f ψ).1,
        (P'.typeABoxTensorModule hMu hdι h').act n a (typeABoxTensorConeEquiv f ψ).2 +
          (f.typeABoxTensorHom hMu hdι h h').map n a (typeABoxTensorConeEquiv f ψ).1) :=
  Prod.ext (Subtype.ext (funext fun y => by
      simp [f.typeABoxAct_cone_apply_inl Mm h h']))
    (Subtype.ext (funext fun y => by simp [f.typeABoxAct_cone_apply_inr Mm h h']))

/-- **`M ⊠_I –` is additive**: `M ⊠_I (f + g) = M ⊠_I f + M ⊠_I g`. -/
@[simp]
theorem typeABoxTensorHom_add (f g : TypeDAHom P P') :
    (f + g).typeABoxTensorHom hMu hdι h h' =
      f.typeABoxTensorHom hMu hdι h h' + g.typeABoxTensorHom hMu hdι h h' :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun ψ => Subtype.ext <| by
      simp [typeABoxMap_add Mm h h']

/-- **`M ⊠_I –` sends zero to zero**: every component of `M ⊠_I 0` vanishes. Morphisms of
ungraded `A∞` modules carry no zero instance, so the law is stated on the components. -/
@[simp]
theorem typeABoxTensorHom_zero_map (n : ℕ) :
    ((0 : TypeDAHom P P').typeABoxTensorHom hMu hdι h h').map n = 0 :=
  MultilinearMap.ext fun a => LinearMap.ext fun ψ => Subtype.ext <| by
    simp [typeABoxMap_zero Mm h h']

/-- **The identity induces the identity**: for idempotents `ιB s` that are idempotent cycles,
`M ⊠_I id` is the identity morphism of `M ⊠_I P`. Its only component is
`ψ ↦ (y ↦ m₂(ψ y, ιB (idem y)))` (`TauCeti.TypeDAHom.typeABoxMap_id_apply`), which fixes the row
vectors of `M ⊠_I P`. -/
@[simp]
theorem typeABoxTensorHom_id (hι : ∀ s, IsIdempotentElem (ιB s)) :
    (id P hι hdι).typeABoxTensorHom hMu hdι h h =
      UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule hMu hdι h) := by
  refine UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun ψ => Subtype.ext <| funext fun y => ?_
  rw [coe_typeABoxTensorHom_map_apply, typeABoxMap_id_apply P Mm hι hdι hMu h]
  cases n with
  | zero =>
    rw [ite_eq_left rfl, UngradedAInfinityRightModuleHom.id_map_zero]
    exact (mem_typeABoxTensor_iff _ _).1 ψ.property y
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), UngradedAInfinityRightModuleHom.id_map_add_one]
    simp

/-! ### Homotopies -/

variable (hι : ∀ s, IsIdempotentElem (ιB s)) {f g : TypeDAHom P P'} (H : f.Homotopy g)

include h h' in
/-- **The components of `M ⊠ (id, h)` at the copy of `P` are those of `M ⊠ id`.** Give the
generators of `P`, of the copy of `P` in `cone (f + g)` and of `P'` the levels `0`, `1` and `2`;
the mapping cone of `(id, h) : P → cone (f + g)` does not lower them, and on the interval `[0, 1]`
it is the mapping cone of the identity. -/
private theorem typeABoxMap_toConeHom_apply_inl (n : ℕ) (a : Fin n → A) (φ : Y → M) (y : Y) :
    (H.toConeHom hι hdι).typeABoxMap Mm n a φ (.inl y) =
      (id P hι hdι).typeABoxMap Mm n a φ y := by
  have hc := (H.toConeHom hι hdι).cone.typeABoxAct_apply_eq_of_restrict Mm
    (Homotopy.toConeLevel Y Y') (H.toConeHom_cone_coeff_eq_zero_of_lt hι hdι)
    (isLeftBounded_cone_or _ h (isLeftBounded_cone_or _ h h'))
    (D' := (id P hι hdι).cone) (isLeftBounded_cone_or _ h h)
    (e := Sum.map _root_.id Sum.inl) (Function.injective_id.sumMap Sum.inl_injective)
    (by rintro n c (u | u) (u' | u') <;> simp) n a (Sum.elim φ 0) (.inr y) (by
      rintro _ (v | v | v) _ _ h
      · exact ⟨.inl v, rfl⟩
      · exact ⟨.inr v, rfl⟩
      · simp at h)
  have he : (Sum.elim φ 0 : Y ⊕ (Y ⊕ Y') → M) ∘ Sum.map _root_.id Sum.inl = Sum.elim φ 0 :=
    funext fun u => by rcases u with u | u <;> rfl
  rw [he] at hc
  rw [typeABoxMap_apply, typeABoxMap_apply]
  exact hc

/-- **The homotopy `M ⊠_I H` between `M ⊠_I f` and `M ⊠_I g`** induced by a homotopy `H` between
homomorphisms `f` and `g` of type `DA` bimodules, for a strictly unital `M` over idempotents `ιB s`
that are idempotent cycles, when `P` and `P'` are left bounded or the operations of `M` vanish from
some arity on. The homotopy `H` is the homomorphism `(id, h)` from `P` to the mapping cone of
`f + g` (`TauCeti.TypeDAHom.Homotopy.toConeHom`), and `M ⊠_I cone (f + g)` is block triangular with
off-diagonal part `M ⊠_I f + M ⊠_I g`. The components of `M ⊠_I (id, h)` at the copy of `P` are
those of `M ⊠_I id`, the identity (`TauCeti.TypeDAHom.typeABoxTensorHom_id`), so its components at
`P'` form a homotopy (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofConeHom`). -/
noncomputable def typeABoxTensorHomotopy :
    (f.typeABoxTensorHom hMu hdι h h').Homotopy (g.typeABoxTensorHom hMu hdι h h') :=
  UngradedAInfinityRightModuleHom.Homotopy.ofConeHom
    ((f + g).cone.typeABoxTensorModule hMu hdι (isLeftBounded_cone_or _ h h'))
    (typeABoxTensorConeEquiv (f + g))
    (fun n a ψ => by
      rw [typeABoxTensorConeEquiv_act, typeABoxTensorHom_add,
        UngradedAInfinityRightModuleHom.add_map, _root_.add_apply])
    ((H.toConeHom hι hdι).typeABoxTensorHom hMu hdι h (isLeftBounded_cone_or _ h h'))
    (fun n a ψ => by
      rw [← typeABoxTensorHom_id hMu hdι h hι]
      refine Subtype.ext (funext fun y => ?_)
      simp [-typeABoxTensorHom_id, typeABoxMap_toConeHom_apply_inl hdι h h' hι H])

/-- The components of `M ⊠_I H` are the components of `M ⊠ (id, h)` at the generators of `P'`. -/
@[simp]
theorem coe_typeABoxTensorHomotopy_map_apply (n : ℕ) (a : Fin n → A) (ψ : P.typeABoxTensor Mm)
    (y : Y') :
    ((typeABoxTensorHomotopy hMu hdι h h' hι H).map n a ψ : Y' → M) y =
      (H.toConeHom hι hdι).typeABoxMap Mm n a ψ (.inr y) := by
  simp [typeABoxTensorHomotopy]

/-! ### Composites -/

section Comp

variable {Y'' : Type*} [Fintype Y''] [DecidableEq Y''] {P'' : TypeDAStructure dA dB ιB Y''}
  (h'' : P''.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
  (hdB : IsUngradedDGAlgebra dB) (f : TypeDAHom P P') (g : TypeDAHom P' P'')

include h h' h'' in
/-- The components of `M ⊠ fromBlocks (g ∘ f) 0 0 g` on the row vectors at the generators of `P`,
at the first copy of `P''`, are those of `M ⊠ (g ∘ f)`: the generators of `P` and of the first copy
of `P''` span the interval of levels `[0, 1]`, on which the mapping cone is that of `g ∘ f`. -/
private theorem typeABoxMap_compConeHom_apply_inl_inl (n : ℕ) (a : Fin n → A)
    (φ : Y → M) (y : Y'') :
    (compConeHom hdB hι hdι g f).typeABoxMap Mm n a (Sum.elim φ 0) (.inl y) =
      (g.comp f hdB).typeABoxMap Mm n a φ y := by
  have hc := (compConeHom hdB hι hdι g f).cone.typeABoxAct_apply_eq_of_restrict Mm
    (compConeLevel Y Y' Y'') (compConeHom_cone_coeff_eq_zero_of_lt hdB hι hdι g f)
    (isLeftBounded_cone_or _ (f.isLeftBounded_cone_or h h') (isLeftBounded_cone_or _ h'' h''))
    (D' := (g.comp f hdB).cone) (isLeftBounded_cone_or _ h h'')
    (e := Sum.map Sum.inl Sum.inl) (Sum.inl_injective.sumMap Sum.inl_injective)
    (by rintro n c (u | u) (u' | u') <;> simp) n a
    (Sum.elim (Sum.elim φ 0) 0) (.inr y) (by
      rintro ((v₀ | v₀) | (v₀ | v₀)) ((v | v) | (v | v)) _ _ _ <;> simp_all)
  have he : (Sum.elim (Sum.elim φ 0) 0 : (Y ⊕ Y') ⊕ (Y'' ⊕ Y'') → M) ∘ Sum.map Sum.inl Sum.inl =
      Sum.elim φ 0 :=
    funext fun u => by rcases u with u | u <;> rfl
  rw [he] at hc
  rw [typeABoxMap_apply, typeABoxMap_apply]
  exact hc

include h h' h'' in
/-- The components of `M ⊠ fromBlocks (g ∘ f) 0 0 g` on the row vectors at the generators of `P'`
vanish at the first copy of `P''`, of lower level. -/
private theorem typeABoxMap_compConeHom_apply_inr_inl (n : ℕ) (a : Fin n → A)
    (φ : Y' → M) (y : Y'') :
    (compConeHom hdB hι hdι g f).typeABoxMap Mm n a (Sum.elim 0 φ) (.inl y) = 0 := by
  rw [typeABoxMap_apply]
  refine (compConeHom hdB hι hdι g f).cone.typeABoxAct_apply_eq_zero_of_lt Mm
    (compConeLevel Y Y' Y'') (compConeHom_cone_coeff_eq_zero_of_lt hdB hι hdι g f)
    (isLeftBounded_cone_or _ (f.isLeftBounded_cone_or h h') (isLeftBounded_cone_or _ h'' h''))
    n a _ _ ?_
  rintro ((v₀ | v₀) | (v₀ | v₀)) h₀ <;> simp_all

include h h' h'' in
/-- The components of `M ⊠ fromBlocks (g ∘ f) 0 0 g` on the row vectors at the generators of `P'`,
at the second copy of `P''`, are those of `M ⊠ g`: the generators of `P'` and of the second copy of
`P''` span the interval of levels `[2, 3]`, on which the mapping cone is that of `g`. -/
private theorem typeABoxMap_compConeHom_apply_inr_inr (n : ℕ) (a : Fin n → A)
    (φ : Y' → M) (y : Y'') :
    (compConeHom hdB hι hdι g f).typeABoxMap Mm n a (Sum.elim 0 φ) (.inr y) =
      g.typeABoxMap Mm n a φ y := by
  have hc := (compConeHom hdB hι hdι g f).cone.typeABoxAct_apply_eq_of_restrict Mm
    (compConeLevel Y Y' Y'') (compConeHom_cone_coeff_eq_zero_of_lt hdB hι hdι g f)
    (isLeftBounded_cone_or _ (f.isLeftBounded_cone_or h h') (isLeftBounded_cone_or _ h'' h''))
    (D' := g.cone) (g.isLeftBounded_cone_or h' h'')
    (e := Sum.map Sum.inr Sum.inr) (Sum.inr_injective.sumMap Sum.inr_injective)
    (by rintro n c (u | u) (u' | u') <;> simp) n a
    (Sum.elim (Sum.elim 0 φ) 0) (.inr y) (by
      rintro ((v₀ | v₀) | (v₀ | v₀)) ((v | v) | (v | v)) _ _ _ <;> simp_all)
  have he : (Sum.elim (Sum.elim 0 φ) 0 : (Y ⊕ Y') ⊕ (Y'' ⊕ Y'') → M) ∘ Sum.map Sum.inr Sum.inr =
      Sum.elim φ 0 :=
    funext fun u => by rcases u with u | u <;> rfl
  rw [he] at hc
  rw [typeABoxMap_apply, typeABoxMap_apply]
  exact hc

/-- **The homotopy between `(M ⊠_I g) ∘ (M ⊠_I f)` and `M ⊠_I (g ∘ f)`** for homomorphisms
`f : P → P'` and `g : P' → P''` of type `DA` bimodules, for a strictly unital `M` over idempotents
`ιB s` that are idempotent cycles and a differential `dB`, when `P`, `P'` and `P''` are left bounded
or the operations of `M` vanish from some arity on. The homomorphism `fromBlocks (g ∘ f) 0 0 g` from
the mapping cone of `f` to that of the identity of `P''` (`TauCeti.TypeDAHom.compConeHom`) induces a
morphism from `M ⊠_I cone f` to `M ⊠_I cone id`, with no block from `M ⊠_I P'` to the first copy of
`M ⊠_I P''` and diagonal blocks `M ⊠_I (g ∘ f)` and `M ⊠_I g`; its corner is a homotopy between
`(M ⊠_I g) ∘ (M ⊠_I f)` and `(M ⊠_I id) ∘ M ⊠_I (g ∘ f)`
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofConeHomCorner`), and `M ⊠_I id` is the
identity. As for the box tensor product of two type `DA` bimodules, the second factor sees
composites only up to homotopy. -/
noncomputable def typeABoxTensorHomCompHomotopy :
    ((g.typeABoxTensorHom hMu hdι h' h'').comp (f.typeABoxTensorHom hMu hdι h h')).Homotopy
      ((g.comp f hdB).typeABoxTensorHom hMu hdι h h'') :=
  (UngradedAInfinityRightModuleHom.Homotopy.ofConeHomCorner (f.typeABoxTensorHom hMu hdι h h')
    ((id P'' hι hdι).typeABoxTensorHom hMu hdι h'' h'')
    (f.cone.typeABoxTensorModule hMu hdι (f.isLeftBounded_cone_or h h'))
    (typeABoxTensorConeEquiv f) (typeABoxTensorConeEquiv_act hMu hdι h h' f)
    ((id P'' hι hdι).cone.typeABoxTensorModule hMu hdι (isLeftBounded_cone_or _ h'' h''))
    (typeABoxTensorConeEquiv (id P'' hι hdι)) (typeABoxTensorConeEquiv_act hMu hdι h'' h'' _)
    ((compConeHom hdB hι hdι g f).typeABoxTensorHom hMu hdι (f.isLeftBounded_cone_or h h')
      (isLeftBounded_cone_or _ h'' h''))
    ((g.comp f hdB).typeABoxTensorHom hMu hdι h h'') (g.typeABoxTensorHom hMu hdι h' h'')
    (fun n a φ => Subtype.ext (funext fun y => by
      simpa using typeABoxMap_compConeHom_apply_inl_inl hdι h h' hι h'' hdB f g n a φ y))
    (fun n a φ => Prod.ext (Subtype.ext (funext fun y => by
        simpa using typeABoxMap_compConeHom_apply_inr_inl hdι h h' hι h'' hdB f g n a φ y))
      (Subtype.ext (funext fun y => by
        simpa using
          typeABoxMap_compConeHom_apply_inr_inr hdι h h' hι h'' hdB f g n a φ y)))).trans
    (UngradedAInfinityRightModuleHom.Homotopy.ofEq (by
      rw [typeABoxTensorHom_id hMu hdι h'' hι, UngradedAInfinityRightModuleHom.id_comp]))

/-- The components of the homotopy between `(M ⊠_I g) ∘ (M ⊠_I f)` and `M ⊠_I (g ∘ f)` are the
components of `M ⊠ fromBlocks (g ∘ f) 0 0 g` from the row vectors at the generators of `P` to the
second copy of `P''`. -/
@[simp]
theorem coe_typeABoxTensorHomCompHomotopy_map_apply (n : ℕ) (a : Fin n → A)
    (ψ : P.typeABoxTensor Mm) (y : Y'') :
    ((typeABoxTensorHomCompHomotopy hMu hdι h h' hι h'' hdB f g).map n a ψ : Y'' → M) y =
      (compConeHom hdB hι hdι g f).typeABoxMap Mm n a (Sum.elim ψ 0) (.inr y) := by
  simp [typeABoxTensorHomCompHomotopy]

/-- **Homotopy invariance of `M ⊠_I P` in `P`.** Let `f : P → P'` and `g : P' → P` be homomorphisms
of type `DA` bimodules and `H` a homotopy between `g ∘ f` and the identity of `P`. For a strictly
unital `M` over idempotents `ιB s` that are idempotent cycles and a differential `dB`, when `P` and
`P'` are left bounded or the operations of `M` vanish from some arity on, `(M ⊠_I g) ∘ (M ⊠_I f)` is
homotopic to the identity of `M ⊠_I P`: compose the homotopy to `M ⊠_I (g ∘ f)`
(`TauCeti.TypeDAHom.typeABoxTensorHomCompHomotopy`) with `M ⊠_I H`
(`TauCeti.TypeDAHom.typeABoxTensorHomotopy`), and use `M ⊠_I id = id`
(`TauCeti.TypeDAHom.typeABoxTensorHom_id`). Applied with `P` and `P'` in both orders, a homotopy
equivalence from `P` to `P'` induces one from `M ⊠_I P` to `M ⊠_I P'`. -/
theorem nonempty_homotopy_comp_typeABoxTensorHom_id {g : TypeDAHom P' P}
    (H : (g.comp f hdB).Homotopy (id P hι hdι)) :
    Nonempty (((g.typeABoxTensorHom hMu hdι h' h).comp (f.typeABoxTensorHom hMu hdι h h')).Homotopy
      (UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule hMu hdι h))) := by
  have H' := typeABoxTensorHomotopy hMu hdι h h hι H
  rw [typeABoxTensorHom_id hMu hdι h hι] at H'
  exact ⟨(typeABoxTensorHomCompHomotopy hMu hdι h h' hι h hdB f g).trans H'⟩

end Comp

end BoxTensor

end TypeDAHom

/-! ### The projection onto the box tensor product over the idempotents -/

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [CharP R 2]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule dB M} (hMu : Mm.IsStrictlyUnital ιB)
  (hdι : ∀ s, dB (ιB s) = 0) (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)

/-- **The projection onto `M ⊠_I P` commutes with the operations**: for idempotent cycles `ιB s`,
the projection `ψ ↦ (y ↦ m₂(ψ y, ιB (idem y)))` of `M ⊠ P` onto `M ⊠_I P` carries the operations
of `M ⊠ P` to those of `M ⊠_I P`, because it is the strict morphism `M ⊠ id`
(`TauCeti.TypeDAHom.typeABoxMap_id_apply`). So `M ⊠_I P` is a direct summand of `M ⊠ P` as an `A∞`
module. -/
theorem typeABoxTensorProj_typeABoxAct (hι : ∀ s, IsIdempotentElem (ιB s)) (n : ℕ)
    (a : Fin n → A) (ψ : Y → M) :
    P.typeABoxTensorProj Mm hMu hdι hι (P.typeABoxAct Mm n a ψ) =
      (P.typeABoxTensorModule hMu hdι h).act n a (P.typeABoxTensorProj Mm hMu hdι hι ψ) := by
  have hmap (b : Fin 0 → A) (φ : Y → M) :
      ((TypeDAHom.id P hι hdι).typeABoxHom Mm h h).map 0 b φ =
        P.typeABoxTensorProj Mm hMu hdι hι φ := by
    funext y
    rw [TypeDAHom.typeABoxHom_map, TypeDAHom.typeABoxMap_id_apply P Mm hι hdι hMu h,
      ite_eq_left rfl, coe_typeABoxTensorProj_apply]
  have hact := ((TypeDAHom.id P hι hdι).typeABoxHom Mm h h).map_zero_act_of_map_add_one_eq_zero
    (fun k => MultilinearMap.ext fun b => LinearMap.ext fun φ => funext fun y => by
      rw [TypeDAHom.typeABoxHom_map, TypeDAHom.typeABoxMap_id_apply P Mm hι hdι hMu h,
        ite_eq_right k.succ_ne_zero]
      rfl) Fin.elim0 n a ψ
  rw [hmap, hmap, typeABoxModule_act] at hact
  exact Subtype.ext (hact.trans (coe_typeABoxTensorModule_act_apply hMu hdι h n a _).symm)

/-- The inclusion of `M ⊠_I P` into `M ⊠ P`, as a strict morphism of `A∞` modules. -/
noncomputable def typeABoxTensorToTypeABoxModule :
    UngradedAInfinityRightModuleHom (P.typeABoxTensorModule hMu hdι h) (P.typeABoxModule Mm h) :=
  .ofLinearMap _ _ (P.typeABoxTensor Mm).subtype fun n a ψ => by
    rw [Submodule.subtype_apply, Submodule.subtype_apply, coe_typeABoxTensorModule_act_apply,
      typeABoxModule_act]

/-- The projection of `M ⊠ P` onto `M ⊠_I P` (`TauCeti.TypeDAStructure.typeABoxTensorProj`), as a
strict morphism of `A∞` modules, when the `ιB s` are idempotent cycles. -/
noncomputable def typeABoxModuleToTypeABoxTensor (hι : ∀ s, IsIdempotentElem (ιB s)) :
    UngradedAInfinityRightModuleHom (P.typeABoxModule Mm h) (P.typeABoxTensorModule hMu hdι h) :=
  .ofLinearMap _ _ (P.typeABoxTensorProj Mm hMu hdι hι) fun n a ψ => by
    rw [typeABoxModule_act, typeABoxTensorProj_typeABoxAct]

/-- The inclusion of `M ⊠_I P` into `M ⊠ P` sends a row vector to itself. -/
@[simp]
theorem typeABoxTensorToTypeABoxModule_map_zero (a : Fin 0 → A) (ψ : P.typeABoxTensor Mm) :
    (typeABoxTensorToTypeABoxModule hMu hdι h).map 0 a ψ = ψ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_zero ..

/-- The inclusion of `M ⊠_I P` into `M ⊠ P` has no higher components. -/
@[simp]
theorem typeABoxTensorToTypeABoxModule_map_add_one (n : ℕ) :
    (typeABoxTensorToTypeABoxModule hMu hdι h).map (n + 1) = 0 :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_add_one ..

/-- The linear part of the projection of `M ⊠ P` onto `M ⊠_I P` is the projection of row
vectors. -/
@[simp]
theorem typeABoxModuleToTypeABoxTensor_map_zero (hι : ∀ s, IsIdempotentElem (ιB s)) (a : Fin 0 → A)
    (ψ : Y → M) :
    (typeABoxModuleToTypeABoxTensor hMu hdι h hι).map 0 a ψ =
      P.typeABoxTensorProj Mm hMu hdι hι ψ :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_zero ..

/-- The projection of `M ⊠ P` onto `M ⊠_I P` has no higher components. -/
@[simp]
theorem typeABoxModuleToTypeABoxTensor_map_add_one (hι : ∀ s, IsIdempotentElem (ιB s)) (n : ℕ) :
    (typeABoxModuleToTypeABoxTensor hMu hdι h hι).map (n + 1) = 0 :=
  UngradedAInfinityRightModuleHom.ofLinearMap_map_add_one ..

/-- **`M ⊠_I P` is a direct summand of `M ⊠ P`** as an `A∞` module, when the `ιB s` are idempotent
cycles: the projection retracts the inclusion. -/
@[simp]
theorem typeABoxModuleToTypeABoxTensor_comp_typeABoxTensorToTypeABoxModule
    (hι : ∀ s, IsIdempotentElem (ιB s)) :
    (typeABoxModuleToTypeABoxTensor hMu hdι h hι).comp (typeABoxTensorToTypeABoxModule hMu hdι h) =
      UngradedAInfinityRightModuleHom.id (P.typeABoxTensorModule hMu hdι h) :=
  UngradedAInfinityRightModuleHom.ofLinearMap_comp_ofLinearMap_eq_id _ _
    (P.typeABoxTensorProj_coe Mm hMu hdι hι)

end TypeDAStructure

end TauCeti
