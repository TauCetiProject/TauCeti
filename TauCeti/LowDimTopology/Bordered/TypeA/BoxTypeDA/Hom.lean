/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.ConeHom
public import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.TwistedDifferential
import TauCeti.LinearAlgebra.Pi.Prod

/-!
# Homotopy invariance of `M ⊠ P` in the type `A` module

Let `P = ^B P_A` be a type `DA` bimodule (`TauCeti.TypeDAStructure`) with generators `Y`, over a
ring of characteristic two. For an `A∞` right module `M` over `B`, the box tensor product `M ⊠ P` is
the `A∞` module over `A` on the row vectors `Y → M` of
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA` (`TauCeti.TypeDAStructure.typeABoxModule`),
defined when `P` is left bounded or the operations of `M` vanish from some arity on. This file shows
that it is a functor of `M`, and that it carries homotopy equivalences of type `A` modules to
homotopy equivalences of type `A` modules.

**Boundedness.** Every construction below holds under either one-sided boundedness condition: `P` is
left bounded (`TauCeti.TypeDAStructure.IsLeftBounded`), and nothing is asked of the modules,
morphisms and homotopies; or the operations of the modules and the components of the morphisms and
homotopies vanish from some arity on, and nothing is asked of `P`. The first case is needed even for
bounded modules, since the morphisms and homotopies comparing them, such as those of the bar
resolution, may have components of every arity. Each boundedness hypothesis is stated as the
disjunction of the two conditions, and the disjunctions pass to mapping cones, sums and composites
(`TauCeti.TypeDAStructure.isLeftBounded_or_exists_cone_act_eq_zero`).

* **Morphisms.** A morphism `f` of `A∞` modules from `M` to `M'` induces the morphism `f ⊠ P` from
  `M ⊠ P` to `M' ⊠ P` (`TauCeti.TypeDAStructure.typeABoxHom`). Its component
  `(f ⊠ P)_{n+1}(ψ, a₁, …, aₙ)` sums, over the cuts of `a₁, …, aₙ` into `k` consecutive, possibly
  empty, blocks, the component `f_{k+1}` of the matrix morphism on `ψ` and the coefficient matrices
  `δ` of the blocks (`TauCeti.TypeDAStructure.exists_forall_ge_typeABoxMapOfHom_apply`), as the
  operations of `M ⊠ P` do with the operations of `M`. These components are the off-diagonal
  components of the operations of `C ⊠ P`, where `C` is the mapping cone of `f`
  (`TauCeti.UngradedAInfinityRightModuleHom.cone`): on row vectors with values in `M × M'` those
  operations are block triangular (`TauCeti.TypeDAStructure.typeABoxAct_cone_apply`), and since
  `C ⊠ P` is an `A∞` module, its off-diagonal components form a morphism
  (`TauCeti.UngradedAInfinityRightModuleHom.ofCone`).
* **Functoriality.** Strict morphisms induce strict morphisms
  (`TauCeti.TypeDAStructure.typeABoxMapOfHom_apply_of_map_add_one_eq_zero`), the identity induces
  the identity (`TauCeti.TypeDAStructure.typeABoxHom_id`), sums induce sums
  (`TauCeti.TypeDAStructure.typeABoxHom_add`), and composites induce composites
  (`TauCeti.TypeDAStructure.typeABoxHom_comp`). For composites, the operations of `M ⊠ P` with
  inputs `a₁, …, aₙ` are the component at `n` of a differential twisted by the block matrix of
  `a₁, …, aₙ`, whose components at the intermediate points `j` are the operations on the first `j`
  inputs (`TauCeti.TypeDAStructure.twistedDifferential_blockMatrix_single_zero_apply`, and
  `TauCeti.TypeDAStructure.twistedDifferential_blockMatrix_single_apply_last` for the operations
  from `j` on). So the component of `(g ⊠ P) ∘ (f ⊠ P)` with `n` inputs is the composite of the
  maps induced by `f` and `g` along that block matrix, which is the map induced by `g ∘ f`
  (`TauCeti.UngradedAInfinityRightModuleHom.snd_twistedDifferential_cone_comp`); this composition
  law uses no structure equation of the block matrix, whose curvature does not vanish.
* **Homotopies.** A homotopy `H` between `f` and `g` is a morphism `(id, H)` from `M` into the
  mapping cone of `f + g` (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`). The
  morphism it induces lands in the box tensor product of `P` with that cone, which is block
  triangular with off-diagonal part `(f + g) ⊠ P = f ⊠ P + g ⊠ P`, and its first components are
  those of `id ⊠ P = id`. So its second components form a homotopy `H ⊠ P` between `f ⊠ P` and
  `g ⊠ P` (`TauCeti.TypeDAStructure.typeABoxHomotopy`,
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofConeHom`).
* **Homotopy invariance.** For morphisms `f` from `M` to `M'` and `g` from `M'` to `M` and a
  homotopy between `g ∘ f` and the identity, `(g ⊠ P) ∘ (f ⊠ P)` is homotopic to the identity of
  `M ⊠ P` (`TauCeti.TypeDAStructure.typeABoxHomotopyId`). With the same statement for `f ∘ g`, a
  homotopy equivalence of type `A` modules induces a homotopy equivalence `M ⊠ P ≃ M' ⊠ P` of type
  `A` modules over `A`.
* **Strict units.** When the type `A` modules, morphisms and homotopies are strictly unital for the
  idempotents of `B`, and `P` for those of `A`, so are `f ⊠ P` and `H ⊠ P` for the idempotents of
  `A` (`TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxHom`,
  `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxHomotopy`).

## Main definitions

* `TauCeti.TypeDAStructure.typeABoxMapOfHom`: the components of `f ⊠ P`.
* `TauCeti.TypeDAStructure.typeABoxHom`: the morphism `f ⊠ P` from `M ⊠ P` to `M' ⊠ P`.
* `TauCeti.TypeDAStructure.typeABoxHomotopy`: the homotopy `H ⊠ P` between `f ⊠ P` and `g ⊠ P`.
* `TauCeti.TypeDAStructure.typeABoxHomotopyId`: the homotopy between `(g ⊠ P) ∘ (f ⊠ P)` and the
  identity induced by a homotopy between `g ∘ f` and the identity.

## Main results

* `TauCeti.TypeDAStructure.exists_forall_ge_typeABoxMapOfHom_apply` and
  `TauCeti.TypeDAStructure.typeABoxMapOfHom_apply_eq_sum`: the components of `f ⊠ P` as sums over
  cuts and paths of generators, for each number of inputs and, for bounded modules and morphisms,
  uniformly.
* `TauCeti.TypeDAStructure.typeABoxAct_cone_apply`: the operations of the box tensor product with
  a mapping cone are block triangular.
* `TauCeti.TypeDAStructure.typeABoxHom_id`, `TauCeti.TypeDAStructure.typeABoxHom_add` and
  `TauCeti.TypeDAStructure.typeABoxHom_comp`: functoriality in morphisms of type `A` modules.
* `TauCeti.TypeDAStructure.exists_forall_ge_typeABoxHomotopy_map_apply` and
  `TauCeti.TypeDAStructure.typeABoxHomotopy_map_apply_eq_sum`: the components of `H ⊠ P` as sums
  over cuts and paths of generators, likewise.
* `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxHom` and
  `TauCeti.TypeDAStructure.isStrictlyUnital_typeABoxHomotopy`: strict unitality.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DA` bimodules, their functoriality and
  homotopy invariance).
-/

public section

open Finset

namespace TauCeti

open UngradedAInfinityRightModuleHom

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] (P : TypeDAStructure dA dB ιB Y) {M M' M'' : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Mm : UngradedAInfinityRightModule dB M} {Mm' : UngradedAInfinityRightModule dB M'}
  {Mm'' : UngradedAInfinityRightModule dB M''}

/-! ### The components of `f ⊠ P` -/

/-- The **components of `f ⊠ P`**, for a morphism `f` of `A∞` modules from `M` to `M'`: the
`M'`-components of the operations of the box tensor product of `P` with the mapping cone of `f`,
on row vectors with values in `M`. When `P` is left bounded, or the modules and the morphism are
bounded, the component `(f ⊠ P)_{n+1}(ψ, a₁, …, aₙ)` sums, over the cuts of `a₁, …, aₙ` into
consecutive, possibly empty, blocks, the components of `f` on `ψ` and the coefficient matrices of
the blocks (`TauCeti.TypeDAStructure.exists_forall_ge_typeABoxMapOfHom_apply`). -/
noncomputable def typeABoxMapOfHom (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) ((Y → M) →ₗ[R] Y → M') where
  toFun a := (LinearMap.snd R M M').compLeft Y ∘ₗ P.typeABoxAct f.cone n a ∘ₗ
    (LinearMap.inl R M M').compLeft Y
  map_update_add' := by
    intro inst a i u v
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    ext ψ y
    simp [MultilinearMap.map_update_add]
  map_update_smul' := by
    intro inst a i c u
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    ext ψ y
    simp [MultilinearMap.map_update_smul]

theorem typeABoxMapOfHom_apply (f : UngradedAInfinityRightModuleHom Mm Mm') (n : ℕ)
    (a : Fin n → A) (ψ : Y → M) (y : Y) :
    P.typeABoxMapOfHom f n a ψ y = (P.typeABoxAct f.cone n a (fun y => (ψ y, 0)) y).2 :=
  (rfl)

/-- Where the operation of the box tensor product with the mapping cone of `f` is a sum over the
lengths `k < K` and the paths, so is the component of `f ⊠ P`. -/
private theorem typeABoxMapOfHom_apply_of_typeABoxAct_eq_sum
    (f : UngradedAInfinityRightModuleHom Mm Mm') {K n : ℕ} {a : Fin n → A} {ψ : Y → M}
    (h : P.typeABoxAct f.cone n a (fun y => (ψ y, 0)) =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then
          (f.cone.matrix Y).act k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ))
            (fun y => (ψ y, 0)) else 0) (y : Y) :
    P.typeABoxMapOfHom f n a ψ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y,
        if w (Fin.last k) = y then
          f.map k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            (ψ (w 0))
        else 0
      else 0 := by
  rw [typeABoxMapOfHom_apply, h, Finset.sum_apply, Prod.snd_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply, Prod.snd_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [UngradedAInfinityRightModule.matrix_act, f.snd_matrixAct_cone_apply_inl]
  · rfl

/-- **The components of `f ⊠ P` as finite sums over cuts and paths.** If `P` is left bounded or the
operations of the mapping cone of `f` vanish from some arity on, then for each `n` there is a `K₀`
such that, for every `K ≥ K₀`, `(f ⊠ P)_{n+1}(ψ, a₁, …, aₙ)` has `y`-component the sum, over the
lengths `k < K`, the paths `0 = x₀ → ⋯ → x_k = n` cutting `a₁, …, aₙ` into blocks and the paths
`w₀ → ⋯ → w_k = y` of generators of `P`, of `f_{k+1}(ψ w₀, δ x₀ x₁ w₀ w₁, …)`, the entries of the
block matrix along the two paths. When the operations of the mapping cone vanish from arity `K` on,
this holds for that `K` and all `n` (`TauCeti.TypeDAStructure.typeABoxMapOfHom_apply_eq_sum`). -/
theorem exists_forall_ge_typeABoxMapOfHom_apply (f : UngradedAInfinityRightModuleHom Mm Mm')
    (h : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.act k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (a : Fin n → A) (ψ : Y → M) (y : Y),
      P.typeABoxMapOfHom f n a ψ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y,
          if w (Fin.last k) = y then
            f.map k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
              (ψ (w 0))
          else 0
        else 0 :=
  let ⟨K₀, hK₀⟩ := P.exists_forall_ge_typeABoxAct_apply f.cone h n
  ⟨K₀, fun K hK a _ => P.typeABoxMapOfHom_apply_of_typeABoxAct_eq_sum f (hK₀ K hK a _)⟩

/-- **The components of `f ⊠ P` as sums over cuts and paths.** If the operations of the mapping
cone of `f` vanish from arity `K` on, `(f ⊠ P)_{n+1}(ψ, a₁, …, aₙ)` has `y`-component the sum,
over the lengths `k < K`, the paths `0 = x₀ → ⋯ → x_k = n` cutting `a₁, …, aₙ` into blocks and the
paths `w₀ → ⋯ → w_k = y` of generators of `P`, of `f_{k+1}(ψ w₀, δ x₀ x₁ w₀ w₁, …)`, the entries
of the block matrix along the two paths. -/
theorem typeABoxMapOfHom_apply_eq_sum (f : UngradedAInfinityRightModuleHom Mm Mm') {K : ℕ}
    (hK : ∀ k, K ≤ k → f.cone.act k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M) (y : Y) :
    P.typeABoxMapOfHom f n a ψ y = ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y,
        if w (Fin.last k) = y then
          f.map k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            (ψ (w 0))
        else 0
      else 0 :=
  P.typeABoxMapOfHom_apply_of_typeABoxAct_eq_sum f (P.typeABoxAct_apply f.cone hK n a _) y

/-! ### One-sided boundedness -/

section Boundedness

variable {P}

/-- **One-sided boundedness passes to mapping cones.** If `P` is left bounded, or the operations of
`M` and `M'` and the components of `f` vanish from some arity on, the mapping cone of `f` can be
paired with `P`. -/
theorem isLeftBounded_or_exists_cone_act_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.act k = 0 :=
  hM.elim .inl fun hM => hM'.elim .inl fun hM' =>
    hf.imp_right fun hf => exists_forall_ge_cone_act_eq_zero hM hM' hf

/-- If `P` is left bounded, or the components of `f` and `g` vanish from some arity on, the sum
`f + g` can be paired with `P`. -/
theorem isLeftBounded_or_exists_add_map_eq_zero {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0) :
    P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (f + g).map k = 0 :=
  hf.elim .inl fun hf => hg.imp_right fun hg => exists_forall_ge_add_map_eq_zero hf hg

/-- If `P` is left bounded, or the components of `f` and `g` vanish from some arity on, the
composite `g ∘ f` can be paired with `P`. -/
theorem isLeftBounded_or_exists_comp_map_eq_zero [CharP R 2]
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0) :
    P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (g.comp f).map k = 0 :=
  hf.elim .inl fun hf => hg.imp_right fun hg => exists_forall_ge_comp_map_eq_zero hf hg

end Boundedness

/-- **The box tensor product with a mapping cone is block triangular.** If `P` is left bounded, or
the operations of `M` and `M'` and the components of `f` vanish from some arity on, then on a row
vector `ψ` with values in `M × M'` the operations of the box tensor product of `P` with the mapping
cone of `f` are those of `M ⊠ P` on the first components, and on the second components those of
`M' ⊠ P` plus the components of `f ⊠ P` on the first components. -/
theorem typeABoxAct_cone_apply (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : Y → M × M') (y : Y) :
    P.typeABoxAct f.cone n a ψ y =
      (P.typeABoxAct Mm n a (fun y => (ψ y).1) y,
        P.typeABoxAct Mm' n a (fun y => (ψ y).2) y +
          P.typeABoxMapOfHom f n a (fun y => (ψ y).1) y) := by
  have hC := isLeftBounded_or_exists_cone_act_eq_zero hM hM' hf
  -- The first projection and the second inclusion intertwine the cone with `M` and `M'`.
  have hfst := P.typeABoxAct_comp_apply f.cone Mm (LinearMap.fst R M M')
    (fun n a p => by simp) hC hM n a ψ y
  have hinr := P.typeABoxAct_comp_apply Mm' f.cone (LinearMap.inr R M M')
    (fun n a m => by simp) hM' hC n a (fun y => (ψ y).2) y
  have hsplit : P.typeABoxAct f.cone n a ψ y =
      P.typeABoxAct f.cone n a (fun y => ((ψ y).1, 0)) y +
        P.typeABoxAct f.cone n a (fun y => (0, (ψ y).2)) y := by
    have hψ : ψ = (fun y => ((ψ y).1, 0)) + fun y => (0, (ψ y).2) := funext fun y => by simp
    conv_lhs => rw [hψ]
    rw [map_add, Pi.add_apply]
  refine Prod.ext hfst.symm ?_
  rw [hsplit, Prod.snd_add, ← typeABoxMapOfHom_apply]
  simp only [LinearMap.inr_apply] at hinr
  rw [hinr, add_comm]

/-! ### The morphism `f ⊠ P` -/

/-- **The morphism `f ⊠ P` of box tensor products.** Over a ring of characteristic two, let `f` be
a morphism of `A∞` modules from `M` to `M'`, and suppose that `P` is left bounded, or that the
operations of `M` and `M'` and the components of `f` vanish from some arity on. Then `f` induces a
morphism of `A∞` modules over `A` from `M ⊠ P` to `M' ⊠ P`, with components
`TauCeti.TypeDAStructure.typeABoxMapOfHom`. -/
noncomputable def typeABoxHom [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    UngradedAInfinityRightModuleHom (P.typeABoxModule Mm hM) (P.typeABoxModule Mm' hM') :=
  ofCone (P.typeABoxModule f.cone (isLeftBounded_or_exists_cone_act_eq_zero hM hM' hf))
    (LinearEquiv.arrowProdEquivProdArrow R (fun _ : Y => M) (fun _ : Y => M'))
    (P.typeABoxMapOfHom f) fun n a ψ => by
      simp only [typeABoxModule_act, LinearEquiv.arrowProdEquivProdArrow_apply,
        P.typeABoxAct_cone_apply f hM hM' hf]
      -- The two sides are the same pair of row vectors, up to eta.
      rfl

@[simp]
theorem typeABoxHom_map [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    (P.typeABoxHom f hM hM' hf).map = P.typeABoxMapOfHom f :=
  ofCone_map ..

/-! ### Functoriality -/

/-- **Strict morphisms induce strict morphisms.** If the components of `f` with algebra inputs
vanish, so do those of `f ⊠ P`, and its first component applies the first component of `f` to the
entries of a row vector. -/
theorem typeABoxMapOfHom_apply_of_map_add_one_eq_zero {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : ∀ n, f.map (n + 1) = 0) (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0) (n : ℕ) (a : Fin n → A)
    (ψ : Y → M) (y : Y) :
    P.typeABoxMapOfHom f n a ψ y = if n = 0 then f.map 0 Fin.elim0 (ψ y) else 0 := by
  -- Only the cut of no inputs into no block contributes, since the components of `f` with inputs
  -- vanish; this cut exists only for `n = 0`, where it applies the first component to `ψ`.
  have hf' : ∃ K, ∀ k, K ≤ k → f.map k = 0 := ⟨1, fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hf k⟩
  obtain ⟨K, hK⟩ := P.exists_forall_ge_typeABoxMapOfHom_apply _
    (isLeftBounded_or_exists_cone_act_eq_zero hM hM' (.inr hf')) n
  rw [hK (K + 1) K.le_succ, sum_range_succ', sum_eq_zero fun k _ => by simp [hf], zero_add]
  -- The cut into no block: `x` is constant, so it goes from `0` to `n` only when `n = 0`.
  split_ifs with hn
  · subst hn
    have hw : ∑ w : Fin 1 → Y, (if w (Fin.last 0) = y then f.map 0 Fin.elim0 (ψ (w 0)) else 0) =
        f.map 0 Fin.elim0 (ψ y) := by
      rw [← (Equiv.funUnique (Fin 1) Y).symm.sum_comp]
      simp
    simpa [Subsingleton.elim (fun _ : Fin 0 => _) (Fin.elim0 : Fin 0 → B)] using hw
  · refine sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun hx => ?_
    exact absurd (congrArg Fin.val (hx.2.symm.trans hx.1)) (by simpa using hn)

/-- **The identity induces the identity.** The components of `id ⊠ P` are those of the identity
of `M ⊠ P`. -/
theorem typeABoxMapOfHom_id [CharP R 2]
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    P.typeABoxMapOfHom (UngradedAInfinityRightModuleHom.id Mm) n =
      (UngradedAInfinityRightModuleHom.id (P.typeABoxModule Mm hM)).map n := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun ψ => funext fun y => ?_
  rw [P.typeABoxMapOfHom_apply_of_map_add_one_eq_zero id_map_add_one hM hM]
  cases n <;> simp

/-- **The identity morphism induces the identity morphism** of `M ⊠ P`. -/
@[simp]
theorem typeABoxHom_id [CharP R 2]
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hid : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (UngradedAInfinityRightModuleHom.id Mm).map k = 0) :
    P.typeABoxHom (UngradedAInfinityRightModuleHom.id Mm) hM hM hid =
      UngradedAInfinityRightModuleHom.id (P.typeABoxModule Mm hM) :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => by
    rw [typeABoxHom_map, typeABoxMapOfHom_id P hM]

/-- **Sums induce sums**: the components of `(f + g) ⊠ P` are the sums of those of `f ⊠ P` and
`g ⊠ P`, when `P` is left bounded or the operations of `M` and `M'` and the components of `f` and
`g` vanish from some arity on. -/
theorem typeABoxMapOfHom_add (f g : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0) (n : ℕ) :
    P.typeABoxMapOfHom (f + g) n = P.typeABoxMapOfHom f n + P.typeABoxMapOfHom g n := by
  obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_typeABoxMapOfHom_apply _
    (isLeftBounded_or_exists_cone_act_eq_zero hM hM'
      (isLeftBounded_or_exists_add_map_eq_zero hf hg)) n
  obtain ⟨K₂, hK₂⟩ := P.exists_forall_ge_typeABoxMapOfHom_apply _
    (isLeftBounded_or_exists_cone_act_eq_zero hM hM' hf) n
  obtain ⟨K₃, hK₃⟩ := P.exists_forall_ge_typeABoxMapOfHom_apply _
    (isLeftBounded_or_exists_cone_act_eq_zero hM hM' hg) n
  refine MultilinearMap.ext fun a => LinearMap.ext fun ψ => funext fun y => ?_
  rw [_root_.add_apply, LinearMap.add_apply, Pi.add_apply, hK₁ (K₁ + K₂ + K₃) (by omega),
    hK₂ (K₁ + K₂ + K₃) (by omega), hK₃ (K₁ + K₂ + K₃) (by omega), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  · rw [add_zero]

/-- **Sums of morphisms induce sums of morphisms** of box tensor products. -/
theorem typeABoxHom_add [CharP R 2] (f g : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hfg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (f + g).map k = 0) :
    P.typeABoxHom (f + g) hM hM' hfg = P.typeABoxHom f hM hM' hf + P.typeABoxHom g hM hM' hg :=
  UngradedAInfinityRightModuleHom.ext <| funext fun n => by
    rw [add_map, typeABoxHom_map, typeABoxHom_map, typeABoxHom_map,
      P.typeABoxMapOfHom_add f g hM hM' hf hg n]

/-- The operations of the matrix module of `M` over the pairs of a generator of `P` and a point of
`0, …, n`, along the block matrix of `a₁, …, aₙ`, vanish from some arity on when `P` is left bounded
or the operations of `M` vanish from some arity on. -/
private theorem exists_matrixAct_prod_blockMatrix_eq_zero
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (n : ℕ) :
    ∃ L, ∀ (a : Fin n → A) k, L ≤ k → (Mm.matrixAct (Y × Fin (n + 1)) k fun _ =>
      Matrix.of fun p q => P.blockMatrix a p.2 q.2 p.1 q.1) = 0 := by
  rcases hM with hP | ⟨L, hL⟩
  · obtain ⟨L, hL⟩ := hP.exists_ungradedMatrixAct_prod_blockMatrix_eq_zero n
    exact ⟨L, fun a k hk => by rw [Mm.matrixAct_def, hL (Mm.act k) hk a]⟩
  · exact ⟨L, fun a k hk => by
      rw [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hL k hk), _root_.zero_apply]⟩

/-- **Composites induce composites.** For morphisms `f` from `M` to `M'` and `g` from `M'` to `M''`,
`(g ∘ f) ⊠ P = (g ⊠ P) ∘ (f ⊠ P)`, when `P` is left bounded or the operations of the modules and the
components of the morphisms vanish from some arity on. -/
theorem typeABoxHom_comp [CharP R 2] (g : UngradedAInfinityRightModuleHom Mm' Mm'')
    (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hM'' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm''.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hgf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (g.comp f).map k = 0) :
    P.typeABoxHom (g.comp f) hM hM'' hgf =
      (P.typeABoxHom g hM' hM'' hg).comp (P.typeABoxHom f hM hM' hf) := by
  have hCf := isLeftBounded_or_exists_cone_act_eq_zero hM hM' hf
  have hCg := isLeftBounded_or_exists_cone_act_eq_zero hM' hM'' hg
  have hCgf := isLeftBounded_or_exists_cone_act_eq_zero hM hM'' hgf
  -- The component of the composite with inputs `a₁, …, aₙ` passes through `j` along the paths of
  -- the block matrix of `a₁, …, aₙ`, so it is the composite of the maps induced by `f` and `g`
  -- along that block matrix, which is the map induced by `g ∘ f`.
  refine UngradedAInfinityRightModuleHom.ext <| funext fun n => MultilinearMap.ext fun a =>
    LinearMap.ext fun ψ => funext fun y => ?_
  obtain ⟨Kf, hKf⟩ := P.exists_matrixAct_prod_blockMatrix_eq_zero hCf n
  obtain ⟨Kg, hKg⟩ := P.exists_matrixAct_prod_blockMatrix_eq_zero hCg n
  obtain ⟨Kgf, hKgf⟩ := P.exists_matrixAct_prod_blockMatrix_eq_zero hCgf n
  rw [comp_map_apply, typeABoxHom_map, typeABoxHom_map, typeABoxHom_map, Finset.sum_apply,
    typeABoxMapOfHom_apply, P.typeABoxAct_apply_eq_twistedDifferential _ hCgf]
  -- The components of `f ⊠ P` end at the intermediate point `j`, those of `g ⊠ P` start there.
  simp only [typeABoxMapOfHom_apply,
    ← P.twistedDifferential_blockMatrix_single_zero_apply _ hCf,
    ← P.twistedDifferential_blockMatrix_single_apply_last _ hCg]
  rw [← Prod.snd_sum, ← Finset.sum_apply, ← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  -- Read the iterated matrix modules as matrix modules over `Y × {0, …, n}`, and the row vectors
  -- supported at `0` with values in `M × {0}` through their first components.
  simp only [UngradedAInfinityRightModule.twistedDifferential_matrix_matrix_apply,
    Pi.single_op (fun _ (ψ : Y → M) y => (ψ y, (0 : M'))) (fun _ => rfl),
    Pi.single_op (fun _ (ψ : Y → M) y => (ψ y, (0 : M''))) (fun _ => rfl), Prod.mk.eta]
  exact snd_twistedDifferential_cone_comp (K := Kf + Kg + Kgf) _ g f
    (fun k hk => hKf a k (by omega)) (fun k hk => hKg a k (by omega))
    (fun k hk => hKgf a k (by omega)) _ _

/-! ### Homotopies -/

section Homotopy

variable [CharP R 2] {f g : UngradedAInfinityRightModuleHom Mm Mm'}

variable {P} in
/-- If `P` is left bounded, or the operations of `M` and `M'` and the components of `f`, `g` and `H`
vanish from some arity on, the mapping cone of the morphism `(id, H)` into the mapping cone of
`f + g` can be paired with `P`. -/
theorem isLeftBounded_or_exists_toConeHom_cone_act_eq_zero {H : Homotopy f g}
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.toConeHom.cone.act k = 0 :=
  isLeftBounded_or_exists_cone_act_eq_zero hM
    (isLeftBounded_or_exists_cone_act_eq_zero hM hM'
      (isLeftBounded_or_exists_add_map_eq_zero hf hg))
    (hH.imp_right H.exists_forall_ge_toConeHom_map_eq_zero)

/-- The first components of the map induced by the morphism `(id, H)` into the mapping cone of
`f + g` are those of the map induced by the identity. -/
private theorem fst_typeABoxMapOfHom_toConeHom (H : Homotopy f g)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : Y → M) (y : Y) :
    (P.typeABoxMapOfHom H.toConeHom n a ψ y).1 =
      P.typeABoxMapOfHom (UngradedAInfinityRightModuleHom.id Mm) n a ψ y := by
  obtain ⟨K₁, hK₁⟩ := P.exists_forall_ge_typeABoxMapOfHom_apply _
    (isLeftBounded_or_exists_toConeHom_cone_act_eq_zero hM hM' hf hg hH) n
  obtain ⟨K₂, hK₂⟩ := P.exists_forall_ge_typeABoxMapOfHom_apply _
    (isLeftBounded_or_exists_cone_act_eq_zero hM hM (.inr exists_forall_ge_id_map_eq_zero)) n
  rw [hK₁ (max K₁ K₂) (le_max_left _ _), hK₂ (max K₁ K₂) (le_max_right _ _)]
  simp only [Prod.fst_sum, apply_ite Prod.fst, Prod.fst_zero, Homotopy.toConeHom_map_apply]

/-- **Homotopies induce homotopies.** Over a ring of characteristic two, let `H` be a homotopy
between morphisms `f` and `g` of `A∞` modules from `M` to `M'`, and suppose that `P` is left
bounded, or that the operations of `M` and `M'` and the components of `f`, `g` and `H` vanish from
some arity on. Then `H` induces a homotopy `H ⊠ P` between `f ⊠ P` and `g ⊠ P`. Its components are
the second components of the map induced by the morphism `(id, H)` from `M` into the mapping cone of
`f + g` (`TauCeti.TypeDAStructure.typeABoxHomotopy_map_apply`), and so the sums, over the cuts of
the inputs, of the components of `H` on the coefficient matrices of the blocks
(`TauCeti.TypeDAStructure.exists_forall_ge_typeABoxHomotopy_map_apply`). -/
noncomputable def typeABoxHomotopy (H : Homotopy f g)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    Homotopy (P.typeABoxHom f hM hM' hf) (P.typeABoxHom g hM hM' hg) :=
  have hfg := isLeftBounded_or_exists_add_map_eq_zero hf hg
  have hC := isLeftBounded_or_exists_cone_act_eq_zero hM hM' hfg
  have hΦ := hH.imp_right H.exists_forall_ge_toConeHom_map_eq_zero
  UngradedAInfinityRightModuleHom.Homotopy.ofConeHom (P.typeABoxModule (f + g).cone hC)
    (LinearEquiv.arrowProdEquivProdArrow R (fun _ : Y => M) (fun _ : Y => M')) (fun n a ψ => by
      simp only [typeABoxModule_act, typeABoxHom_map, LinearEquiv.arrowProdEquivProdArrow_apply,
        P.typeABoxAct_cone_apply (f + g) hM hM' hfg, P.typeABoxMapOfHom_add f g hM hM' hf hg n,
        _root_.add_apply]
      -- The two sides are the same pair of row vectors, up to eta.
      rfl)
    (P.typeABoxHom H.toConeHom hM hC hΦ) fun n a ψ => by
      rw [typeABoxHom_map, ← typeABoxMapOfHom_id P hM, LinearEquiv.arrowProdEquivProdArrow_apply]
      exact funext (P.fst_typeABoxMapOfHom_toConeHom H hM hM' hf hg hH n a ψ)

/-- The components of `H ⊠ P` are the second components of the map induced by the morphism
`(id, H)` into the mapping cone of `f + g`. -/
theorem typeABoxHomotopy_map_apply (H : Homotopy f g)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0)
    (n : ℕ) (a : Fin n → A) (ψ : Y → M) (y : Y) :
    (P.typeABoxHomotopy H hM hM' hf hg hH).map n a ψ y =
      (P.typeABoxMapOfHom H.toConeHom n a ψ y).2 := by
  rw [typeABoxHomotopy, UngradedAInfinityRightModuleHom.Homotopy.ofConeHom_map_apply,
    typeABoxHom_map, LinearEquiv.arrowProdEquivProdArrow_apply]

/-- **The components of `H ⊠ P` as finite sums over cuts and paths.** For each `n` there is a `K₀`
such that, for every `K ≥ K₀`, `(H ⊠ P)_{n+1}(ψ, a₁, …, aₙ)` has `y`-component the sum, over the
lengths `k < K`, the paths `0 = x₀ → ⋯ → x_k = n` cutting `a₁, …, aₙ` into blocks and the paths
`w₀ → ⋯ → w_k = y` of generators of `P`, of `H_{k+1}(ψ w₀, δ x₀ x₁ w₀ w₁, …)`. -/
theorem exists_forall_ge_typeABoxHomotopy_map_apply (H : Homotopy f g)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (a : Fin n → A) (ψ : Y → M) (y : Y),
      (P.typeABoxHomotopy H hM hM' hf hg hH).map n a ψ y =
        ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1),
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y,
            if w (Fin.last k) = y then
              H.map k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc)
                (w t.succ)) (ψ (w 0))
            else 0
          else 0 := by
  obtain ⟨K₀, hK₀⟩ := P.exists_forall_ge_typeABoxMapOfHom_apply _
    (isLeftBounded_or_exists_toConeHom_cone_act_eq_zero hM hM' hf hg hH) n
  refine ⟨K₀, fun K hK a ψ y => ?_⟩
  rw [typeABoxHomotopy_map_apply, hK₀ K hK]
  simp only [Prod.snd_sum, apply_ite Prod.snd, Prod.snd_zero, Homotopy.toConeHom_map_apply]

/-- **The components of `H ⊠ P` as sums over cuts and paths.** If the operations of `M` and `M'`
and the components of `f`, `g` and `H` vanish from arity `K` on, the formula of
`TauCeti.TypeDAStructure.exists_forall_ge_typeABoxHomotopy_map_apply` holds for every `n` with the
sum over the lengths `k ≤ K`. -/
theorem typeABoxHomotopy_map_apply_eq_sum (H : Homotopy f g) {K : ℕ}
    (hM : ∀ k, K ≤ k → Mm.act k = 0) (hM' : ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : ∀ k, K ≤ k → f.map k = 0) (hg : ∀ k, K ≤ k → g.map k = 0)
    (hH : ∀ k, K ≤ k → H.map k = 0) (n : ℕ) (a : Fin n → A) (ψ : Y → M) (y : Y) :
    (P.typeABoxHomotopy H (.inr ⟨K, hM⟩) (.inr ⟨K, hM'⟩) (.inr ⟨K, hf⟩) (.inr ⟨K, hg⟩)
        (.inr ⟨K, hH⟩)).map n a ψ y =
      ∑ k ∈ range (K + 1), ∑ x : Fin (k + 1) → Fin (n + 1),
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n then ∑ w : Fin (k + 1) → Y,
          if w (Fin.last k) = y then
            H.map k (fun t => P.blockMatrix a (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
              (ψ (w 0))
          else 0
        else 0 := by
  rw [typeABoxHomotopy_map_apply, P.typeABoxMapOfHom_apply_eq_sum _ (K := K + 1) fun k hk =>
    cone_act_eq_zero _ (hM k (by omega)) (cone_act_eq_zero _ (hM k (by omega)) (hM' k (by omega))
      (add_map_eq_zero (hf k (by omega)) (hg k (by omega))))
      (H.toConeHom_map_eq_zero (by omega) (hH k (by omega)))]
  simp only [Prod.snd_sum, apply_ite Prod.snd, Prod.snd_zero, Homotopy.toConeHom_map_apply]

end Homotopy

/-! ### Strict units -/

section StrictUnit

variable [CharP R 2] {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T}

variable {P} in
/-- The components of `f ⊠ P` vanish on the idempotents of `A` when `M`, `M'`, `f` and `P` are
strictly unital: for at least two inputs, because the operations of the box tensor product with the
mapping cone of `f` do, and for one input, because the idempotent acts there by keeping some of the
components of the row vector. -/
private theorem typeABoxMapOfHom_eq_zero_of_eq_idem (hMu : Mm.IsStrictlyUnital ιB)
    (hMu' : Mm'.IsStrictlyUnital ιB) {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB) (hPu : P.IsStrictlyUnital ιA idemA)
    (hC : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.act k = 0) {n : ℕ} {a : Fin n → A}
    {i : Fin n} {t : T} (hi : a i = ιA t) : P.typeABoxMapOfHom f n a = 0 := by
  have hCu := hfu.cone hMu hMu'
  refine LinearMap.ext fun ψ => funext fun y => ?_
  rw [typeABoxMapOfHom_apply, LinearMap.zero_apply, Pi.zero_apply]
  obtain hn | hn := Nat.lt_or_ge n 2
  · obtain rfl : n = 1 := by have := i.isLt; omega
    obtain rfl : a = fun _ => ιA t := funext fun l => by rw [Subsingleton.elim l i, hi]
    rw [P.typeABoxAct_one_idem_apply f.cone hCu hPu hC]
    split_ifs
    · rw [cone_act_apply, hfu.map_eq_zero (i := 0) rfl, LinearMap.zero_apply, add_zero, map_zero]
    · exact Prod.snd_zero
  · have h := (P.isStrictlyUnital_typeABoxModule f.cone hCu hPu hC).act_eq_zero hn hi
    rw [typeABoxModule_act] at h
    rw [h, LinearMap.zero_apply, Pi.zero_apply, Prod.snd_zero]

/-- **The morphism `f ⊠ P` is strictly unital** for the idempotents of `A` when `M`, `M'`, `f` and
`P` are strictly unital. -/
theorem isStrictlyUnital_typeABoxHom (hMu : Mm.IsStrictlyUnital ιB)
    (hMu' : Mm'.IsStrictlyUnital ιB) {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB) (hPu : P.IsStrictlyUnital ιA idemA)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    (P.typeABoxHom f hM hM' hf).IsStrictlyUnital ιA :=
  isStrictlyUnital_iff.mpr fun _ _ _ _ hi => by
    rw [typeABoxHom_map]
    exact typeABoxMapOfHom_eq_zero_of_eq_idem hMu hMu' hfu hPu
      (isLeftBounded_or_exists_cone_act_eq_zero hM hM' hf) hi

/-- **The homotopy `H ⊠ P` is strictly unital** for the idempotents of `A` when `M`, `M'`, `f`, `g`,
`H` and `P` are strictly unital. -/
theorem isStrictlyUnital_typeABoxHomotopy (hMu : Mm.IsStrictlyUnital ιB)
    (hMu' : Mm'.IsStrictlyUnital ιB) {f g : UngradedAInfinityRightModuleHom Mm Mm'}
    (hfu : f.IsStrictlyUnital ιB) (hgu : g.IsStrictlyUnital ιB) {H : Homotopy f g}
    (hHu : H.IsStrictlyUnital ιB) (hPu : P.IsStrictlyUnital ιA idemA)
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    (P.typeABoxHomotopy H hM hM' hf hg hH).IsStrictlyUnital ιA :=
  Homotopy.isStrictlyUnital_iff.mpr fun _ _ _ _ hi =>
    LinearMap.ext fun ψ => funext fun y => by
      rw [typeABoxHomotopy_map_apply, typeABoxMapOfHom_eq_zero_of_eq_idem hMu
        ((hfu.add hgu).cone hMu hMu') hHu.toConeHom hPu
        (isLeftBounded_or_exists_toConeHom_cone_act_eq_zero hM hM' hf hg hH) hi]
      simp only [LinearMap.zero_apply, Pi.zero_apply, Prod.snd_zero]

end StrictUnit

/-! ### Homotopy invariance -/

/-- **Homotopy invariance of `M ⊠ P` in the type `A` module.** Over a ring of characteristic two,
let `f` from `M` to `M'` and `g` from `M'` to `M` be morphisms of `A∞` modules and `H` a homotopy
between `g ∘ f` and the identity of `M`, and suppose that `P` is left bounded, or that the
operations of `M` and `M'` and the components of `f`, `g` and `H` vanish from some arity on. Then
`(g ⊠ P) ∘ (f ⊠ P)` is homotopic to the identity of `M ⊠ P`, through `H ⊠ P`. With the same
statement for `f ∘ g`, a homotopy equivalence of type `A` modules induces a homotopy equivalence
`M ⊠ P ≃ M' ⊠ P` of type `A` modules over `A`. -/
noncomputable def typeABoxHomotopyId [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (g : UngradedAInfinityRightModuleHom Mm' Mm)
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm))
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) :
    Homotopy ((P.typeABoxHom g hM' hM hg).comp (P.typeABoxHom f hM hM' hf))
      (UngradedAInfinityRightModuleHom.id (P.typeABoxModule Mm hM)) :=
  have hgf := isLeftBounded_or_exists_comp_map_eq_zero hf hg
  have hid := .inr (exists_forall_ge_id_map_eq_zero (Mm := Mm))
  (UngradedAInfinityRightModuleHom.Homotopy.ofEq
      (P.typeABoxHom_comp g f hM hM' hM hf hg hgf).symm).trans
    ((P.typeABoxHomotopy H hM hM hgf hid hH).trans
      (UngradedAInfinityRightModuleHom.Homotopy.ofEq (P.typeABoxHom_id hM hid)))

/-- The components of the homotopy between `(g ⊠ P) ∘ (f ⊠ P)` and the identity are those of
`H ⊠ P`. -/
@[simp]
theorem typeABoxHomotopyId_map [CharP R 2] (f : UngradedAInfinityRightModuleHom Mm Mm')
    (g : UngradedAInfinityRightModuleHom Mm' Mm)
    (H : Homotopy (g.comp f) (UngradedAInfinityRightModuleHom.id Mm))
    (hM : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm'.act k = 0)
    (hf : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.map k = 0)
    (hH : P.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.map k = 0) (n : ℕ) :
    (P.typeABoxHomotopyId f g H hM hM' hf hg hH).map n =
      (P.typeABoxHomotopy H hM hM (isLeftBounded_or_exists_comp_map_eq_zero hf hg)
        (.inr exists_forall_ge_id_map_eq_zero) hH).map n := by
  simp [typeABoxHomotopyId]

end TypeDAStructure

end TauCeti
