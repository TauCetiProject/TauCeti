/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.DisjointMerge
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Coarsen
import TauCeti.CategoryTheory.Inserter.Map
import TauCeti.Data.Fin.Swap

/-!
# Merging blocks of disjoint legs of a global shtuka

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m ≅ (Frob_S × id_X)^* E₀` be a global shtuka of rank `n` with legs
`x_i : S ⟶ X`, ordered in `m` blocks. The functor `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsen`
merges consecutive blocks and forgets the intermediate bundles. This file proves that, if the legs
are unchanged, it is an equivalence as soon as `X` is separated over `k` and the graphs of any two
legs which lie in the same merged block, but in distinct original blocks, are disjoint. More
generally this holds under the condition
`TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge` on the complements of the legs, under
which the chain of modifications can be recovered. The first statement follows, since the condition
holds in that case by `TauCeti.AlgebraicGeometry.isDisjointMerge_legsCompl`. Since `E₀` and `E_m`
are kept, so is the Frobenius isomorphism.

Consequently, the shtukas for two ordered partitions of the legs are equivalent whenever these have
a common coarsening for which both merges are disjoint
(`TauCeti.AlgebraicGeometry.GlobalShtuka.partitionEquivalence`). For instance, if `X` is separated
over `k`, two adjacent blocks of disjoint legs can be exchanged
(`TauCeti.AlgebraicGeometry.GlobalShtuka.swapBlocksEquivalence`).

All statements concern the categories of shtukas over a fixed `S`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_coarsen`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsenEquivalence`: merging blocks is an equivalence
  under the condition `IsDisjointMerge`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partitionEquivalence`: the equivalence between the shtukas
  for two ordered partitions of the legs with a common coarsening;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partitionEquivalenceCompCoarsen`: it commutes with merging
  to the common coarsening;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partitionEquivalenceComp`: changing the ordered partition
  twice is changing it once;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.swapBlocksEquivalence`: exchanging two adjacent blocks of
  disjoint legs, for separated `X`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1 and the paragraph after Definition 2.14.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open ModificationChain (IsDisjointMerge)
open FiniteLocallyFreeSheaf (FixedRank frobeniusTwist)

noncomputable section

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {J : Type w'} [Fintype J] {m m' : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {d : J → Fin m'} {y : J → (S ⟶ Over.mk f)}

variable {s : Fin (m' + 1) →o Fin (m + 1)}

/-- **Merging blocks of disjoint legs is an equivalence.** A global shtuka can be recovered from the
shtuka obtained by merging consecutive blocks of its legs, provided that the modifications which are
composed take place along disjoint closed subsets, and that the new legs do not enlarge the union of
these subsets. The precise condition is `ModificationChain.IsDisjointMerge`. For separated `X` and
unchanged legs, it holds if the legs in distinct blocks which are merged have disjoint graphs, see
`TauCeti.AlgebraicGeometry.isDisjointMerge_legsCompl`. -/
theorem isEquivalence_coarsen (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y)) :
    (coarsen (ha := ha) (n := n) s h.map_zero h.map_last h.le).IsEquivalence := by
  have := h.isEquivalence_coarsen (n := n)
  -- `b hij` identifies the functors taking a chain to its bundles with indices `i` and `j`. For
  -- `i₀ = 0` and `i₁ = m` it transports the structure morphism of a shtuka to `frobeniusIsoOfEq`.
  let b {i j : Fin (m + 1)} (hij : i = j) := eqToIso
    (congrArg (ModificationChain.bundleFunctor n (legsCompl c x)) hij)
  have hb {i₀ i₁ : Fin (m + 1)} (h₀ : i₀ = 0) (h₁ : i₁ = Fin.last m) (E : GlobalShtuka ha c n x) :
      (frobeniusTwist f S ha).map ((b h₀).hom.app E.chain).hom ≫
        E.obj.hom ≫ ((b h₁).inv.app E.chain).hom = (E.frobeniusIsoOfEq h₀ h₁).hom := by
    subst h₀ h₁
    simp [b, frobeniusIso_hom]
  -- A shtuka is an object of an iso-inserter, so the equivalence on chains lifts. The types below
  -- match since, by definition, the `j`-th bundle of a coarsened chain has index `s j`.
  let e := Inserter.IsoInserter.mapEquivalence
    (ModificationChain.coarsen s h.le).asEquivalence (𝟭 _)
    (L := ModificationChain.bundleFunctor n (legsCompl c x) 0 ⋙
      FixedRank.toFiniteLocallyFree _ n ⋙ frobeniusTwist f S ha)
    (R := ModificationChain.bundleFunctor n (legsCompl c x) (Fin.last m) ⋙
      FixedRank.toFiniteLocallyFree _ n)
    (L' := ModificationChain.bundleFunctor n (legsCompl d y) 0 ⋙
      FixedRank.toFiniteLocallyFree _ n ⋙ frobeniusTwist f S ha)
    (R' := ModificationChain.bundleFunctor n (legsCompl d y) (Fin.last m') ⋙
      FixedRank.toFiniteLocallyFree _ n)
    (Functor.isoWhiskerRight (b h.map_zero).symm
      (FixedRank.toFiniteLocallyFree _ n ⋙ frobeniusTwist f S ha))
    (Functor.isoWhiskerRight (b h.map_last).symm (FixedRank.toFiniteLocallyFree _ n))
  have := e.isEquivalence_functor
  -- By definition, `e.functor` and `coarsen` have the same underlying functor to chains, see
  -- `IsoInserter.map_comp_forget` and `lift_comp_forget`. So the components are identities.
  refine Functor.isEquivalence_of_iso (F := e.functor) (natIsoMk (Iso.refl (forget ha c n x ⋙
    ModificationChain.coarsen s h.le)) fun E ↦ (congrArg (· ≫ _) ?_).trans
      (Functor.comp_eq_map_comp_of_eq_id _ _ rfl rfl))
  rw [coarsen_obj_frobeniusIso, ← hb]
  -- The functor of `e` is `IsoInserter.map` by definition, and the components of the whiskered
  -- isomorphisms are those in `hb`.
  exact (frobeniusIso_hom _).trans (Inserter.IsoInserter.map_obj_obj_hom
    (ModificationChain.coarsen s h.le) (𝟭 _) _ _ E)

/-- The equivalence given by merging blocks under the condition `IsDisjointMerge`, see
`isEquivalence_coarsen`. -/
-- The body is exposed because the statements of `partitionEquivalenceCompCoarsen_hom_app` and
-- `partitionEquivalenceCompCoarsen_inv_app` typecheck only by unfolding it.
@[expose]
def coarsenEquivalence (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y)) :
    GlobalShtuka ha c n x ≌ GlobalShtuka ha d n y :=
  haveI := isEquivalence_coarsen (ha := ha) (n := n) h
  (coarsen s h.map_zero h.map_last h.le).asEquivalence

@[simp] theorem coarsenEquivalence_functor
    (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y)) :
    (coarsenEquivalence (ha := ha) (n := n) h).functor =
      coarsen s h.map_zero h.map_last h.le := (rfl)

section PartitionEquivalence

variable {I' : Type*} [Fintype I'] {m₁ : ℕ} {c' : I' → Fin m₁} {x' : I' → (S ⟶ Over.mk f)}
  {s' : Fin (m' + 1) →o Fin (m₁ + 1)}
  (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y))
  (h' : IsDisjointMerge s' (legsCompl c' x') (legsCompl d y))

/-- **Changing the ordered partition of the legs.** If two ordered partitions of legs have a common
coarsening, and both merges satisfy the condition `IsDisjointMerge`, then the shtukas for the two
partitions are equivalent. For separated `X`, the condition holds if the legs in distinct blocks
which are merged have disjoint graphs, see `TauCeti.AlgebraicGeometry.isDisjointMerge_legsCompl`.
The equivalence sends `E` to the shtuka for the second partition which has the same coarsening as
`E`, see `partitionEquivalenceCompCoarsen`. -/
-- The body is exposed for the same reason as that of `coarsenEquivalence`.
@[expose]
def partitionEquivalence : GlobalShtuka ha c n x ≌ GlobalShtuka ha c' n x' :=
  (coarsenEquivalence h).trans (coarsenEquivalence h').symm

theorem partitionEquivalence_functor :
    (partitionEquivalence (ha := ha) (n := n) h h').functor =
      coarsen s h.map_zero h.map_last h.le ⋙ (coarsenEquivalence h').inverse := (rfl)

@[simp] theorem partitionEquivalence_inverse :
    (partitionEquivalence (ha := ha) (n := n) h h').inverse =
      (partitionEquivalence h' h).functor := (rfl)

/-- Changing the ordered partition of the legs does not change the shtuka for the common coarsening.
Since `coarsen` is fully faithful here, this determines `partitionEquivalence` up to a unique
compatible isomorphism. -/
def partitionEquivalenceCompCoarsen :
    (partitionEquivalence (ha := ha) (n := n) h h').functor ⋙
        coarsen s' h'.map_zero h'.map_last h'.le ≅
      coarsen s h.map_zero h.map_last h.le :=
  -- By `partitionEquivalence_functor` and `coarsenEquivalence_functor`, the functors of the
  -- statement are by definition the composites of the functors of the equivalences.
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coarsenEquivalence h).functor (coarsenEquivalence h').counitIso ≪≫
      Functor.rightUnitor _

/-- The components of `partitionEquivalenceCompCoarsen` are those of the counit of
`coarsenEquivalence`. This is not a simp lemma, since the counit is given by a choice of preimages.
-/
theorem partitionEquivalenceCompCoarsen_hom_app (E : GlobalShtuka ha c n x) :
    (partitionEquivalenceCompCoarsen h h').hom.app E = (coarsenEquivalence h').counitIso.hom.app
      ((coarsen s h.map_zero h.map_last h.le).obj E) :=
  -- By definition, the associator and the unitor have identity components.
  (Category.id_comp _).trans (Category.comp_id _)

/-- The components of the inverse of `partitionEquivalenceCompCoarsen`, see
`partitionEquivalenceCompCoarsen_hom_app`. -/
theorem partitionEquivalenceCompCoarsen_inv_app (E : GlobalShtuka ha c n x) :
    (partitionEquivalenceCompCoarsen h h').inv.app E = (coarsenEquivalence h').counitIso.inv.app
      ((coarsen s h.map_zero h.map_last h.le).obj E) :=
  -- By definition, the associator and the unitor have identity components.
  (Category.comp_id _).trans (Category.id_comp _)

variable {I'' : Type*} [Fintype I''] {m₂ : ℕ} {c'' : I'' → Fin m₂} {x'' : I'' → (S ⟶ Over.mk f)}
  {s'' : Fin (m' + 1) →o Fin (m₂ + 1)}
  (h'' : IsDisjointMerge s'' (legsCompl c'' x'') (legsCompl d y))

/-- **Changing the ordered partition twice is changing it once**, for three ordered partitions of
legs with a common coarsening. -/
def partitionEquivalenceComp :
    (partitionEquivalence (ha := ha) (n := n) h h').functor ⋙
        (partitionEquivalence h' h'').functor ≅
      (partitionEquivalence h h'').functor :=
  -- By `partitionEquivalence_functor`, the last two functors are by definition the coarsenings for
  -- `h'` and `h` followed by the inverse of the coarsening for `h''`.
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (partitionEquivalenceCompCoarsen h h') (coarsenEquivalence h'').inverse

/-- The isomorphism `partitionEquivalenceComp` is characterized by its image under the merge to the
common coarsening, a fully faithful functor. There it is the composite of the isomorphisms
`partitionEquivalenceCompCoarsen` for the three changes of the partition. -/
theorem coarsen_map_partitionEquivalenceComp_hom_app (E : GlobalShtuka ha c n x) :
    (coarsen s'' h''.map_zero h''.map_last h''.le).map
        ((partitionEquivalenceComp h h' h'').hom.app E) =
      (partitionEquivalenceCompCoarsen h' h'').hom.app ((partitionEquivalence h h').functor.obj E) ≫
        (partitionEquivalenceCompCoarsen h h').hom.app E ≫
          (partitionEquivalenceCompCoarsen h h'').inv.app E := by
  have h₀ : (partitionEquivalenceComp h h' h'').hom.app E =
      (coarsenEquivalence h'').inverse.map ((partitionEquivalenceCompCoarsen h h').hom.app E) :=
    -- By definition, the associator has identity components.
    Category.id_comp _
  rw [h₀, partitionEquivalenceCompCoarsen_hom_app h' h'',
    partitionEquivalenceCompCoarsen_inv_app h h'']
  -- The functor of `coarsenEquivalence h''` is `coarsen` by `coarsenEquivalence_functor`.
  exact (coarsenEquivalence h'').fun_inv_map _ _ _

/-- The image of the inverse of `partitionEquivalenceComp` under the merge to the common coarsening.
-/
theorem coarsen_map_partitionEquivalenceComp_inv_app (E : GlobalShtuka ha c n x) :
    (coarsen s'' h''.map_zero h''.map_last h''.le).map
        ((partitionEquivalenceComp h h' h'').inv.app E) =
      (partitionEquivalenceCompCoarsen h h'').hom.app E ≫
        (partitionEquivalenceCompCoarsen h h').inv.app E ≫
          (partitionEquivalenceCompCoarsen h' h'').inv.app
            ((partitionEquivalence h h').functor.obj E) := by
  have h₀ : (partitionEquivalenceComp h h' h'').inv.app E =
      (coarsenEquivalence h'').inverse.map ((partitionEquivalenceCompCoarsen h h').inv.app E) :=
    -- By definition, the associator has identity components.
    Category.comp_id _
  rw [h₀, partitionEquivalenceCompCoarsen_hom_app h h'',
    partitionEquivalenceCompCoarsen_inv_app h' h'']
  -- The functor of `coarsenEquivalence h''` is `coarsen` by `coarsenEquivalence_functor`.
  exact (coarsenEquivalence h'').fun_inv_map _ _ _

end PartitionEquivalence

/-! ### Exchanging two adjacent blocks of disjoint legs -/

section Swap

variable {I : Type*} (i : Fin (m + 1))

/-- Exchanging the adjacent blocks `i` and `i + 1` of legs. The input is a pair of an ordered
partition of the legs into `m + 2` blocks and the legs. -/
@[expose, simps fst]
def swapBlocks (l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))) :
    (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f)) :=
  (fun j ↦ Equiv.swap i.castSucc i.succ (l.1 j), l.2)

@[simp]
theorem swapBlocks_snd (l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))) :
    (swapBlocks i l).2 = l.2 := (rfl)

/-- Exchanging the two blocks twice gives back the original legs. -/
@[simp]
theorem swapBlocks_swapBlocks (l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))) :
    swapBlocks i (swapBlocks i l) = l :=
  Prod.ext (funext fun j ↦ by simp) (by simp)

variable {l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))}
  (hl : ∀ j j', l.1 j = i.castSucc → l.1 j' = i.succ →
    Disjoint (Set.range (graphSection (l.2 j))) (Set.range (graphSection (l.2 j'))))

include hl

/-- If the legs in the block `i` are disjoint from those in the block `i + 1`, then this also holds
after exchanging the two blocks. -/
theorem disjoint_range_graphSection_swapBlocks (j j' : I) (hj : (swapBlocks i l).1 j = i.castSucc)
    (hj' : (swapBlocks i l).1 j' = i.succ) :
    Disjoint (Set.range (graphSection ((swapBlocks i l).2 j)))
      (Set.range (graphSection ((swapBlocks i l).2 j'))) := by
  rw [swapBlocks_fst, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hj
  rw [swapBlocks_fst, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hj'
  exact (hl j' j hj' hj).symm

variable [IsSeparated f] [Fintype I]

/-- **Exchanging two adjacent blocks of legs.** If `X` is separated over `k` and the legs in the
block `i` are disjoint from those in the block `i + 1`, this is the equivalence
`partitionEquivalence` for the partition in which the two blocks form one block. -/
-- The body is exposed because the statement of
-- `swapBlocksEquivalenceCompIteratePartialFrobenius_eq` typechecks only by unfolding it.
@[expose]
def swapBlocksEquivalence :
    GlobalShtuka ha l.1 n l.2 ≌ GlobalShtuka ha (swapBlocks i l).1 n (swapBlocks i l).2 :=
  partitionEquivalence (isDisjointMerge_legsCompl_succAbove i hl)
    (s' := (Fin.succAboveOrderEmb i.succ.castSucc).toOrderHom) (by
      simpa using
        isDisjointMerge_legsCompl_succAbove i (disjoint_range_graphSection_swapBlocks i hl))

/-- `swapBlocksEquivalence` is `partitionEquivalence` for the partition in which the two blocks form
one block, so the results on `partitionEquivalence` apply to it. -/
theorem swapBlocksEquivalence_eq
    (h : IsDisjointMerge (Fin.succAboveOrderEmb i.succ.castSucc).toOrderHom (legsCompl l.1 l.2)
      (legsCompl (fun j ↦ i.predAbove (l.1 j)) l.2))
    (h' : IsDisjointMerge (Fin.succAboveOrderEmb i.succ.castSucc).toOrderHom
      (legsCompl (swapBlocks i l).1 (swapBlocks i l).2)
      (legsCompl (fun j ↦ i.predAbove (l.1 j)) l.2)) :
    swapBlocksEquivalence (ha := ha) (n := n) i hl = partitionEquivalence h h' := (rfl)

end Swap

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
