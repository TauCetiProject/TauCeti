/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.DisjointMerge
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Coarsen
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
(`TauCeti.AlgebraicGeometry.GlobalShtuka.repartition`). For instance, if `X` is separated over `k`,
two adjacent blocks of disjoint legs can be exchanged
(`TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionSwap`).

All statements concern the categories of shtukas over a fixed `S`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_coarsen`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsenEquivalence`: merging blocks is an equivalence
  under the condition `IsDisjointMerge`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.repartition`: the equivalence between the shtukas for two
  ordered partitions of the legs with a common coarsening;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionCompCoarsen`: it commutes with merging to the
  common coarsening;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionSwap`: exchanging two adjacent blocks of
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

noncomputable section

namespace GlobalShtuka

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type w} [Fintype I] {J : Type w'} [Fintype J] {m m' : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {d : J → Fin m'} {y : J → (S ⟶ Over.mk f)}

section FrobeniusIsoOfEq

variable {i₀ i₁ : Fin (m + 1)} (h₀ : i₀ = 0) (h₁ : i₁ = Fin.last m)

/-- A morphism of chains which commutes with the transported Frobenius isomorphisms is a morphism of
shtukas. -/
private theorem exists_hom_hom_hom_eq {E F : GlobalShtuka ha c n x} (φ : E.chain ⟶ F.chain)
    (h : (E.frobeniusIsoOfEq h₀ h₁).hom ≫ φ.app i₁ =
      (FiniteLocallyFreeSheaf.frobeniusTwist f S ha).map (φ.app i₀) ≫
        (F.frobeniusIsoOfEq h₀ h₁).hom) : ∃ ψ : E ⟶ F, ψ.hom.hom = φ := by
  subst h₀ h₁
  rw [frobeniusIsoOfEq_rfl, frobeniusIsoOfEq_rfl] at h
  exact ⟨homMk φ h, homMk_hom_hom φ h⟩

/-- Every isomorphism `(Frob_S × id_X)^* E_{i₀} ≅ E_{i₁}`, for `i₀ = 0` and `i₁ = m`, is the
transported Frobenius isomorphism of a shtuka. -/
private theorem exists_mk_frobeniusIsoOfEq_eq (C : ModificationChain n (legsCompl c x))
    (e : (FiniteLocallyFreeSheaf.frobeniusTwist f S ha).obj (C.bundle i₀).obj ≅
      (C.bundle i₁).obj) : ∃ e', (mk (ha := ha) C e').frobeniusIsoOfEq h₀ h₁ = e := by
  subst h₀ h₁
  exact ⟨e, by rw [frobeniusIsoOfEq_rfl, mk_frobeniusIso]⟩

end FrobeniusIsoOfEq

variable {s : Fin (m' + 1) →o Fin (m + 1)}

/-- **Merging blocks of disjoint legs is an equivalence.** A global shtuka can be recovered from the
shtuka obtained by merging consecutive blocks of its legs, provided that the modifications which are
composed take place along disjoint closed subsets. For separated `X` and legs with disjoint graphs,
this condition is `TauCeti.AlgebraicGeometry.isDisjointMerge_legsCompl`. -/
theorem isEquivalence_coarsen (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y)) :
    (coarsen (ha := ha) (n := n) s h.map_zero h.map_last h.le).IsEquivalence := by
  have := h.isEquivalence_coarsen (n := n)
  -- By `coarsen_obj_chain`, the chain of a merged shtuka is by definition the coarsened chain, and
  -- its bundles are those with indices `s j`. The morphisms below are typed at both forms.
  refine { faithful := ⟨fun {E F φ ψ} hφψ ↦ ?_⟩, full := ⟨fun {E F} θ ↦ ?_⟩,
           essSurj := ⟨fun F ↦ ?_⟩ }
  · exact (forget ha c n x).map_injective ((ModificationChain.coarsen s h.le).map_injective
      ((coarsen_map_hom_hom s h.map_zero h.map_last h.le φ).symm.trans
        ((congrArg (·.hom.hom) hφψ).trans
          (coarsen_map_hom_hom s h.map_zero h.map_last h.le ψ))))
  · obtain ⟨φ, hφ⟩ := (ModificationChain.coarsen s h.le).map_surjective θ.hom.hom
    have hθ := frobeniusIso_hom_app_last θ
    rw [coarsen_obj_frobeniusIso, coarsen_obj_frobeniusIso, ← hφ] at hθ
    obtain ⟨ψ, rfl⟩ := exists_hom_hom_hom_eq h.map_zero h.map_last φ hθ
    exact ⟨ψ, (forget ha d n y).map_injective
      ((coarsen_map_hom_hom s h.map_zero h.map_last h.le ψ).trans hφ)⟩
  · let C := (ModificationChain.coarsen s h.le).objPreimage F.chain
    let e : (ModificationChain.coarsen s h.le).obj C ≅ F.chain :=
      (ModificationChain.coarsen s h.le).objObjPreimageIso F.chain
    let e' (j : Fin (m' + 1)) : (C.bundle (s j)).obj ≅ (F.chain.bundle j).obj :=
      (ModificationChain.bundleFunctor n _ j ⋙ ObjectProperty.ι _).mapIso e
    obtain ⟨φ, hφ⟩ := exists_mk_frobeniusIsoOfEq_eq (ha := ha) h.map_zero h.map_last C
      (((FiniteLocallyFreeSheaf.frobeniusTwist f S ha).mapIso (e' 0) ≪≫ F.frobeniusIso) ≪≫
        (e' (Fin.last m')).symm)
    refine ⟨mk C φ, ⟨isoMk e ?_⟩⟩
    have h₁ : ((mk (ha := ha) C φ).frobeniusIsoOfEq h.map_zero h.map_last).hom ≫
        (e' (Fin.last m')).hom = (FiniteLocallyFreeSheaf.frobeniusTwist f S ha).map (e' 0).hom ≫
          F.frobeniusIso.hom :=
      (Iso.eq_comp_inv _).mp (congrArg Iso.hom hφ)
    rw [coarsen_obj_frobeniusIso]
    -- By definition, `e' j` is the `j`-th component of `e`.
    exact h₁

/-- The equivalence given by merging blocks under the condition `IsDisjointMerge`, see
`isEquivalence_coarsen`. -/
-- The body is exposed because the statements of `repartitionCompCoarsen_hom_app` and
-- `repartitionCompCoarsen_inv_app` typecheck only by unfolding it.
@[expose]
def coarsenEquivalence (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y)) :
    GlobalShtuka ha c n x ≌ GlobalShtuka ha d n y :=
  haveI := isEquivalence_coarsen (ha := ha) (n := n) h
  (coarsen s h.map_zero h.map_last h.le).asEquivalence

@[simp] theorem coarsenEquivalence_functor
    (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y)) :
    (coarsenEquivalence (ha := ha) (n := n) h).functor =
      coarsen s h.map_zero h.map_last h.le := (rfl)

section Repartition

variable {I' : Type*} [Fintype I'] {m₁ : ℕ} {c' : I' → Fin m₁} {x' : I' → (S ⟶ Over.mk f)}
  {s' : Fin (m' + 1) →o Fin (m₁ + 1)}
  (h : IsDisjointMerge s (legsCompl c x) (legsCompl d y))
  (h' : IsDisjointMerge s' (legsCompl c' x') (legsCompl d y))

/-- **Changing the ordered partition of the legs.** If two ordered partitions of legs have a common
coarsening, and both merges satisfy the condition `IsDisjointMerge`, then the shtukas for the two
partitions are equivalent. For separated `X`, the condition holds if the legs in distinct blocks
which are merged have disjoint graphs, see `TauCeti.AlgebraicGeometry.isDisjointMerge_legsCompl`.
The equivalence sends `E` to the shtuka for the second partition which has the same coarsening as
`E`, see `repartitionCompCoarsen`. -/
-- The body is exposed for the same reason as that of `coarsenEquivalence`.
@[expose]
def repartition : GlobalShtuka ha c n x ≌ GlobalShtuka ha c' n x' :=
  (coarsenEquivalence h).trans (coarsenEquivalence h').symm

theorem repartition_functor :
    (repartition (ha := ha) (n := n) h h').functor =
      coarsen s h.map_zero h.map_last h.le ⋙ (coarsenEquivalence h').inverse := (rfl)

@[simp] theorem repartition_inverse :
    (repartition (ha := ha) (n := n) h h').inverse = (repartition h' h).functor := (rfl)

/-- Changing the ordered partition of the legs does not change the shtuka for the common coarsening.
Since `coarsen` is fully faithful here, this determines `repartition` up to a unique compatible
isomorphism. -/
def repartitionCompCoarsen :
    (repartition (ha := ha) (n := n) h h').functor ⋙
        coarsen s' h'.map_zero h'.map_last h'.le ≅
      coarsen s h.map_zero h.map_last h.le :=
  -- By `repartition_functor` and `coarsenEquivalence_functor`, the functors of the statement are by
  -- definition the composites of the functors of the equivalences.
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coarsenEquivalence h).functor (coarsenEquivalence h').counitIso ≪≫
      Functor.rightUnitor _

@[simp] theorem repartitionCompCoarsen_hom_app (E : GlobalShtuka ha c n x) :
    (repartitionCompCoarsen h h').hom.app E = (coarsenEquivalence h').counitIso.hom.app
      ((coarsen s h.map_zero h.map_last h.le).obj E) :=
  -- By definition, the associator and the unitor have identity components.
  (Category.id_comp _).trans (Category.comp_id _)

@[simp] theorem repartitionCompCoarsen_inv_app (E : GlobalShtuka ha c n x) :
    (repartitionCompCoarsen h h').inv.app E = (coarsenEquivalence h').counitIso.inv.app
      ((coarsen s h.map_zero h.map_last h.le).obj E) :=
  -- By definition, the associator and the unitor have identity components.
  (Category.comp_id _).trans (Category.id_comp _)

end Repartition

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
block `i` are disjoint from those in the block `i + 1`, this is the equivalence `repartition` for
the partition in which the two blocks form one block. -/
-- The body is exposed because the statement of
-- `repartitionSwapCompIteratePartialFrobenius_eq` typechecks only by unfolding it.
@[expose]
def repartitionSwap :
    GlobalShtuka ha l.1 n l.2 ≌ GlobalShtuka ha (swapBlocks i l).1 n (swapBlocks i l).2 :=
  repartition (isDisjointMerge_legsCompl_succAbove i hl)
    (s' := (Fin.succAboveOrderEmb i.succ.castSucc).toOrderHom) (by
      simpa using
        isDisjointMerge_legsCompl_succAbove i (disjoint_range_graphSection_swapBlocks i hl))

/-- `repartitionSwap` is `repartition` for the partition in which the two blocks form one block, so
the results on `repartition` apply to it. -/
theorem repartitionSwap_eq
    (h : IsDisjointMerge (Fin.succAboveOrderEmb i.succ.castSucc).toOrderHom (legsCompl l.1 l.2)
      (legsCompl (fun j ↦ i.predAbove (l.1 j)) l.2))
    (h' : IsDisjointMerge (Fin.succAboveOrderEmb i.succ.castSucc).toOrderHom
      (legsCompl (swapBlocks i l).1 (swapBlocks i l).2)
      (legsCompl (fun j ↦ i.predAbove (l.1 j)) l.2)) :
    repartitionSwap (ha := ha) (n := n) i hl = repartition h h' := (rfl)

end Swap

end GlobalShtuka

end

end TauCeti.AlgebraicGeometry
