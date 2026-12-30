/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Iterate
public import TauCeti.AlgebraicGeometry.Shtuka.Global.DisjointMerge
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Swap

/-!
# Partial Frobenius functors and merging blocks of legs

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ` be a global shtuka over `S` with legs in `m + 1` ordered
blocks, where `E^τ = (Frob_S × id_X)^* E`. The `r`-fold partial Frobenius
`TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobenius` sends it to the shtuka

`E_r ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ ⤳ E₁^τ ⤳ ⋯ ⤳ E_r^τ`.

If the first `r` blocks are merged into one block, the partial Frobenius of the merged shtuka also
starts with `E_r` and ends with `E_r^τ`. This file proves that the two constructions agree: the
`r`-fold partial Frobenius followed by merging is isomorphic to merging followed by one partial
Frobenius (`TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobeniusCompCoarsen`).

Now take two ordered partitions of the legs with a common coarsening, such that both merges satisfy
the condition `TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge`. If `X` is separated
over `k`, this holds when the legs in distinct blocks which are merged are disjoint. Then the
shtukas for the two partitions are equivalent by
`TauCeti.AlgebraicGeometry.GlobalShtuka.partitionEquivalence`. It follows that this equivalence
intertwines the composites of the partial Frobenius functors for the two partitions
(`TauCeti.AlgebraicGeometry.GlobalShtuka.partitionEquivalenceCompIteratePartialFrobenius`). In
particular, if `X` is separated over `k`, the partial Frobenius functors of two blocks of disjoint
legs can be applied in either order
(`TauCeti.AlgebraicGeometry.GlobalShtuka.swapBlocksEquivalenceCompIteratePartialFrobenius`).

All statements concern the categories of shtukas over a fixed `S`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.composite_hom_comp_map_iterateBundleIso_hom`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.composite_hom_comp_map_iterateBundleTwistIso_hom`: the
  composites of the modifications of the `r`-fold partial Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobeniusCompCoarsen`: merging the first `r`
  blocks turns the `r`-fold partial Frobenius into one partial Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partitionEquivalenceCompIteratePartialFrobenius`:
  composites of partial Frobenius functors are compatible with a change of the ordered partition;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.swapBlocksEquivalenceCompIteratePartialFrobenius`: for
  separated `X`, the partial Frobenius functors of two blocks of disjoint legs commute.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Hom (pullbackOpenHom)
open FiniteLocallyFreeSheaf (FixedRank frobeniusTwist restrictOpenHom)
open ModificationChain (IsDisjointMerge)
open Scheme.Opens (ι)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {m m' n : ℕ} {ha : Nat.card k = p ^ a}

section Iterate

variable {I : ℕ → Type*} [∀ i, Fintype (I i)] {c : ∀ i, I i → Fin (m + 1)}
  {x : ∀ i, I i → (S ⟶ Over.mk f)}

/-! ### Composites of modifications of the iterated partial Frobenius -/

section Composite

variable {r : ℕ} (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
  (E : GlobalShtuka ha (c 0) n (x 0)) {W : (pullback S.hom f).Opens}

/-! In the two proofs below, `iterateBundleIso` and `iterateBundleTwistIso` are typed at the index
`⟨(j : ℕ), _⟩`, which agrees with `j` only by eta for `Fin`. The families of morphisms and the
squares are therefore unified with the forms at `j` which `ModificationChain.composite` uses,
instead of being rewritten. -/

/-- Composites of the first modifications of the `r`-fold partial Frobenius of a shtuka are the
composites of the modifications of the shtuka, with the indices shifted by `r`. -/
theorem composite_hom_comp_map_iterateBundleIso_hom {j₀ j₁ i₀ i₁ : Fin (m + 2)} (hj : j₀ ≤ j₁)
    (h₀ : (j₀ : ℕ) + r = i₀) (h₁ : (j₁ : ℕ) + r = i₁)
    (hW : ∀ l : Fin (m + 1), j₀ ≤ l.castSucc → l.castSucc < j₁ → W ≤ legsCompl (c r) (x r) l)
    (hW' : ∀ l : Fin (m + 1), i₀ ≤ l.castSucc → l.castSucc < i₁ → W ≤ legsCompl (c 0) (x 0) l) :
    (((iteratePartialFrobenius h).obj E).chain.composite W hj hW).hom ≫
        (FiniteLocallyFreeSheaf.pullback (ι W)).map (iterateBundleIso h E j₁ i₁ h₁ i₁.isLt).hom =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (iterateBundleIso h E j₀ i₀ h₀ i₀.isLt).hom ≫
        (E.chain.composite W (Fin.le_def.mpr (by have := Fin.le_def.mp hj; omega)) hW').hom :=
  ModificationChain.composite_hom_comp_of_shift _ W E.chain (t := 0)
    (fun j i hi ↦ (FiniteLocallyFreeSheaf.pullback (ι W)).map
      (iterateBundleIso h E j i hi i.isLt).hom)
    (fun j i hi _ hj _ ↦ by
      have hsq := CommSq.restrictOpenHom hj (commSq_iterateBundleIso_modification h E hi i.isLt)
      rwa [FiniteLocallyFreeSheaf.restrictOpenHom_trans] at hsq)
    hj _ h₀ h₁ hW hW'

/-- Composites of the last modifications of the `r`-fold partial Frobenius of a shtuka are the
Frobenius twists of the composites of the first modifications of the shtuka. -/
theorem composite_hom_comp_map_iterateBundleTwistIso_hom {j₀ j₁ i₀ i₁ : Fin (m + 2)}
    (hj : j₀ ≤ j₁) (h₀ : (j₀ : ℕ) + r = i₀ + (m + 1)) (h₁ : (j₁ : ℕ) + r = i₁ + (m + 1))
    (hW : ∀ l : Fin (m + 1), j₀ ≤ l.castSucc → l.castSucc < j₁ → W ≤ legsCompl (c r) (x r) l)
    {W' : (pullback S.hom f).Opens}
    (hW' : ∀ l : Fin (m + 1), i₀ ≤ l.castSucc → l.castSucc < i₁ → W' ≤ legsCompl (c 0) (x 0) l)
    (hle : W ≤ Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ W') :
    (((iteratePartialFrobenius h).obj E).chain.composite W hj hW).hom ≫
        (FiniteLocallyFreeSheaf.pullback (ι W)).map
          (iterateBundleTwistIso h E j₁ i₁ h₁ j₁.isLt i₁.isLt).hom =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map
          (iterateBundleTwistIso h E j₀ i₀ h₀ j₀.isLt i₀.isLt).hom ≫
        pullbackOpenHom _ hle
          (E.chain.composite W' (Fin.le_def.mpr (by have := Fin.le_def.mp hj; omega)) hW').hom := by
  -- The target is the pullback of the chain of `E` along `Frob_S × id_X`. By
  -- `ModificationChain.pullback_obj_bundle`, its bundles are by definition the Frobenius twists,
  -- so the isomorphisms `φ` and the square `hsq` are typed at both forms.
  let D := (ModificationChain.pullback (Scheme.partialFrobenius
    (IsPullback.of_hasPullback S.hom f).flip ha) fun _ ↦ le_rfl).obj E.chain
  let φ (j i : Fin (m + 2)) (hi : (j : ℕ) + r = i + (m + 1)) :
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj
          (((iteratePartialFrobenius h).obj E).chain.bundle j).obj ⟶
        (FiniteLocallyFreeSheaf.pullback (ι W)).obj (D.bundle i).obj :=
    (FiniteLocallyFreeSheaf.pullback (ι W)).map
      (iterateBundleTwistIso h E j i hi j.isLt i.isLt).hom
  have key (j i : Fin (m + 1)) (hi : (j.castSucc : ℕ) + r = i.castSucc + (m + 1))
      (hi₁ : (j.succ : ℕ) + r = i.succ + (m + 1)) (hj : W ≤ legsCompl (c r) (x r) j)
      (hi' : W ≤ Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
        legsCompl (c 0) (x 0) i) :
      CommSq (restrictOpenHom hj
          (((iteratePartialFrobenius h).obj E).chain.modification j).hom)
        (φ j.castSucc i.castSucc hi) (φ j.succ i.succ hi₁)
        (restrictOpenHom hi' (D.modification i).hom) := by
    have hsq := CommSq.restrictOpenHom hj
      (commSq_iterateBundleTwistIso_modification h E hi j.isLt i.isLt)
    rw [Scheme.Hom.restrictOpenHom_pullbackOpenHom] at hsq
    have hD : restrictOpenHom hi' (D.modification i).hom =
        pullbackOpenHom _ hi' (E.chain.modification i).hom :=
      -- The modifications of `D` are by definition the pullbacks of those of `E`, as stated by
      -- `ModificationChain.pullback_obj_modification_hom`.
      Scheme.Hom.restrictOpenHom_pullbackOpenHom _ hi' le_rfl _
    rw [hD]
    exact hsq
  exact (ModificationChain.composite_hom_comp_of_shift _ W D φ key hj
    (Fin.le_def.mpr (by have := Fin.le_def.mp hj; omega)) h₀ h₁ hW
    fun l h₁ h₂ ↦ hle.trans (Scheme.Hom.preimage_mono _ (hW' l h₁ h₂))).trans
      (congrArg (φ j₀ i₀ h₀ ≫ ·) (ModificationChain.pullbackOpenHom_composite_hom _ _ _
        (fun _ ↦ le_rfl) hle _ hW' _).symm)

end Composite

/-! ### Merging the first `r` blocks -/

section Merge

variable {r : ℕ} (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
  {J J' : Type*} [Fintype J] [Fintype J'] {d : J → Fin (m' + 1)} {y : J → (S ⟶ Over.mk f)}
  {d' : J' → Fin (m' + 1)} {y' : J' → (S ⟶ Over.mk f)}
  (h' : IsPartialFrobeniusAdmissible ha d y d' y')
  {s s' : Fin (m' + 2) →o Fin (m + 2)}
  (hs₀ : s 0 = 0) (hsₗ : s (Fin.last (m' + 1)) = Fin.last (m + 1))
  (hc : ∀ (j : Fin (m' + 1)) (l : Fin (m + 1)), s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ →
    legsCompl d y j ≤ legsCompl (c 0) (x 0) l)
  (hs₀' : s' 0 = 0) (hsₗ' : s' (Fin.last (m' + 1)) = Fin.last (m + 1))
  (hc' : ∀ (j : Fin (m' + 1)) (l : Fin (m + 1)), s' j.castSucc ≤ l.castSucc →
    l.castSucc < s' j.succ → legsCompl d' y' j ≤ legsCompl (c r) (x r) l)
  (hs : ∀ j : Fin (m' + 1), (s' j.castSucc : ℕ) + r = s j.succ)

/-- The components of `iteratePartialFrobeniusCompCoarsen`. -/
private def iteratePartialFrobeniusCompCoarsenObjIso (E : GlobalShtuka ha (c 0) n (x 0)) :
    (coarsen s' hs₀' hsₗ' hc').obj ((iteratePartialFrobenius h).obj E) ≅
      (partialFrobenius h').obj ((coarsen s hs₀ hsₗ hc).obj E) :=
  isoPartialFrobeniusObjMk (h := h')
    (fun j ↦ iterateBundleIso h E (s' j.castSucc) (s j.succ) (hs j) (s j.succ).isLt)
    (iterateBundleTwistIso h E (s' (Fin.last (m' + 1))) (s 1)
      (by simpa [hs₀', hsₗ', add_comm (m + 1)] using hs 0)
      (s' _).isLt (s 1).isLt)
    (fun j ↦ by
      have key := composite_hom_comp_map_iterateBundleIso_hom h E
        (s'.monotone j.castSucc.castSucc_le_succ) (hs j.castSucc) (hs j.succ)
        (W := legsCompl d' y' j.castSucc) (hc' j.castSucc)
        fun l h₁ h₂ ↦ (h'.castSucc_le j).trans (hc j.succ l h₁ h₂)
      -- By `coarsen_obj_chain`, the bundles of the merged shtukas are by definition those with
      -- indices `s' j` and `s j`, and the modifications are the composites in `key`.
      exact key.trans (congrArg (_ ≫ ·)
        (ModificationChain.restrictOpenHom_composite_hom _ _ _ _ _).symm))
    (by
      have key := composite_hom_comp_map_iterateBundleTwistIso_hom h E
        (i₀ := s 0) (i₁ := s 1) (s'.monotone (Fin.last m').castSucc_le_succ)
        ((hs _).trans (by simp [hs₀, hsₗ]))
        (by simpa [hs₀', hsₗ', add_comm (m + 1)] using hs 0)
        (W := legsCompl d' y' (Fin.last m')) (hc' _) (hc 0) h'.last_le
      rw [closingIso_hom, coarsen_obj_frobeniusIso]
      rw [iterateBundleTwistIso_hom_eq_comp_frobeniusIsoOfEq_inv h E hs₀ hsₗ
        ((hs _).trans (by simp [hsₗ])), Functor.map_comp, Category.assoc] at key
      -- As before, the bundles and modifications of the merged shtukas are those in `key` by
      -- `coarsen_obj_chain`. Moreover `Fin.castSucc 0`, `Fin.succ 0` and `(Fin.last m').succ`
      -- occur where the other side has `0`, `1` and `Fin.last (m' + 1)`. These indices agree by
      -- unfolding.
      exact key)
    (by
      rw [coarsen_obj_frobeniusIso]
      -- By `coarsen_obj_chain`, the bundles of the merged shtukas are by definition those with
      -- indices `s' j` and `s j`. Moreover `Fin.castSucc 0` and `Fin.succ 0` occur where the other
      -- side has `0` and `1`. These indices agree by unfolding.
      exact frobeniusIsoOfEq_hom_comp_iterateBundleTwistIso_hom h E hs₀' hsₗ'
        ((hs 0).symm.trans (by simp [hs₀'])) (s 1).isLt)

/-- **Merging blocks turns an iterated partial Frobenius into one partial Frobenius.** Let the merge
along `s` turn the first `r` blocks into the block `0`, so that `s 1 = r`, and let the merge along
`s'` be the same up to the rotation by `r` blocks, so that `s' j + r = s (j + 1)`. Then the `r`-fold
partial Frobenius followed by the merge along `s'` is the merge along `s` followed by the partial
Frobenius. The legs need not be disjoint. -/
def iteratePartialFrobeniusCompCoarsen :
    iteratePartialFrobenius (n := n) h ⋙ coarsen s' hs₀' hsₗ' hc' ≅
      coarsen s hs₀ hsₗ hc ⋙ partialFrobenius h' :=
  NatIso.ofComponents
    (iteratePartialFrobeniusCompCoarsenObjIso h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs)
    -- `iterateBundleIso_naturality` is stated at the index `⟨(s' j.castSucc : ℕ), _⟩`, which is
    -- `s' j.castSucc` by eta. There the map of the merged shtukas has its component by definition,
    -- see `coarsen_map_hom_hom` and `ModificationChain.coarsen_map_app`.
    fun φ ↦ comp_isoPartialFrobeniusObjMk_hom _ _ _ _ _ _ _ _ _ _
      fun j ↦ iterateBundleIso_naturality h φ (hs j) (s j.succ).isLt

/-! By definition, the components of `iteratePartialFrobeniusCompCoarsen` are isomorphisms
`isoPartialFrobeniusObjMk`, so the four lemmas below are the ones for `isoPartialFrobeniusObjMk`. -/

/-- On the `j`-th bundle with `j ≤ m'`, the isomorphism `iteratePartialFrobeniusCompCoarsen` is the
identification of both bundles with `E_{s (j + 1)}`. -/
@[simp]
theorem iteratePartialFrobeniusCompCoarsen_hom_app_hom_hom_app_castSucc
    (E : GlobalShtuka ha (c 0) n (x 0)) (j : Fin (m' + 1)) :
    ((iteratePartialFrobeniusCompCoarsen h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs).hom.app E).hom.hom.app
        j.castSucc =
      (iterateBundleIso h E (s' j.castSucc) (s j.succ) (hs j) (s j.succ).isLt).hom ≫
        (partialFrobeniusCastSuccIso h' ((coarsen s hs₀ hsₗ hc).obj E) j).inv :=
  isoPartialFrobeniusObjMk_hom_app_castSucc ..

/-- On the last bundle, the isomorphism `iteratePartialFrobeniusCompCoarsen` is the identification
of both bundles with `E_{s 1}^τ`. -/
@[simp]
theorem iteratePartialFrobeniusCompCoarsen_hom_app_hom_hom_app_last
    (E : GlobalShtuka ha (c 0) n (x 0)) :
    ((iteratePartialFrobeniusCompCoarsen h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs).hom.app E).hom.hom.app
        (Fin.last (m' + 1)) =
      (iterateBundleTwistIso h E (s' (Fin.last (m' + 1))) (s 1)
          (by simpa [hs₀', hsₗ', add_comm (m + 1)] using hs 0) (s' _).isLt (s 1).isLt).hom ≫
        (partialFrobeniusLastIso h' ((coarsen s hs₀ hsₗ hc).obj E)).inv :=
  isoPartialFrobeniusObjMk_hom_app_last ..

/-- The inverse of `iteratePartialFrobeniusCompCoarsen` on the `j`-th bundle with `j ≤ m'`. -/
@[simp]
theorem iteratePartialFrobeniusCompCoarsen_inv_app_hom_hom_app_castSucc
    (E : GlobalShtuka ha (c 0) n (x 0)) (j : Fin (m' + 1)) :
    ((iteratePartialFrobeniusCompCoarsen h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs).inv.app E).hom.hom.app
        j.castSucc =
      (partialFrobeniusCastSuccIso h' ((coarsen s hs₀ hsₗ hc).obj E) j).hom ≫
        (iterateBundleIso h E (s' j.castSucc) (s j.succ) (hs j) (s j.succ).isLt).inv :=
  isoPartialFrobeniusObjMk_inv_app_castSucc ..

/-- The inverse of `iteratePartialFrobeniusCompCoarsen` on the last bundle. -/
@[simp]
theorem iteratePartialFrobeniusCompCoarsen_inv_app_hom_hom_app_last
    (E : GlobalShtuka ha (c 0) n (x 0)) :
    ((iteratePartialFrobeniusCompCoarsen h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs).inv.app E).hom.hom.app
        (Fin.last (m' + 1)) =
      (partialFrobeniusLastIso h' ((coarsen s hs₀ hsₗ hc).obj E)).hom ≫
        (iterateBundleTwistIso h E (s' (Fin.last (m' + 1))) (s 1)
          (by simpa [hs₀', hsₗ', add_comm (m + 1)] using hs 0) (s' _).isLt (s 1).isLt).inv :=
  isoPartialFrobeniusObjMk_inv_app_last ..

end Merge

/-! ### Changing the ordered partition -/

section PartitionEquivalence

variable {m₁ r r₁ : ℕ}
  (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
  {I₁ : ℕ → Type*} [∀ i, Fintype (I₁ i)] {c₁ : ∀ i, I₁ i → Fin (m₁ + 1)}
  {x₁ : ∀ i, I₁ i → (S ⟶ Over.mk f)}
  (h₁ : ∀ i < r₁, IsPartialFrobeniusAdmissible ha (c₁ i) (x₁ i) (c₁ (i + 1)) (x₁ (i + 1)))
  {J J' : Type*} [Fintype J] [Fintype J'] {d : J → Fin (m' + 1)} {y : J → (S ⟶ Over.mk f)}
  {d' : J' → Fin (m' + 1)} {y' : J' → (S ⟶ Over.mk f)}
  (h' : IsPartialFrobeniusAdmissible ha d y d' y')
  {s s' : Fin (m' + 2) →o Fin (m + 2)} {t t' : Fin (m' + 2) →o Fin (m₁ + 2)}
  (hs : IsDisjointMerge s (legsCompl (c 0) (x 0)) (legsCompl d y))
  (hs' : IsDisjointMerge s' (legsCompl (c r) (x r)) (legsCompl d' y'))
  (ht : IsDisjointMerge t (legsCompl (c₁ 0) (x₁ 0)) (legsCompl d y))
  (ht' : IsDisjointMerge t' (legsCompl (c₁ r₁) (x₁ r₁)) (legsCompl d' y'))
  (hss' : ∀ j : Fin (m' + 1), (s' j.castSucc : ℕ) + r = s j.succ)
  (htt' : ∀ j : Fin (m' + 1), (t' j.castSucc : ℕ) + r₁ = t j.succ)

/-- The isomorphism `partitionEquivalenceCompIteratePartialFrobenius` after merging to the common
coarsening: both sides are the coarsening followed by the partial Frobenius for `h'`. -/
private def partitionEquivalenceCompIteratePartialFrobeniusCompCoarsen :
    ((partitionEquivalence hs ht).functor ⋙ iteratePartialFrobenius (n := n) h₁) ⋙
        coarsen t' ht'.map_zero ht'.map_last ht'.le ≅
      (iteratePartialFrobenius h ⋙ (partitionEquivalence hs' ht').functor) ⋙
        coarsen t' ht'.map_zero ht'.map_last ht'.le :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (iteratePartialFrobeniusCompCoarsen h₁ h' ht.map_zero ht.map_last ht.le
      ht'.map_zero ht'.map_last ht'.le htt') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (partitionEquivalenceCompCoarsen hs ht) _ ≪≫
    (iteratePartialFrobeniusCompCoarsen h h' hs.map_zero hs.map_last hs.le
      hs'.map_zero hs'.map_last hs'.le hss').symm ≪≫
    Functor.isoWhiskerLeft _ (partitionEquivalenceCompCoarsen hs' ht').symm ≪≫
    (Functor.associator _ _ _).symm

/-- **Composites of partial Frobenius functors are compatible with a change of the ordered
partition.** Consider two ordered partitions of legs, with common coarsening `d`, for which the
first block of `d` is the union of the first `r` blocks and of the first `r₁` blocks, respectively.
Assume that both merges satisfy the condition `IsDisjointMerge`, before and after the partial
Frobenius functors; for separated `X` this holds if the legs in distinct blocks which are merged are
disjoint. Then `partitionEquivalence` intertwines the `r₁`-fold partial Frobenius for one partition
and the `r`-fold partial Frobenius for the other. -/
def partitionEquivalenceCompIteratePartialFrobenius :
    (partitionEquivalence hs ht).functor ⋙ iteratePartialFrobenius (n := n) h₁ ≅
      iteratePartialFrobenius h ⋙ (partitionEquivalence hs' ht').functor :=
  haveI := isEquivalence_coarsen (ha := ha) (n := n) ht'
  Functor.fullyFaithfulCancelRight (coarsen t' ht'.map_zero ht'.map_last ht'.le)
    (partitionEquivalenceCompIteratePartialFrobeniusCompCoarsen h h₁ h' hs hs' ht ht' hss' htt')

/-- The isomorphism `partitionEquivalenceCompIteratePartialFrobenius` is characterized by its image
under the merge to the common coarsening, a fully faithful functor. There it is the composite of
`iteratePartialFrobeniusCompCoarsen` for the second partition, the partial Frobenius of
`partitionEquivalenceCompCoarsen` for the given legs, the inverse of
`iteratePartialFrobeniusCompCoarsen` for the first partition, and the inverse of
`partitionEquivalenceCompCoarsen` for the legs moved by the partial Frobenius functors. -/
theorem coarsen_map_partitionEquivalenceCompIteratePartialFrobenius_hom_app
    (E : GlobalShtuka ha (c 0) n (x 0)) :
    (coarsen t' ht'.map_zero ht'.map_last ht'.le).map
        ((partitionEquivalenceCompIteratePartialFrobenius h h₁ h' hs hs' ht ht' hss'
          htt').hom.app E) =
      (iteratePartialFrobeniusCompCoarsen h₁ h' ht.map_zero ht.map_last ht.le
          ht'.map_zero ht'.map_last ht'.le htt').hom.app
            ((partitionEquivalence hs ht).functor.obj E) ≫
        (partialFrobenius h').map ((partitionEquivalenceCompCoarsen hs ht).hom.app E) ≫
          (iteratePartialFrobeniusCompCoarsen h h' hs.map_zero hs.map_last hs.le
              hs'.map_zero hs'.map_last hs'.le hss').inv.app E ≫
            (partitionEquivalenceCompCoarsen hs' ht').inv.app
              ((iteratePartialFrobenius h).obj E) := by
  have := isEquivalence_coarsen (ha := ha) (n := n) ht'
  simp [partitionEquivalenceCompIteratePartialFrobenius,
    partitionEquivalenceCompIteratePartialFrobeniusCompCoarsen]

/-- The image of the inverse of `partitionEquivalenceCompIteratePartialFrobenius` under the merge to
the common coarsening. It is the composite of the inverses of the isomorphisms in
`coarsen_map_partitionEquivalenceCompIteratePartialFrobenius_hom_app`, in the opposite order. -/
theorem coarsen_map_partitionEquivalenceCompIteratePartialFrobenius_inv_app
    (E : GlobalShtuka ha (c 0) n (x 0)) :
    (coarsen t' ht'.map_zero ht'.map_last ht'.le).map
        ((partitionEquivalenceCompIteratePartialFrobenius h h₁ h' hs hs' ht ht' hss'
          htt').inv.app E) =
      (partitionEquivalenceCompCoarsen hs' ht').hom.app ((iteratePartialFrobenius h).obj E) ≫
        (iteratePartialFrobeniusCompCoarsen h h' hs.map_zero hs.map_last hs.le
            hs'.map_zero hs'.map_last hs'.le hss').hom.app E ≫
          (partialFrobenius h').map ((partitionEquivalenceCompCoarsen hs ht).inv.app E) ≫
            (iteratePartialFrobeniusCompCoarsen h₁ h' ht.map_zero ht.map_last ht.le ht'.map_zero
              ht'.map_last ht'.le htt').inv.app ((partitionEquivalence hs ht).functor.obj E) := by
  have := isEquivalence_coarsen (ha := ha) (n := n) ht'
  simp [partitionEquivalenceCompIteratePartialFrobenius,
    partitionEquivalenceCompIteratePartialFrobeniusCompCoarsen]

end PartitionEquivalence

end Iterate

/-! ### Exchanging two blocks of disjoint legs -/

section TwoBlocks

variable {I : Type*} [Fintype I] [IsSeparated f] {l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))}
  (hl : ∀ j j', l.1 j = (0 : Fin (m + 1)).castSucc → l.1 j' = (0 : Fin (m + 1)).succ →
    Disjoint (Set.range (graphSection (l.2 j))) (Set.range (graphSection (l.2 j'))))

include hl

/-- The first two blocks become the last two blocks after two rotations. If `X` is separated over
`k` and the legs in the first block are disjoint from those in the second, then the legs after two
rotations satisfy the condition for merging the last two blocks. The merged legs are the rotation of
the legs in which the first two blocks are merged. -/
theorem isDisjointMerge_legsCompl_iterate_rotateLegs_two :
    IsDisjointMerge (Fin.succAboveOrderEmb (Fin.last m).succ.castSucc).toOrderHom
      (legsCompl ((rotateLegs ha)^[2] l).1 ((rotateLegs ha)^[2] l).2)
      (legsCompl (rotateLegs ha (fun j ↦ Fin.predAbove 0 (l.1 j), l.2)).1
        (rotateLegs ha (fun j ↦ Fin.predAbove 0 (l.1 j), l.2)).2) := by
  have h₁ (b : Fin (m + 2)) :
      Fin.predAbove 0 b - 1 = (Fin.last m).predAbove (b - 1 - 1) := by
    cases b using Fin.cases with
    | zero =>
      rw [Fin.predAbove_right_zero, Fin.zero_sub_one_eq_last, Fin.zero_sub_one_eq_last,
        ← Fin.succ_last, Fin.succ_sub_one_eq_castSucc, Fin.predAbove_castSucc_self]
    | succ b =>
      cases b using Fin.cases with
      | zero => simp [Fin.neg_one_eq_last]
      | succ b => simp
  have h₂ : (rotateLegs ha)^[2] l =
      (fun j ↦ l.1 j - 1 - 1, (rotateLegs ha (fun j ↦ Fin.predAbove 0 (l.1 j), l.2)).2) := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rotateLegs_fst]
    · have h₀ : (l.1 j : ℕ) < 2 ↔ Fin.predAbove 0 (l.1 j) = 0 := by
        simp only [Fin.ext_iff, Fin.val_predAbove, Fin.val_zero]
        grind
      simp only [iterate_rotateLegs l (show 2 ≤ m + 1 + 1 by omega), rotateLegs_snd, h₀]
  have h₃ : (rotateLegs ha (fun j ↦ Fin.predAbove 0 (l.1 j), l.2)).1 =
      fun j ↦ (Fin.last m).predAbove (l.1 j - 1 - 1) :=
    funext fun j ↦ (rotateLegs_fst ..).trans (h₁ _)
  rw [h₂, h₃]
  refine isDisjointMerge_legsCompl_succAbove (Fin.last m) fun j j' hj hj' ↦ ?_
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hj hj'
  have hj₀ : l.1 j = 0 := by rw [hj, Fin.castSucc_last_add_one, Fin.last_add_one]
  have hj₁ : l.1 j' = 1 := by rw [hj', Fin.succ_last, Fin.last_add_one, zero_add]
  simp only [rotateLegs_snd]
  exact disjoint_range_graphSection_of_comp_eq (qPowerFrobeniusOver k a ha S)
    (by simp [hj₀]) (by simp [hj₁]) (hl j j' (by simp [hj₀]) (by simp [hj₁]))

/-- The statement of `isDisjointMerge_legsCompl_iterate_rotateLegs_two` for the legs with the first
two blocks exchanged. The merged legs are the same as before the exchange. -/
theorem isDisjointMerge_legsCompl_iterate_rotateLegs_two_swapBlocks :
    IsDisjointMerge (Fin.succAboveOrderEmb (Fin.last m).succ.castSucc).toOrderHom
      (legsCompl ((rotateLegs ha)^[2] (swapBlocks 0 l)).1 ((rotateLegs ha)^[2] (swapBlocks 0 l)).2)
      (legsCompl (rotateLegs ha (fun j ↦ Fin.predAbove 0 (l.1 j), l.2)).1
        (rotateLegs ha (fun j ↦ Fin.predAbove 0 (l.1 j), l.2)).2) := by
  simpa only [swapBlocks_fst, swapBlocks_snd, Fin.predAbove_swap_castSucc_succ] using
    isDisjointMerge_legsCompl_iterate_rotateLegs_two (ha := ha)
      (disjoint_range_graphSection_swapBlocks 0 hl)

/-- Exchanging the last two blocks of the legs after two rotations, which are the first two blocks
of the given legs, moved by the partial Frobenius. If `X` is separated over `k` and the legs in the
first block are disjoint from those in the second, this is the equivalence `partitionEquivalence`
for the partition in which the two blocks form one block. It is an abbreviation, so the results on
`partitionEquivalence` apply to it. -/
abbrev iterateRotateLegsSwapBlocksEquivalence :
    GlobalShtuka ha ((rotateLegs ha)^[2] l).1 n ((rotateLegs ha)^[2] l).2 ≌
      GlobalShtuka ha ((rotateLegs ha)^[2] (swapBlocks 0 l)).1 n
        ((rotateLegs ha)^[2] (swapBlocks 0 l)).2 :=
  partitionEquivalence (isDisjointMerge_legsCompl_iterate_rotateLegs_two hl)
    (isDisjointMerge_legsCompl_iterate_rotateLegs_two_swapBlocks hl)

/-- **The partial Frobenius functors of two blocks of disjoint legs commute.** Applying the partial
Frobenius twice moves the legs in the first block and then those in the second block. If `X` is
separated over `k` and the legs in the first block are disjoint from those in the second, this
agrees with moving them in the other order, after exchanging the two blocks before and afterwards.

This is `partitionEquivalenceCompIteratePartialFrobenius` for the partition in which the first two
blocks form one block. -/
def swapBlocksEquivalenceCompIteratePartialFrobenius :
    (swapBlocksEquivalence 0 hl).functor ⋙ iteratePartialFrobenius (n := n) (r := 2)
        (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs (ha := ha)
          (swapBlocks 0 l) i) ≅
      iteratePartialFrobenius (r := 2)
          (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs l i) ⋙
        (iterateRotateLegsSwapBlocksEquivalence hl).functor :=
  -- The type of this term agrees with the stated one since `(rotateLegs ha)^[0] l` is `l` by
  -- definition, and likewise for `swapBlocks 0 l`.
  partitionEquivalenceCompIteratePartialFrobenius
    (c := fun i ↦ ((rotateLegs ha)^[i] l).1) (x := fun i ↦ ((rotateLegs ha)^[i] l).2)
    (c₁ := fun i ↦ ((rotateLegs ha)^[i] (swapBlocks 0 l)).1)
    (x₁ := fun i ↦ ((rotateLegs ha)^[i] (swapBlocks 0 l)).2) _ _
    (isPartialFrobeniusAdmissible_rotateLegs (fun j ↦ Fin.predAbove 0 (l.1 j), l.2))
    (isDisjointMerge_legsCompl_succAbove 0 hl) (isDisjointMerge_legsCompl_iterate_rotateLegs_two hl)
    (isDisjointMerge_legsCompl_swapBlocks 0 hl)
    (isDisjointMerge_legsCompl_iterate_rotateLegs_two_swapBlocks hl) (by simp) (by simp)

/-- The isomorphism `swapBlocksEquivalenceCompIteratePartialFrobenius` is characterized by its image
under the merge of the last two blocks, a fully faithful functor. There it is the composite of
`iteratePartialFrobeniusCompCoarsen` for the legs with the blocks exchanged, the partial Frobenius
of `partitionEquivalenceCompCoarsen` for the given legs, the inverse of
`iteratePartialFrobeniusCompCoarsen` for the given legs, and the inverse of
`partitionEquivalenceCompCoarsen` for the legs moved by the partial Frobenius functors. -/
theorem coarsen_map_swapBlocksEquivalenceCompIteratePartialFrobenius_hom_app
    (E : GlobalShtuka ha l.1 n l.2) :
    haveI h := isDisjointMerge_legsCompl_iterate_rotateLegs_two_swapBlocks (ha := ha) hl
    (coarsen _ h.map_zero h.map_last h.le).map
        ((swapBlocksEquivalenceCompIteratePartialFrobenius hl).hom.app E) =
      (iteratePartialFrobeniusCompCoarsen
            (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs (swapBlocks 0 l) i)
            (isPartialFrobeniusAdmissible_rotateLegs (fun j ↦ Fin.predAbove 0 (l.1 j), l.2))
            _ _ _ _ _ _ (by simp)).hom.app ((swapBlocksEquivalence 0 hl).functor.obj E) ≫
        (partialFrobenius _).map ((partitionEquivalenceCompCoarsen
            (isDisjointMerge_legsCompl_succAbove 0 hl)
            (isDisjointMerge_legsCompl_swapBlocks 0 hl)).hom.app E) ≫
        (iteratePartialFrobeniusCompCoarsen
            (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs l i)
            (isPartialFrobeniusAdmissible_rotateLegs (fun j ↦ Fin.predAbove 0 (l.1 j), l.2))
            _ _ _ _ _ _ (by simp)).inv.app E ≫
        (partitionEquivalenceCompCoarsen
            (isDisjointMerge_legsCompl_iterate_rotateLegs_two hl)
            (isDisjointMerge_legsCompl_iterate_rotateLegs_two_swapBlocks hl)).inv.app
              ((iteratePartialFrobenius fun i _ ↦
                isPartialFrobeniusAdmissible_iterate_rotateLegs l i).obj E) :=
  -- By definition, this is the case of two blocks of the formula for `partitionEquivalence`.
  coarsen_map_partitionEquivalenceCompIteratePartialFrobenius_hom_app ..

/-- The image of the inverse of `swapBlocksEquivalenceCompIteratePartialFrobenius` under the merge
of the last two blocks. It is the composite of the inverses of the isomorphisms in
`coarsen_map_swapBlocksEquivalenceCompIteratePartialFrobenius_hom_app`, in the opposite order. -/
theorem coarsen_map_swapBlocksEquivalenceCompIteratePartialFrobenius_inv_app
    (E : GlobalShtuka ha l.1 n l.2) :
    haveI h := isDisjointMerge_legsCompl_iterate_rotateLegs_two_swapBlocks (ha := ha) hl
    (coarsen _ h.map_zero h.map_last h.le).map
        ((swapBlocksEquivalenceCompIteratePartialFrobenius hl).inv.app E) =
      (partitionEquivalenceCompCoarsen
            (isDisjointMerge_legsCompl_iterate_rotateLegs_two hl)
            (isDisjointMerge_legsCompl_iterate_rotateLegs_two_swapBlocks hl)).hom.app
              ((iteratePartialFrobenius fun i _ ↦
                isPartialFrobeniusAdmissible_iterate_rotateLegs l i).obj E) ≫
        (iteratePartialFrobeniusCompCoarsen
            (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs l i)
            (isPartialFrobeniusAdmissible_rotateLegs (fun j ↦ Fin.predAbove 0 (l.1 j), l.2))
            _ _ _ _ _ _ (by simp)).hom.app E ≫
        (partialFrobenius _).map ((partitionEquivalenceCompCoarsen
            (isDisjointMerge_legsCompl_succAbove 0 hl)
            (isDisjointMerge_legsCompl_swapBlocks 0 hl)).inv.app E) ≫
        (iteratePartialFrobeniusCompCoarsen
            (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs (swapBlocks 0 l) i)
            (isPartialFrobeniusAdmissible_rotateLegs (fun j ↦ Fin.predAbove 0 (l.1 j), l.2))
            _ _ _ _ _ _ (by simp)).inv.app ((swapBlocksEquivalence 0 hl).functor.obj E) :=
  -- By definition, this is the case of two blocks of the formula for `partitionEquivalence`.
  coarsen_map_partitionEquivalenceCompIteratePartialFrobenius_inv_app ..

end TwoBlocks

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
