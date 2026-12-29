/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Iterate
public import TauCeti.AlgebraicGeometry.Shtuka.Global.DisjointMerge
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Order.Fin.Induction

/-!
# Partial Frobenius functors and merging blocks of legs

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ` be a global shtuka over `S` with legs in `m + 1` ordered
blocks, where `E^τ = (Frob_S × id_X)^* E`. The `r`-fold partial Frobenius
`TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobenius` sends it to the shtuka

`E_r ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ ⤳ E₁^τ ⤳ ⋯ ⤳ E_r^τ`.

If the first `r` blocks are merged into one block, the partial Frobenius of the merged shtuka also
starts with `E_r` and ends with `E_r^τ`. This file proves that the two constructions agree: the
`r`-fold partial Frobenius followed by merging is isomorphic to merging followed by one partial
Frobenius (`TauCeti.AlgebraicGeometry.GlobalShtuka.coarsenIteratePartialFrobenius`).

Now take two ordered partitions of the legs with a common coarsening, such that the legs in distinct
blocks which are merged are disjoint. Then the shtukas for the two partitions are equivalent by
`TauCeti.AlgebraicGeometry.GlobalShtuka.repartition`. It follows that this equivalence intertwines
the composites of the partial Frobenius functors for the two partitions
(`TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionCompIteratePartialFrobenius`). In particular,
for two blocks of disjoint legs, the partial Frobenius functors of the two blocks can be applied in
either order (`TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionSwapCompIteratePartialFrobenius`).

All statements concern the categories of shtukas over a fixed `S`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.composite_hom_comp_map_iterateBundleIso_hom`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.composite_hom_comp_map_iterateBundleTwistIso_hom`: the
  composites of the modifications of the `r`-fold partial Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.coarsenIteratePartialFrobenius`: merging the first `r`
  blocks turns the `r`-fold partial Frobenius into one partial Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionCompIteratePartialFrobenius`: composites of
  partial Frobenius functors are compatible with a change of the ordered partition;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionSwap`: exchanging the first two blocks, if
  their legs are disjoint;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.repartitionSwapCompIteratePartialFrobenius`: the partial
  Frobenius functors of two blocks of disjoint legs commute.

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

/-- Composites of the first modifications of the `r`-fold partial Frobenius of a shtuka are the
composites of the modifications of the shtuka, with the indices shifted by `r`. -/
theorem composite_hom_comp_map_iterateBundleIso_hom {j₀ j₁ i₀ i₁ : Fin (m + 2)} (hj : j₀ ≤ j₁)
    (h₀ : (j₀ : ℕ) + r = i₀) (h₁ : (j₁ : ℕ) + r = i₁)
    (hW : ∀ l : Fin (m + 1), j₀ ≤ l.castSucc → l.castSucc < j₁ → W ≤ legsCompl (c r) (x r) l)
    (hW' : ∀ l : Fin (m + 1), i₀ ≤ l.castSucc → l.castSucc < i₁ → W ≤ legsCompl (c 0) (x 0) l) :
    (((iteratePartialFrobenius h).obj E).chain.composite W hj hW).hom ≫
        (FiniteLocallyFreeSheaf.pullback (ι W)).map (iterateBundleIso h E j₁ i₁ h₁ i₁.isLt).hom =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (iterateBundleIso h E j₀ i₀ h₀ i₀.isLt).hom ≫
        (E.chain.composite W (Fin.le_def.mpr (by have := Fin.le_def.mp hj; omega)) hW').hom := by
  induction j₀, j₁, hj using Fin.le_induction_castSucc generalizing i₁ with
  | refl j =>
    obtain rfl : i₀ = i₁ := Fin.ext (h₀.symm.trans h₁)
    simp only [ModificationChain.composite_self, Iso.refl_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ j₀ j hj ih =>
    have hj₀ := Fin.le_def.mp hj
    simp only [Fin.val_castSucc] at hj₀
    obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 1), i₁ = i.succ :=
      ⟨⟨j + r, by have := i₁.isLt; simp only [Fin.val_succ] at h₁; omega⟩,
        Fin.ext (by simp only [Fin.val_succ] at h₁ ⊢; omega)⟩
    simp only [Fin.val_succ] at h₁
    have hi : (j : ℕ) + r = i := by omega
    have hi₀ : i₀ ≤ i.castSucc := Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have hsq := CommSq.restrictOpenHom (hW j hj j.castSucc_lt_succ)
      (commSq_iterateBundleIso_modification h E hi i.isLt)
    rw [FiniteLocallyFreeSheaf.restrictOpenHom_trans] at hsq
    rw [ModificationChain.composite_succ _ W j hj, ModificationChain.composite_succ _ W i hi₀]
    exact ((CommSq.mk (ih (i₁ := i.castSucc) h₀ hi
      (fun l h₁ h₂ ↦ hW l h₁ (h₂.trans j.castSucc_lt_succ))
      fun l h₁ h₂ ↦ hW' l h₁ (h₂.trans i.castSucc_lt_succ))).horiz_comp hsq).w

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
  induction j₀, j₁, hj using Fin.le_induction_castSucc generalizing i₁ with
  | refl j =>
    obtain rfl : i₀ = i₁ := Fin.ext (by omega)
    simp only [ModificationChain.composite_self, Iso.refl_hom,
      Scheme.Hom.pullbackOpenHom_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ j₀ j hj ih =>
    have hj₀ := Fin.le_def.mp hj
    simp only [Fin.val_castSucc] at hj₀
    obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 1), i₁ = i.succ :=
      ⟨⟨i₁ - 1, by have := i₁.isLt; omega⟩,
        Fin.ext (by simp only [Fin.val_succ] at h₁ ⊢; omega)⟩
    simp only [Fin.val_succ] at h₁
    have hi : (j : ℕ) + r = i + (m + 1) := by omega
    have hi₀ : i₀ ≤ i.castSucc := Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have hsq := CommSq.restrictOpenHom (hW j hj j.castSucc_lt_succ)
      (commSq_iterateBundleTwistIso_modification h E hi j.isLt i.isLt)
    rw [Scheme.Hom.restrictOpenHom_pullbackOpenHom] at hsq
    rw [ModificationChain.composite_succ _ W j hj, ModificationChain.composite_succ _ W' i hi₀,
      Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, Scheme.Hom.pullbackOpenHom_comp,
      Scheme.Hom.pullbackOpenHom_restrictOpenHom]
    exact ((CommSq.mk (ih (i₁ := i.castSucc) h₀ hi
      (fun l h₁ h₂ ↦ hW l h₁ (h₂.trans j.castSucc_lt_succ))
      fun l h₁ h₂ ↦ hW' l h₁ (h₂.trans i.castSucc_lt_succ))).horiz_comp hsq).w

end Composite

/-! ### Merging the first `r` blocks -/

section Endpoints

variable {r : ℕ} (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
  (E : GlobalShtuka ha (c 0) n (x 0)) {j₀ j₁ : Fin (m + 2)}

/-- `iterateBundleTwistIso_zero_hom` for indices which are only provably equal to `0` and
`m + 1`. -/
private theorem iterateBundleTwistIso_hom_eq_comp_frobeniusIsoOfEq_inv (h₀ : j₀ = 0)
    (h₁ : j₁ = Fin.last (m + 1)) {j : ℕ} (hj : j + r = m + 1) :
    (iterateBundleTwistIso h E j j₀ (by simp [h₀, hj]) (by omega) j₀.isLt).hom =
      (iterateBundleIso h E j j₁ (by simp [h₁, hj]) j₁.isLt).hom ≫
        (E.frobeniusIsoOfEq h₀ h₁).inv := by
  subst h₀ h₁
  rw [frobeniusIsoOfEq_rfl]
  exact iterateBundleTwistIso_zero_hom h E hj

/-- `iteratePartialFrobenius_obj_frobeniusIso_hom` for indices which are only provably equal to `0`
and `m + 1`. -/
private theorem frobeniusIsoOfEq_hom_comp_iterateBundleTwistIso_hom (h₀ : j₀ = 0)
    (h₁ : j₁ = Fin.last (m + 1)) {i : ℕ} (hi : i = r) (hr : i < m + 2) :
    (((iteratePartialFrobenius h).obj E).frobeniusIsoOfEq h₀ h₁).hom ≫
        (iterateBundleTwistIso h E j₁ i (by simp [h₁, hi, add_comm]) j₁.isLt hr).hom =
      (frobeniusTwist f S ha).map (iterateBundleIso h E j₀ i (by simp [h₀, hi]) hr).hom := by
  subst h₀ h₁ hi
  rw [frobeniusIsoOfEq_rfl]
  exact iteratePartialFrobenius_obj_frobeniusIso_hom h E hr

end Endpoints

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

omit [∀ i, Fintype (I i)] [Fintype J] [Fintype J'] in
include hs₀' hsₗ' hs in
private theorem val_last_add : (s' (Fin.last (m' + 1)) : ℕ) + r = s 1 + (m + 1) := by
  have h₀ := hs 0
  rw [Fin.castSucc_zero, hs₀', Fin.succ_zero_eq_one, Fin.val_zero] at h₀
  rw [hsₗ', Fin.val_last]
  omega

/-- The components of `coarsenIteratePartialFrobenius`. -/
private def coarsenIteratePartialFrobeniusObjIso (E : GlobalShtuka ha (c 0) n (x 0)) :
    (coarsen s' hs₀' hsₗ' hc').obj ((iteratePartialFrobenius h).obj E) ≅
      (partialFrobenius h').obj ((coarsen s hs₀ hsₗ hc).obj E) :=
  isoPartialFrobeniusObjMk (h := h')
    (fun j ↦ iterateBundleIso h E (s' j.castSucc) (s j.succ) (hs j) (s j.succ).isLt)
    (iterateBundleTwistIso h E (s' (Fin.last (m' + 1))) (s 1)
      (val_last_add hs₀' hsₗ' hs)
      (s' _).isLt (s 1).isLt)
    (fun j ↦ by
      have key := composite_hom_comp_map_iterateBundleIso_hom h E
        (s'.monotone j.castSucc.castSucc_le_succ) (hs j.castSucc) (hs j.succ)
        (W := legsCompl d' y' j.castSucc) (hc' j.castSucc)
        fun l h₁ h₂ ↦ (h'.castSucc_le j).trans (hc j.succ l h₁ h₂)
      -- By `coarsen_obj_chain`, the modifications of the merged shtukas are the composites in
      -- `key`.
      exact key.trans (congrArg (_ ≫ ·)
        (ModificationChain.restrictOpenHom_composite_hom _ _ _ _ _).symm))
    (by
      have key := composite_hom_comp_map_iterateBundleTwistIso_hom h E
        (i₀ := s 0) (i₁ := s 1) (s'.monotone (Fin.last m').castSucc_le_succ)
        ((hs _).trans (by simp [hs₀, hsₗ]))
        (val_last_add hs₀' hsₗ' hs)
        (W := legsCompl d' y' (Fin.last m')) (hc' _) (hc 0) h'.last_le
      rw [closingIso_hom, coarsen_obj_frobeniusIso]
      rw [iterateBundleTwistIso_hom_eq_comp_frobeniusIsoOfEq_inv h E hs₀ hsₗ
        ((hs _).trans (by simp [hsₗ])), Functor.map_comp, Category.assoc] at key
      -- By `coarsen_obj_chain`, the modifications of the merged shtukas are the composites in
      -- `key`.
      exact key)
    (by
      rw [coarsen_obj_frobeniusIso]
      exact frobeniusIsoOfEq_hom_comp_iterateBundleTwistIso_hom h E hs₀' hsₗ'
        ((hs 0).symm.trans (by simp [hs₀'])) (s 1).isLt)

/-- **Merging blocks turns an iterated partial Frobenius into one partial Frobenius.** Let the merge
along `s` turn the first `r` blocks into the block `0`, so that `s 1 = r`, and let the merge along
`s'` be the same up to the rotation by `r` blocks, so that `s' j + r = s (j + 1)`. Then the `r`-fold
partial Frobenius followed by the merge along `s'` is the merge along `s` followed by the partial
Frobenius. The legs need not be disjoint. -/
def coarsenIteratePartialFrobenius :
    iteratePartialFrobenius (n := n) h ⋙ coarsen s' hs₀' hsₗ' hc' ≅
      coarsen s hs₀ hsₗ hc ⋙ partialFrobenius h' :=
  NatIso.ofComponents
    (coarsenIteratePartialFrobeniusObjIso h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs)
    fun φ ↦ comp_isoPartialFrobeniusObjMk_hom _ _ _ _ _ _ _ _ _ _
      fun j ↦ iterateBundleIso_naturality h φ (hs j) (s j.succ).isLt

/-- On the `j`-th bundle with `j ≤ m'`, the isomorphism `coarsenIteratePartialFrobenius` is the
identification of both bundles with `E_{s (j + 1)}`. -/
theorem coarsenIteratePartialFrobenius_hom_app_hom_hom_app_castSucc
    (E : GlobalShtuka ha (c 0) n (x 0)) (j : Fin (m' + 1)) :
    ((coarsenIteratePartialFrobenius h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs).hom.app E).hom.hom.app
        j.castSucc =
      (iterateBundleIso h E (s' j.castSucc) (s j.succ) (hs j) (s j.succ).isLt).hom ≫
        (partialFrobeniusCastSuccIso h' ((coarsen s hs₀ hsₗ hc).obj E) j).inv :=
  isoPartialFrobeniusObjMk_hom_app_castSucc ..

/-- On the last bundle, the isomorphism `coarsenIteratePartialFrobenius` is the identification of
both bundles with `E_{s 1}^τ`. -/
theorem coarsenIteratePartialFrobenius_hom_app_hom_hom_app_last
    (E : GlobalShtuka ha (c 0) n (x 0))
    (hr : (s' (Fin.last (m' + 1)) : ℕ) + r = s 1 + (m + 1)) :
    ((coarsenIteratePartialFrobenius h h' hs₀ hsₗ hc hs₀' hsₗ' hc' hs).hom.app E).hom.hom.app
        (Fin.last (m' + 1)) =
      (iterateBundleTwistIso h E (s' (Fin.last (m' + 1))) (s 1) hr (s' _).isLt (s 1).isLt).hom ≫
        (partialFrobeniusLastIso h' ((coarsen s hs₀ hsₗ hc).obj E)).inv :=
  isoPartialFrobeniusObjMk_hom_app_last ..

end Merge

/-! ### Changing the ordered partition -/

section Repartition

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

/-- The isomorphism `repartitionCompIteratePartialFrobenius` after merging to the common coarsening:
both sides are the coarsening followed by the partial Frobenius for `h'`. -/
private def repartitionCompIteratePartialFrobeniusCompCoarsen :
    ((repartition hs ht).functor ⋙ iteratePartialFrobenius (n := n) h₁) ⋙
        coarsen t' ht'.map_zero ht'.map_last ht'.le ≅
      (iteratePartialFrobenius h ⋙ (repartition hs' ht').functor) ⋙
        coarsen t' ht'.map_zero ht'.map_last ht'.le :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (coarsenIteratePartialFrobenius h₁ h' ht.map_zero ht.map_last ht.le
      ht'.map_zero ht'.map_last ht'.le htt') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (repartitionCompCoarsen hs ht) _ ≪≫
    (coarsenIteratePartialFrobenius h h' hs.map_zero hs.map_last hs.le
      hs'.map_zero hs'.map_last hs'.le hss').symm ≪≫
    Functor.isoWhiskerLeft _ (repartitionCompCoarsen hs' ht').symm ≪≫
    (Functor.associator _ _ _).symm

/-- **Composites of partial Frobenius functors are compatible with a change of the ordered
partition.** Consider two ordered partitions of legs, with common coarsening `d`, for which the
first block of `d` is the union of the first `r` blocks and of the first `r₁` blocks, respectively.
Assume that the legs in distinct blocks which are merged are disjoint, before and after the partial
Frobenius functors. Then `repartition` intertwines the `r₁`-fold partial Frobenius for one partition
and the `r`-fold partial Frobenius for the other. -/
def repartitionCompIteratePartialFrobenius :
    (repartition hs ht).functor ⋙ iteratePartialFrobenius (n := n) h₁ ≅
      iteratePartialFrobenius h ⋙ (repartition hs' ht').functor :=
  haveI := isEquivalence_coarsen (ha := ha) (n := n) ht'
  Functor.fullyFaithfulCancelRight (coarsen t' ht'.map_zero ht'.map_last ht'.le)
    (repartitionCompIteratePartialFrobeniusCompCoarsen h h₁ h' hs hs' ht ht' hss' htt')

/-- The isomorphism `repartitionCompIteratePartialFrobenius` is characterized by its image under the
merge to the common coarsening, a fully faithful functor. There it is the composite of the
isomorphisms `coarsenIteratePartialFrobenius` for the two partitions. -/
theorem coarsen_map_repartitionCompIteratePartialFrobenius_hom_app
    (E : GlobalShtuka ha (c 0) n (x 0)) :
    (coarsen t' ht'.map_zero ht'.map_last ht'.le).map
        ((repartitionCompIteratePartialFrobenius h h₁ h' hs hs' ht ht' hss' htt').hom.app E) =
      (coarsenIteratePartialFrobenius h₁ h' ht.map_zero ht.map_last ht.le
          ht'.map_zero ht'.map_last ht'.le htt').hom.app ((repartition hs ht).functor.obj E) ≫
        (partialFrobenius h').map ((repartitionCompCoarsen hs ht).hom.app E) ≫
          (coarsenIteratePartialFrobenius h h' hs.map_zero hs.map_last hs.le
              hs'.map_zero hs'.map_last hs'.le hss').inv.app E ≫
            (repartitionCompCoarsen hs' ht').inv.app ((iteratePartialFrobenius h).obj E) := by
  have := isEquivalence_coarsen (ha := ha) (n := n) ht'
  simp [repartitionCompIteratePartialFrobenius, repartitionCompIteratePartialFrobeniusCompCoarsen,
    -repartitionCompCoarsen_hom_app, -repartitionCompCoarsen_inv_app]

end Repartition

end Iterate

/-! ### Exchanging two blocks of disjoint legs -/

section TwoBlocks

/-- The index of the block containing `b` after two rotations of `m + 2` blocks. -/
private theorem val_sub_ofNat_two (b : Fin (m + 2)) :
    ((b - Fin.ofNat (m + 2) 2 : Fin (m + 2)) : ℕ) = if (b : ℕ) < 2 then b + m else b - 2 := by
  have := b.isLt
  obtain _ | m := m
  · have h : Fin.ofNat 2 2 = 0 := rfl
    simp only [h, sub_zero]
    grind
  · rw [Fin.sub_def]
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (show 2 < m + 1 + 2 by omega)]
    split
    · rw [Nat.mod_eq_of_lt] <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt] <;> omega

/-- Merging the first two of `m + 2` blocks and rotating once is rotating twice and merging the last
two blocks. -/
private theorem val_succAbove_castSucc_add_two (j : Fin (m + 1)) :
    ((Fin.succAboveOrderEmb (Fin.last (m + 1)).castSucc).toOrderHom j.castSucc : ℕ) + 2 =
      (Fin.succAboveOrderEmb 1).toOrderHom j.succ := by
  simp only [OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.val_succAbove,
    Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_one]
  grind

variable {I : Type*}

/-- Exchanging the first two blocks of legs. The input is a pair of an ordered partition of the legs
into `m + 2` blocks and the legs, as for `rotateLegs`. -/
@[expose, simps]
def swapFirstBlocks (l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))) :
    (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f)) :=
  (fun i ↦ Equiv.swap 0 1 (l.1 i), l.2)

private theorem predAbove_swapFirstBlocks (l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))) (i : I) :
    Fin.predAbove 0 (l.1 i) = Fin.predAbove 0 ((swapFirstBlocks l).1 i) := by
  rw [swapFirstBlocks_fst, Equiv.swap_apply_def]
  split_ifs with h h <;> simp [h]

variable {l : (I → Fin (m + 2)) × (I → (S ⟶ Over.mk f))}
  (hl : ∀ i i', l.1 i = 0 → l.1 i' = 1 →
    Disjoint (Set.range (graphSection (l.2 i))) (Set.range (graphSection (l.2 i'))))

include hl

private theorem disjoint_swapFirstBlocks (i i' : I)
    (hi : (swapFirstBlocks l).1 i = 0) (hi' : (swapFirstBlocks l).1 i' = 1) :
    Disjoint (Set.range (graphSection (l.2 i))) (Set.range (graphSection (l.2 i'))) := by
  rw [swapFirstBlocks_fst, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hi
  rw [swapFirstBlocks_fst, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hi'
  exact (hl i' i hi' hi).symm

variable [IsSeparated f] [Fintype I]

/-- If the legs in the first block are disjoint from those in the second, then the legs satisfy the
condition for merging these two blocks into the first block of a partition `d`. -/
theorem isDisjointMerge_legsCompl_succAbove_one {d : I → Fin (m + 1)}
    (hd : ∀ i, d i = Fin.predAbove 0 (l.1 i)) :
    IsDisjointMerge (Fin.succAboveOrderEmb 1).toOrderHom (legsCompl l.1 l.2)
      (legsCompl d l.2) := by
  obtain rfl := funext hd
  refine isDisjointMerge_legsCompl ?_ ?_ (fun i ↦ ?_) fun i i' h h' ↦ ?_
  · simp
  · simp only [Fin.ext_iff, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
      Fin.val_succAbove, Fin.val_last, Fin.val_one]
    grind
  · simp only [Fin.le_def, Fin.lt_def, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
      Fin.val_succAbove, Fin.val_predAbove, Fin.val_castSucc, Fin.val_succ, Fin.val_one,
      Fin.val_zero]
    grind
  · have key : l.1 i = 0 ∧ l.1 i' = 1 := by
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_predAbove, Fin.val_zero, Fin.val_one] at *
      grind
    exact hl i i' key.1 key.2

/-- The first two blocks become the last two blocks after two rotations. If the legs in the first
block are disjoint from those in the second, then the legs after two rotations satisfy the condition
for merging the last two blocks. The merged legs are the rotation of the legs in which the first two
blocks are merged. -/
theorem isDisjointMerge_legsCompl_iterate_rotateLegs_two {d : I → Fin (m + 1)}
    (hd : ∀ i, d i = Fin.predAbove 0 (l.1 i)) :
    IsDisjointMerge (Fin.succAboveOrderEmb (Fin.last (m + 1)).castSucc).toOrderHom
      (legsCompl ((rotateLegs ha)^[2] l).1 ((rotateLegs ha)^[2] l).2)
      (legsCompl (rotateLegs ha (d, l.2)).1 (rotateLegs ha (d, l.2)).2) := by
  obtain rfl := funext hd
  have h₀ (b : Fin (m + 2)) : (b : ℕ) < 2 ↔ Fin.predAbove 0 b = 0 := by
    simp only [Fin.ext_iff, Fin.val_predAbove, Fin.val_zero]
    grind
  rw [iterate_rotateLegs l (by omega)]
  simp only [h₀]
  refine isDisjointMerge_legsCompl ?_ ?_ (fun i ↦ ?_) fun i i' h h' ↦ ?_
  · simp
  · simp
  · simp only [rotateLegs_fst, Fin.le_def, Fin.lt_def, OrderEmbedding.toOrderHom_coe,
      Fin.succAboveOrderEmb_apply, Fin.val_succAbove, Fin.val_predAbove, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, Fin.coe_sub_one, val_sub_ofNat_two,
      Fin.ext_iff (b := (0 : Fin (m + 1)))]
    grind
  · have key : l.1 i = 0 ∧ l.1 i' = 1 := by
      rw [rotateLegs_fst, rotateLegs_fst, sub_left_inj] at h
      simp only [Fin.ext_iff, Fin.lt_def, val_sub_ofNat_two, Fin.val_predAbove, Fin.val_zero,
        Fin.val_one] at *
      grind
    simp only [key, Fin.predAbove_right_zero, ite_true]
    exact disjoint_range_graphSection_of_comp_eq _ rfl (by simp) (hl i i' key.1 key.2)

/-- **Exchanging the first two blocks of legs**, if the legs in the first block are disjoint from
those in the second: the equivalence `repartition` for the partition in which the two blocks form
one block. -/
def repartitionSwap :
    GlobalShtuka ha l.1 n l.2 ≌ GlobalShtuka ha (swapFirstBlocks l).1 n (swapFirstBlocks l).2 :=
  repartition (isDisjointMerge_legsCompl_succAbove_one hl fun _ ↦ rfl)
    (isDisjointMerge_legsCompl_succAbove_one (l := swapFirstBlocks l)
      (disjoint_swapFirstBlocks hl) (predAbove_swapFirstBlocks l))

/-- `repartitionSwap` is `repartition` for the partition in which the first two blocks form one
block, so the results on `repartition` apply to it. -/
theorem repartitionSwap_eq
    (h : IsDisjointMerge (Fin.succAboveOrderEmb 1).toOrderHom (legsCompl l.1 l.2)
      (legsCompl (fun i ↦ Fin.predAbove 0 (l.1 i)) l.2))
    (h' : IsDisjointMerge (Fin.succAboveOrderEmb 1).toOrderHom
      (legsCompl (swapFirstBlocks l).1 (swapFirstBlocks l).2)
      (legsCompl (fun i ↦ Fin.predAbove 0 (l.1 i)) l.2)) :
    repartitionSwap (ha := ha) (n := n) hl = repartition h h' := (rfl)

/-- Exchanging the last two blocks of the legs after two rotations, which are the first two blocks
of the given legs, moved by the partial Frobenius. This is the equivalence `repartition` for the
partition in which the two blocks form one block. -/
def repartitionIterateRotateLegsSwap :
    GlobalShtuka ha ((rotateLegs ha)^[2] l).1 n ((rotateLegs ha)^[2] l).2 ≌
      GlobalShtuka ha ((rotateLegs ha)^[2] (swapFirstBlocks l)).1 n
        ((rotateLegs ha)^[2] (swapFirstBlocks l)).2 :=
  repartition (isDisjointMerge_legsCompl_iterate_rotateLegs_two hl fun _ ↦ rfl)
    (isDisjointMerge_legsCompl_iterate_rotateLegs_two (l := swapFirstBlocks l)
      (disjoint_swapFirstBlocks hl) (predAbove_swapFirstBlocks l))

/-- `repartitionIterateRotateLegsSwap` is `repartition` for the partition in which the last two
blocks form one block, so the results on `repartition` apply to it. -/
theorem repartitionIterateRotateLegsSwap_eq
    (h : IsDisjointMerge (Fin.succAboveOrderEmb (Fin.last (m + 1)).castSucc).toOrderHom
      (legsCompl ((rotateLegs ha)^[2] l).1 ((rotateLegs ha)^[2] l).2)
      (legsCompl (rotateLegs ha (fun i ↦ Fin.predAbove 0 (l.1 i), l.2)).1
        (rotateLegs ha (fun i ↦ Fin.predAbove 0 (l.1 i), l.2)).2))
    (h' : IsDisjointMerge (Fin.succAboveOrderEmb (Fin.last (m + 1)).castSucc).toOrderHom
      (legsCompl ((rotateLegs ha)^[2] (swapFirstBlocks l)).1
        ((rotateLegs ha)^[2] (swapFirstBlocks l)).2)
      (legsCompl (rotateLegs ha (fun i ↦ Fin.predAbove 0 (l.1 i), l.2)).1
        (rotateLegs ha (fun i ↦ Fin.predAbove 0 (l.1 i), l.2)).2)) :
    repartitionIterateRotateLegsSwap (n := n) hl = repartition h h' := (rfl)

/-- **The partial Frobenius functors of two blocks of disjoint legs commute.** Applying the partial
Frobenius twice moves the legs in the first block and then those in the second block. If the legs in
the first block are disjoint from those in the second, this agrees with moving them in the other
order, after exchanging the two blocks before and afterwards. -/
def repartitionSwapCompIteratePartialFrobenius :
    (repartitionSwap hl).functor ⋙ iteratePartialFrobenius (n := n) (r := 2)
        (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs (ha := ha)
          (swapFirstBlocks l) i) ≅
      iteratePartialFrobenius (r := 2)
          (fun i _ ↦ isPartialFrobeniusAdmissible_iterate_rotateLegs l i) ⋙
        (repartitionIterateRotateLegsSwap hl).functor :=
  repartitionCompIteratePartialFrobenius
    (c := fun i ↦ ((rotateLegs ha)^[i] l).1) (x := fun i ↦ ((rotateLegs ha)^[i] l).2)
    (c₁ := fun i ↦ ((rotateLegs ha)^[i] (swapFirstBlocks l)).1)
    (x₁ := fun i ↦ ((rotateLegs ha)^[i] (swapFirstBlocks l)).2) _ _
    (isPartialFrobeniusAdmissible_rotateLegs (fun i ↦ Fin.predAbove 0 (l.1 i), l.2)) _ _ _ _
    val_succAbove_castSucc_add_two val_succAbove_castSucc_add_two

end TwoBlocks

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
