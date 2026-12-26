/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CompactlyGenerated
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pushout

/-!
# Weak equivalences of simplicial sets and maps into singular simplicial sets

The weak equivalences of the Kan–Quillen model structure on simplicial sets are the maps `f : X ⟶ Y`
whose geometric realization `|f|` is a weak homotopy equivalence. They are detected by mapping into
the singular simplicial sets of spaces: `f` is a weak equivalence exactly when the restriction
`Fun(Y, Sing T) ⟶ Fun(X, Sing T)` is a weak homotopy equivalence for every space `T`
(`SSet.modelCategoryQuillen.weakEquivalence_iff_forall_isWeakHomotopyEquivalence_pre_app`).

In one direction, homotopy classes of maps `X ⟶ Sing T` are homotopy classes of maps `|X| ⟶ T`, so
`f` induces bijections on them when `|f|` is a homotopy equivalence, which by Whitehead's theorem
holds for every weak equivalence `f`. As `f ▷ K` is again a weak equivalence for every simplicial
set `K`, because `|X ⊗ K| ⟶ |X| × |K|` is a weak homotopy equivalence, the same holds for homotopy
classes of maps from every `K` to the two mapping spaces.

Mapping into `Sing T` turns pushouts into pullbacks, so the criterion gives the **gluing lemma** for
weak equivalences, `SSet.modelCategoryQuillen.weakEquivalence_of_isPushout_of_isPushout`.

## Main results

* `SSet.modelCategoryQuillen.toTopHomotopyEquivOfWeakEquivalence`: the realization of a weak
  equivalence is a homotopy equivalence.
* `SSet.modelCategoryQuillen.weakEquivalence_whiskerRight`,
  `SSet.modelCategoryQuillen.weakEquivalence_whiskerLeft`: weak equivalences are stable under
  products with a fixed simplicial set.
* `SSet.modelCategoryQuillen.weakEquivalence_iff_forall_isWeakHomotopyEquivalence_pre_app`: weak
  equivalences are detected by mapping into singular simplicial sets.
* `SSet.modelCategoryQuillen.weakEquivalence_of_isPushout_of_isPushout`: the gluing lemma.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Sections I.11 and II.8.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Simplicial

universe u

namespace SSet.modelCategoryQuillen

variable {X Y : SSet.{u}}

/-- **Whitehead's theorem for realizations**: the realization of a weak equivalence of simplicial
sets is a homotopy equivalence, as realizations are CW complexes. -/
noncomputable def toTopHomotopyEquivOfWeakEquivalence (f : X ⟶ Y) [WeakEquivalence f] :
    ContinuousMap.HomotopyEquiv |X| |Y| :=
  have hX : TauCeti.CWType |X| := cwType_toTop X
  have hY : TauCeti.CWType |Y| := cwType_toTop Y
  ((weakEquivalence_iff f).1 ‹_›).homotopyEquiv

/-- The homotopy equivalence given by a weak equivalence `f` has underlying map `|f|`. -/
@[simp]
lemma toTopHomotopyEquivOfWeakEquivalence_toFun (f : X ⟶ Y) [WeakEquivalence f] :
    (toTopHomotopyEquivOfWeakEquivalence f).toFun = (toTop.map f).hom := by
  have : TauCeti.CWType |X| := cwType_toTop X
  have : TauCeti.CWType |Y| := cwType_toTop Y
  exact ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun _

/-- The product of a weak equivalence with a fixed simplicial set is a weak equivalence. -/
instance weakEquivalence_whiskerRight (f : X ⟶ Y) [WeakEquivalence f] (K : SSet.{u}) :
    WeakEquivalence (f ▷ K) := by
  rw [weakEquivalence_iff]
  let e := (toTopHomotopyEquivOfWeakEquivalence f).prodCongr (.refl |K|)
  -- The underlying map of `e` is `|f| ▷ |K|`, since both are `|f|` on `|X|` and `𝟙` on `|K|`.
  have he : (prodComparison toTop Y K).hom.comp (toTop.map (f ▷ K)).hom =
      e.toFun.comp (prodComparison toTop X K).hom := by
    rw [← TopCat.hom_comp, prodComparison_natural_whiskerRight]
    refine ContinuousMap.ext fun z ↦ Prod.ext ?_ rfl
    exact (DFunLike.congr_fun (toTopHomotopyEquivOfWeakEquivalence_toFun f) _).symm
  refine (isWeakHomotopyEquivalence_prodComparison_toTop Y K).of_postcomp ?_
  rw [he]
  exact e.isWeakHomotopyEquivalence.comp (isWeakHomotopyEquivalence_prodComparison_toTop X K)

/-- The product of a fixed simplicial set with a weak equivalence is a weak equivalence. -/
instance weakEquivalence_whiskerLeft (K : SSet.{u}) (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (K ◁ f) := by
  have : WeakEquivalence (K ◁ f ≫ (β_ K Y).hom) := by
    rw [BraidedCategory.braiding_naturality_right]
    infer_instance
  exact weakEquivalence_of_postcomp (K ◁ f) (β_ K Y).hom

/-- A weak equivalence `f : X ⟶ Y` induces a bijection on homotopy classes of maps into the singular
simplicial set of any space `T`. -/
private lemma homotopy_singular_of_weakEquivalence (f : X ⟶ Y) [WeakEquivalence f]
    (T : TopCat.{u}) :
    (∀ g : X ⟶ TopCat.toSSet.obj T, ∃ h : Y ⟶ TopCat.toSSet.obj T, Nonempty (Homotopy (f ≫ h) g)) ∧
      ∀ h h' : Y ⟶ TopCat.toSSet.obj T,
        Nonempty (Homotopy (f ≫ h) (f ≫ h')) → Nonempty (Homotopy h h') := by
  let e := toTopHomotopyEquivOfWeakEquivalence f
  have he : e.toFun = (toTop.map f).hom := toTopHomotopyEquivOfWeakEquivalence_toFun f
  have hinv := e.left_inv
  have hinv' := e.right_inv
  rw [he] at hinv hinv'
  simp only [nonempty_homotopy_iff_homotopic_homEquiv_symm,
    Adjunction.homEquiv_naturality_left_symm, TopCat.hom_comp]
  refine ⟨fun g ↦ ⟨sSetTopAdj.homEquiv _ _
    (TopCat.ofHom (((sSetTopAdj.homEquiv X T).symm g).hom.comp e.invFun)), ?_⟩, fun h h' H ↦ ?_⟩
  · rw [Equiv.symm_apply_apply, TopCat.hom_ofHom, ContinuousMap.comp_assoc]
    exact (ContinuousMap.Homotopic.refl _).comp hinv
  · have H' := H.comp (ContinuousMap.Homotopic.refl e.invFun)
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc] at H'
    exact (((ContinuousMap.Homotopic.refl _).comp hinv').symm.trans H').trans
      ((ContinuousMap.Homotopic.refl _).comp hinv')

/-- **Weak equivalences are detected by mapping into singular simplicial sets**: `f : X ⟶ Y` is a
weak equivalence exactly when, for every space `T`, the restriction
`Fun(Y, Sing T) ⟶ Fun(X, Sing T)` along `f` is a weak homotopy equivalence. -/
theorem weakEquivalence_iff_forall_isWeakHomotopyEquivalence_pre_app (f : X ⟶ Y) :
    WeakEquivalence f ↔
      ∀ T : TopCat.{u}, IsWeakHomotopyEquivalence ((pre f).app (TopCat.toSSet.obj T)) := by
  refine ⟨fun _ T ↦ isWeakHomotopyEquivalence_of_postcomp_homotopy _ (fun {K} k ↦ ?_)
    fun {K g h} H ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨h, ⟨H⟩⟩ := (homotopy_singular_of_weakEquivalence (f ▷ K) T).1 (uncurry k)
    refine ⟨curry h, ?_⟩
    have H' := H.curry
    rw [← curry_pre_app, curry_uncurry] at H'
    exact ⟨H'⟩
  · have H' := H.uncurry
    rw [uncurry_pre_app, uncurry_pre_app] at H'
    obtain ⟨H''⟩ := (homotopy_singular_of_weakEquivalence (f ▷ K) T).2 _ _ ⟨H'⟩
    have H''' := H''.curry
    rw [curry_uncurry, curry_uncurry] at H'''
    exact ⟨H'''⟩
  · obtain ⟨e, he⟩ := exists_homotopyEquiv_toFun_eq_toTop_map f fun T ↦
      have := hf T
      IsWeakHomotopyEquivalence.bijective_mapπ₀ _
    rw [weakEquivalence_iff, ← he]
    exact e.isWeakHomotopyEquivalence

/-- **The gluing lemma** for weak equivalences. Consider a map from the span `B ⟵ A ⟶ C` to the span
`B' ⟵ A' ⟶ C'`, where `A ⟶ B` and `A' ⟶ B'` are monomorphisms. If its three components are weak
equivalences, then so is the induced map of the pushouts. -/
theorem weakEquivalence_of_isPushout_of_isPushout {A B C P A' B' C' P' : SSet.{u}}
    {i : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    {i' : A' ⟶ B'} {g' : A' ⟶ C'} {l' : B' ⟶ P'} {r' : C' ⟶ P'} [Mono i] [Mono i']
    (sq : IsPushout i g l r) (sq' : IsPushout i' g' l' r')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {f : P ⟶ P'}
    [ha : WeakEquivalence a] [hb : WeakEquivalence b] [hc : WeakEquivalence c]
    (hi : i ≫ b = a ≫ i') (hl : l ≫ f = b ≫ l') (hr : r ≫ f = c ≫ r') : WeakEquivalence f := by
  rw [weakEquivalence_iff_forall_isWeakHomotopyEquivalence_pre_app] at ha hb hc ⊢
  intro T
  have := ha T
  have := hb T
  have := hc T
  exact isWeakHomotopyEquivalence_pre_app_of_isPushout_of_isPushout sq sq' _ hi hl hr

end SSet.modelCategoryQuillen
