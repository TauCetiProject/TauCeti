/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Over
public import TauCeti.CategoryTheory.Comma.Over

/-!
# Base change of finite coproducts in finitary pre-extensive categories

In a finitary pre-extensive category finite coproducts are universal: they are stable under
pullback. Phrased in over categories, base change `Over.pullback f : Over S ⥤ Over T` along any
morphism `f : T ⟶ S` preserves finite coproducts. This applies for instance to schemes, where
it says that the fibre product of a finite disjoint union with `T` over `S` is the disjoint
union of the fibre products.

## Main results

* `CategoryTheory.Over.preservesColimitsOfShape_discrete_pullback`: in a finitary pre-extensive
  category, `Over.pullback f` preserves finite coproducts.
* `CategoryTheory.FinitaryPreExtensive.isPullback_sigmaMap_sigmaDesc_id`: in a finitary
  pre-extensive category, the base change of the fold map `∐_j Y ⟶ Y` along `f : S ⟶ Y` is the
  fold map `∐_j S ⟶ S`.
* `CategoryTheory.FinitaryPreExtensive.nonempty_isColimit_cofan_lift`: in a finitary pre-extensive
  category, if sections exhibit `Z ⟶ T` as a finite coproduct of copies of `T`, the induced sections
  do so for every base change of `Z ⟶ T`.
* `CategoryTheory.FinitaryExtensive.isIso_inl_of_epi`: in a finitary extensive category, a coproduct
  inclusion which is an epimorphism is an isomorphism.
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S T : C} (f : T ⟶ S) [HasPullbacksAlong f]

/-- In a finitary pre-extensive category, base change of objects over `S` along any `f : T ⟶ S`
preserves finite coproducts. -/
instance preservesColimitsOfShape_discrete_pullback [FinitaryPreExtensive C] (J : Type*)
    [Finite J] : PreservesColimitsOfShape (Discrete J) (Over.pullback f) where
  preservesColimit {K} := ⟨fun {c} hc ↦ ⟨by
    -- The forgetful functors create colimits, and the image under `Over.forget S` of the
    -- coproduct `c` is universal, so it suffices that the base change of each coproduct
    -- inclusion is a pullback of it.
    apply isColimitOfReflects (Over.forget T)
    refine (FinitaryPreExtensive.isUniversal_finiteCoproducts
      (isColimitOfPreserves (Over.forget S) hc) _
      (Discrete.natTrans fun j ↦ pullback.fst (K.obj j).hom f) (pullback.fst c.pt.hom f) ?_
      (NatTrans.Equifibered.of_discrete _) fun j ↦ ?_).some
    · ext j
      simp
    · exact isPullback_pullback_map_left f (c.ι.app j)⟩⟩

/-- In a finitary pre-extensive category, base change of objects over `S` preserves finite
coproducts. -/
instance [FinitaryPreExtensive C] : PreservesFiniteCoproducts (Over.pullback f) :=
  ⟨fun _ ↦ inferInstance⟩

end CategoryTheory.Over

namespace CategoryTheory.FinitaryPreExtensive

variable {C : Type u} [Category.{v} C] [FinitaryPreExtensive C]

/-- In a finitary pre-extensive category, the base change of the fold map `∐_j Y ⟶ Y` along any
morphism `f : S ⟶ Y` is the fold map `∐_j S ⟶ S`, with first projection `∐_j f`. -/
lemma isPullback_sigmaMap_sigmaDesc_id {J : Type*} [Finite J] {S Y : C} (f : S ⟶ Y)
    [HasPullback (Sigma.desc fun _ : J ↦ 𝟙 Y) f] :
    IsPullback (Limits.Sigma.map fun _ : J ↦ f) (Sigma.desc fun _ : J ↦ 𝟙 S)
      (Sigma.desc fun _ : J ↦ 𝟙 Y) f := by
  have hS := coproductIsCoproduct fun _ : J ↦ S
  have h₁ : Cofan.IsColimit.desc hS (fun j ↦ f ≫ (Cofan.mk _ (Sigma.ι fun _ : J ↦ Y)).inj j) =
      Limits.Sigma.map fun _ : J ↦ f :=
    Cofan.IsColimit.hom_ext hS _ _ fun j ↦ by rw [Cofan.IsColimit.fac]; simp
  have h₂ : Cofan.IsColimit.desc hS (fun _ ↦ 𝟙 S) = Sigma.desc fun _ : J ↦ 𝟙 S :=
    Cofan.IsColimit.hom_ext hS _ _ fun j ↦ by rw [Cofan.IsColimit.fac]; simp
  rw [← h₁, ← h₂]
  exact IsUniversalColimit.isPullback_of_isColimit_right
    (isUniversal_finiteCoproducts (coproductIsCoproduct fun _ : J ↦ Y)) (fun _ ↦ 𝟙 _)
    (Sigma.desc fun _ ↦ 𝟙 Y) f (fun _ ↦ f) (fun _ ↦ 𝟙 _) (fun _ ↦ IsPullback.id_vert f) hS

/-- In a finitary pre-extensive category, let `σ i : T ⟶ Z` be finitely many sections of
`p : Z ⟶ T` which exhibit `Z` as a coproduct of copies of `T`. Then the sections of a base change
`P ⟶ W` of `p` which the `σ i` induce exhibit `P` as a coproduct of copies of `W`. -/
lemma nonempty_isColimit_cofan_lift {ι : Type*} [Finite ι] {Z T P W : C} {p : Z ⟶ T}
    {σ : ι → (T ⟶ Z)} (hσ : IsColimit (Cofan.mk Z σ)) (hp : ∀ i, σ i ≫ p = 𝟙 T)
    {fst : P ⟶ Z} {snd : P ⟶ W} {h : W ⟶ T} (sq : IsPullback fst snd p h) :
    Nonempty (IsColimit (Cofan.mk P fun i ↦ sq.lift (h ≫ σ i) (𝟙 W) (by simp [hp]))) := by
  refine IsUniversalColimit.nonempty_isColimit_of_isPullback_left
    (isUniversal_finiteCoproducts hσ) (fun i ↦ σ i ≫ p) p h (fun _ ↦ 𝟙 W) (fun _ ↦ h)
    (fun i ↦ ?_) sq.flip _ (Iso.refl _)
  rw [hp]
  exact IsPullback.id_horiz h

end CategoryTheory.FinitaryPreExtensive

namespace CategoryTheory.FinitaryExtensive

variable {C : Type u} [Category.{v} C] [FinitaryExtensive C]

/-- In a finitary extensive category, the inclusion of a summand is an isomorphism if it is an
epimorphism: the other summand is initial. -/
theorem isIso_inl_of_epi {X Y : C} {c : BinaryCofan X Y} (hc : IsColimit c) [Epi c.inl] :
    IsIso c.inl := by
  -- The two inclusions of `c.pt` into `c.pt ⨿ c.pt` agree on `X`, hence everywhere, hence on `Y`.
  have h : (coprod.inl : c.pt ⟶ c.pt ⨿ c.pt) =
      hc.desc (BinaryCofan.mk (c.inl ≫ coprod.inl) (c.inr ≫ coprod.inr)) := by
    rw [← cancel_epi c.inl]
    exact (hc.fac (BinaryCofan.mk (c.inl ≫ coprod.inl) (c.inr ≫ coprod.inr)) ⟨.left⟩).symm
  have h' : c.inr ≫ coprod.inl = c.inr ≫ (coprod.inr : c.pt ⟶ c.pt ⨿ c.pt) := by
    rw [h]
    exact hc.fac (BinaryCofan.mk (c.inl ≫ coprod.inl) (c.inr ≫ coprod.inr)) ⟨.right⟩
  -- So the inclusion of `Y` factors through the initial pullback of the two inclusions.
  obtain ⟨t, -, -⟩ := (isPullback_initial_to_binaryCofan (coprodIsCoprod c.pt c.pt)).exists_lift
    c.inr c.inr h'
  have : IsIso t := initialIsInitial.isIso_to t
  exact (BinaryCofan.isColimit_iff_isIso_inl (initialIsInitial.ofIso (asIso t).symm) _).mp ⟨hc⟩

end CategoryTheory.FinitaryExtensive
