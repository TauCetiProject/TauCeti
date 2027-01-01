/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

/-!
# Kernel pairs and diagonals under base change and functors

Let `f : Y ⟶ X` and `g : Z ⟶ X`. If the base change `pullback.snd f g : Y ×_X Z ⟶ Z` of `f`
along `g` is a monomorphism (for instance an isomorphism), then the part of `Y ×_X Y` over `Z`
lies in the diagonal of `f`: the base change of `Y ×_X Y ⟶ X` along `g` factors through
`pullback.diagonal f` (`CategoryTheory.Limits.pullback.fst_eq_comp_diagonal_of_mono_snd`).

`CategoryTheory.IsPullback.diagonal` identifies the base change of a diagonal along an arbitrary
cartesian square, and `CategoryTheory.IsPullback.diagonal_lift` exhibits `U ×_X V ⟶ U ×_Y V` as a
base change of the diagonal of `X ⟶ Y`.
For the chosen fibre products, `CategoryTheory.Limits.isPullback_mapDesc_diagonal` needs only
`U ×_X V`, `X ×_Y X` and `U ×_Y V`. If `X ⟶ Y` is mono, the first pullback suffices and
`CategoryTheory.Limits.pullback.isIso_mapDesc_of_mono` makes the comparison an isomorphism.
`CategoryTheory.Limits.isPullback_diagonal_baseChange` is the first for the chosen fibre products.
It yields `Scheme.Pullback.mem_range_diagonal_baseChange_iff` for distinct fibre powers.

For composable `f` and `g`, `CategoryTheory.Limits.pullback.diagonal_comp_eq_diagonal_mapDesc`
factors the diagonal of `f ≫ g` through that of `f` whenever these two self-products exist.

A fibre product `X₁ ×_Y X₂` of `f : X₁ ⟶ Y` and `g : X₂ ⟶ Y` is the base change of the absolute
diagonal `Y ⟶ Y × Y` along `f × g : X₁ × X₂ ⟶ Y × Y` (`CategoryTheory.IsPullback.isPullback_diag`).
In particular this holds for kernel pairs. The product `X₁ × X₂` is any product cone, so that the
statement applies to the image of a product under a functor preserving it.

A functor `F` sends the diagonal of `f : X ⟶ Y` to the diagonal of `F.map f`, up to the comparison
morphism `F(X ×_Y X) ⟶ F X ×_{F Y} F X`
(`CategoryTheory.Limits.map_diagonal_comp_pullbackComparison`).
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C]

namespace Limits

variable {X Y Z : C}

/-- If the base change of `f` along `g` is a monomorphism, then the base change of
`Y ×_X Y ⟶ X` along `g` factors through the diagonal of `f`. -/
theorem pullback.fst_eq_comp_diagonal_of_mono_snd (f : Y ⟶ X) (g : Z ⟶ X) [HasPullback f f]
    [HasPullback (pullback.fst f f ≫ f) g] [HasPullback f g] [Mono (pullback.snd f g)] :
    pullback.fst (pullback.fst f f ≫ f) g =
      (pullback.fst (pullback.fst f f ≫ f) g ≫ pullback.fst f f) ≫ pullback.diagonal f := by
  set k := pullback.fst (pullback.fst f f ≫ f) g
  set h := pullback.snd (pullback.fst f f ≫ f) g
  -- The two projections of `k` to `Y` agree: together with `h` they lift to `Y ×_X Z`, and
  -- the two lifts agree after the monomorphism `Y ×_X Z ⟶ Z`.
  have hl : pullback.lift (k ≫ pullback.fst f f) h
        (by rw [Category.assoc]; exact pullback.condition) =
      pullback.lift (k ≫ pullback.snd f f) h
        (by rw [Category.assoc, ← pullback.condition]; exact pullback.condition) := by
    rw [← cancel_mono (pullback.snd f g)]
    simp
  have key : k ≫ pullback.fst f f = k ≫ pullback.snd f f := by
    simpa using congrArg (· ≫ pullback.fst f g) hl
  apply pullback.hom_ext <;> simp [key]

/-- The image under a functor `F` of the diagonal of `f : X ⟶ Y`, followed by the comparison
morphism `F(X ×_Y X) ⟶ F X ×_{F Y} F X`, is the diagonal of `F.map f`. -/
@[reassoc (attr := simp)]
theorem map_diagonal_comp_pullbackComparison {D : Type*} [Category* D] (F : C ⥤ D) (f : X ⟶ Y)
    [HasPullback f f] [HasPullback (F.map f) (F.map f)] :
    F.map (pullback.diagonal f) ≫ pullbackComparison F f f = pullback.diagonal (F.map f) := by
  ext1 <;> simp [← Functor.map_comp]

end Limits

variable {R S U V E X Y Z : C}

/-- If `E ⟶ Z` is the base change of `f : X ⟶ Y` along `g : Z ⟶ Y`, then its diagonal is the base
change of the diagonal of `f` along `E ×_Z E ⟶ X ×_Y X`. -/
theorem IsPullback.diagonal {fst : E ⟶ X} {snd : E ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    [HasPullback f f] [HasPullback snd snd] (sq : IsPullback fst snd f g) :
    IsPullback fst (pullback.diagonal snd) (pullback.diagonal f)
      (pullback.map snd snd f f fst fst g sq.w.symm sq.w.symm) := by
  refine ⟨⟨by ext <;> simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.snd ≫ pullback.fst _ _)
    (fun c ↦ ?_) (fun c ↦ ?_) (fun c m _ hm ↦ by simp [← hm])⟩⟩
  · simpa using (c.condition =≫ pullback.fst f f).symm
  · have h₁ := c.condition =≫ pullback.fst f f
    have h₂ := c.condition =≫ pullback.snd f f
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      pullback.map, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    have h : c.snd ≫ pullback.fst snd snd = c.snd ≫ pullback.snd snd snd :=
      sq.hom_ext (by simp [← h₁, ← h₂]) (by simp [pullback.condition])
    ext <;> simp [h]

/-- For `a : U ⟶ X`, `b : V ⟶ X` and `f : X ⟶ Y`, the morphism `k : U ×_X V ⟶ U ×_Y V` is the base
change of the diagonal of `f` along `U ×_Y V ⟶ X ×_Y X`. This is
`CategoryTheory.Limits.pullback_map_diagonal_isPullback` for arbitrary fibre products `R` and `S` in
place of the chosen ones. -/
theorem IsPullback.diagonal_lift {a : U ⟶ X} {b : V ⟶ X} {f : X ⟶ Y} [HasPullback f f]
    {p : R ⟶ U} {q : R ⟶ V} {p' : S ⟶ U} {q' : S ⟶ V} {k : R ⟶ S} (h : IsPullback p q a b)
    (h' : IsPullback p' q' (a ≫ f) (b ≫ f)) (hp : k ≫ p' = p) (hq : k ≫ q' = q) :
    IsPullback (p ≫ a) k (pullback.diagonal f)
      (pullback.lift (p' ≫ a) (q' ≫ b) (by simpa using h'.w)) := by
  have key (c : PullbackCone (pullback.diagonal f)
      (pullback.lift (p' ≫ a) (q' ≫ b) (by simpa using h'.w))) :
      c.fst = c.snd ≫ p' ≫ a ∧ c.fst = c.snd ≫ q' ≫ b :=
    ⟨by simpa using c.condition =≫ pullback.fst f f,
      by simpa using c.condition =≫ pullback.snd f f⟩
  refine ⟨⟨by ext <;> simp [reassoc_of% hp, reassoc_of% hq, h.w]⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun c ↦ h.lift (c.snd ≫ p') (c.snd ≫ q') ?_)
    (fun c ↦ ?_) (fun c ↦ ?_) (fun c m _ hm ↦ ?_)⟩⟩
  · simpa using (key c).1.symm.trans (key c).2
  · simpa using (key c).1.symm
  · apply h'.hom_ext <;> simp [hp, hq]
  · apply h.hom_ext <;> simp [← hm, hp, hq]

/-- For maps `a : U ⟶ Y`, `b : V ⟶ Y` and `g : Y ⟶ Z`, suppose that `U ×_Y V`, `Y ×_Z Y` and
`U ×_Z V` exist. The comparison `U ×_Y V ⟶ U ×_Z V` is a base change of the diagonal of `g`. -/
theorem Limits.isPullback_mapDesc_diagonal (a : U ⟶ Y) (b : V ⟶ Y) (g : Y ⟶ Z)
    [HasPullback a b] [HasPullback g g] [HasPullback (a ≫ g) (b ≫ g)] :
    IsPullback (pullback.fst a b ≫ a) (pullback.mapDesc a b g) (pullback.diagonal g)
      (pullback.map (a ≫ g) (b ≫ g) g g a b (𝟙 Z) (Category.comp_id _) (Category.comp_id _)) :=
  (IsPullback.of_hasPullback a b).diagonal_lift
    (IsPullback.of_hasPullback (a ≫ g) (b ≫ g)) (by simp [pullback.mapDesc, pullback.map])
    (by simp [pullback.mapDesc, pullback.map])

/-- If `U ×_Y V` exists and `g : Y ⟶ Z` is mono, the comparison `U ×_Y V ⟶ U ×_Z V` is an
isomorphism. -/
instance Limits.pullback.isIso_mapDesc_of_mono (a : U ⟶ Y) (b : V ⟶ Y) (g : Y ⟶ Z)
    [Mono g] [HasPullback a b] : IsIso (pullback.mapDesc a b g) :=
  (isPullback_mapDesc_diagonal a b g).isIso_snd_of_isIso

/-- For composable `f` and `g` with self-products of `f` and `f ≫ g`, the diagonal of the
composite factors through the diagonal of `f` via the comparison of self-products. -/
theorem Limits.pullback.diagonal_comp_eq_diagonal_mapDesc (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasPullback f f] [HasPullback (f ≫ g) (f ≫ g)] :
    pullback.diagonal (f ≫ g) = pullback.diagonal f ≫ pullback.mapDesc f f g := by
  -- This factorization expands a single diagonal, so it is not a simp rule.
  apply pullback.hom_ext <;> simp [pullback.mapDesc, pullback.map]

/-- The diagonal of a pullback is the pullback of the diagonal. -/
theorem Limits.isPullback_diagonal_baseChange {C : Type*} [Category* C]
    [HasPullbacks C] {Y X X' : C} (f : Y ⟶ X) (g : X' ⟶ X) :
    IsPullback (pullback.diagonal (pullback.snd f g)) (pullback.fst f g)
      (pullback.map (pullback.snd f g) (pullback.snd f g) f f (pullback.fst f g) (pullback.fst f g)
        g pullback.condition.symm pullback.condition.symm) (pullback.diagonal f) :=
  (IsPullback.of_hasPullback f g).diagonal.flip

/-- **A fibre product is a base change of the diagonal.** Let `R` be a fibre product of
`f : X₁ ⟶ Y` and `g : X₂ ⟶ Y` with projections `p₁` and `p₂`, and let `P` be a product `X₁ × X₂`
with projections `q₁` and `q₂`. Then `(p₁, p₂) : R ⟶ P` is the base change of the diagonal of `Y`
along `f × g : P ⟶ Y × Y`. -/
theorem IsPullback.isPullback_diag {R X₁ X₂ Y P : C} [HasBinaryProduct Y Y] {f : X₁ ⟶ Y}
    {g : X₂ ⟶ Y} {p₁ : R ⟶ X₁} {p₂ : R ⟶ X₂} (hR : IsPullback p₁ p₂ f g) {q₁ : P ⟶ X₁}
    {q₂ : P ⟶ X₂} (hP : IsLimit (BinaryFan.mk q₁ q₂)) {j : R ⟶ P}
    (h₁ : j ≫ q₁ = p₁) (h₂ : j ≫ q₂ = p₂) :
    IsPullback (p₁ ≫ f) j (diag Y) (prod.lift (q₁ ≫ f) (q₂ ≫ g)) := by
  refine .of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun c ↦ hR.lift (c.snd ≫ q₁) (c.snd ≫ q₂) ?_) (fun c ↦ ?_) (fun c ↦ ?_) fun c m _ hm ↦ ?_)
  · ext
    · simp [reassoc_of% h₁]
    · simp [reassoc_of% h₂, hR.w]
  · have h := c.condition
    exact ((by simpa using (congrArg (· ≫ prod.fst) h).symm : (c.snd ≫ q₁) ≫ f = c.fst)).trans
      (by simpa using congrArg (· ≫ prod.snd) h)
  · simpa using (congrArg (· ≫ prod.fst) c.condition).symm
  · refine BinaryFan.IsLimit.hom_ext hP ?_ ?_
    · simp [h₁]
    · simp [h₂]
  · refine hR.hom_ext ?_ ?_
    · simp [← hm, h₁]
    · simp [← hm, h₂]

end CategoryTheory
