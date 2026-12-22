/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.GermExt
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Recognizing locally constant étale sheaves of modules on germs

Let `F` be an étale sheaf of `Λ`-modules on `S`, let `u : X ⟶ S` be étale, and let `φ` be a linear
map from a module `M` to the sections of `F` over `X`. If at every geometric point of `S` and every
lift of it to `X` the germs of the sections `φ m` run bijectively through the stalk of `F`, then
`φ` identifies the restriction of `F` to `X` with the constant sheaf on `M`
(`AlgebraicGeometry.Scheme.nonempty_smallEtalePullback_iso_constantSheaf_of_bijective_germ`). If
moreover `u` is surjective, `F` is locally constant with value `M`
(`CategoryTheory.Sheaf.IsLocallyConstantIn.of_bijective_germ`).
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {S X : Scheme.{u}} {Λ : Type u} [Ring Λ]
  (F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) (u : X ⟶ S) [Etale u]
  {M : ModuleCat.{u} Λ} (φ : M ⟶ F.obj.obj (op (Etale.mk u)))

/-- The structure morphism of an étale `X`-scheme, as a morphism of étale `S`-schemes. -/
private noncomputable def toMk (W : X.Etale) : u.smallEtaleMap.obj W ⟶ Etale.mk u :=
  MorphismProperty.Over.homMk W.hom

private theorem map_toMk {V W : X.Etale} (g : V ⟶ W) :
    u.smallEtaleMap.map g ≫ toMk u W = toMk u V :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w g)

/-- The map from the constant presheaf on `M` to the restriction of `F` to `X` given by `φ`. -/
private noncomputable def constToPushforward : (Functor.const (X.Etale)ᵒᵖ).obj M ⟶
    ((u.smallEtaleMap.sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology X)
      (smallEtaleTopology S)).obj F).obj where
  app W := φ ≫ F.obj.map (toMk u W.unop).op
  naturality V W g := by
    -- The constant presheaf sends `g` to `𝟙 M` (`Functor.const_obj_map`), and the pushforward
    -- along `u.smallEtaleMap` sends it to the restriction along `u.smallEtaleMap.map g.unop`.
    change 𝟙 M ≫ φ ≫ _ = (φ ≫ _) ≫ F.obj.map (u.smallEtaleMap.map g.unop).op
    rw [Category.id_comp, Category.assoc, ← F.obj.map_comp, ← op_comp, map_toMk]

/-- A sieve on an étale `X`-scheme which contains a covering sieve of étale `S`-schemes covers. -/
private theorem mem_of_forall_fiber {W : X.Etale} (R : Sieve W)
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ S)
      (w : (pointSmallEtale y).fiber.obj (u.smallEtaleMap.obj W)), ∃ (V : S.Etale)
        (f : V ⟶ u.smallEtaleMap.obj W) (v : (pointSmallEtale y).fiber.obj V),
        (pointSmallEtale y).fiber.map f v = w ∧
        ∀ (V' : X.Etale) (g : V' ⟶ W) (k : u.smallEtaleMap.obj V' ⟶ V),
          k ≫ f = u.smallEtaleMap.map g → R g) : R ∈ smallEtaleTopology X W := by
  let Q : Sieve (u.smallEtaleMap.obj W) :=
    { arrows V f := ∀ (V' : X.Etale) (g : V' ⟶ W) (k : u.smallEtaleMap.obj V' ⟶ V),
          k ≫ f = u.smallEtaleMap.map g → R g
      downward_closed := fun {V V₁ f} hf a V' g k hk ↦
        hf V' g (k ≫ a) (by rw [Category.assoc, hk]) }
  have hQ : Q ∈ smallEtaleTopology S _ := (mem_smallEtaleTopology_iff_forall_fiber Q).2
    fun Ω _ _ y w ↦ by
      obtain ⟨V, f, v, hv, hf⟩ := h Ω y w
      exact ⟨V, f, v, hf, hv⟩
  rw [mem_smallEtaleTopology_iff] at hQ ⊢
  intro q
  obtain ⟨V, f, v, hf, hv⟩ := hQ q
  have hV : V.hom = (f.left ≫ W.hom) ≫ u :=
    ((MorphismProperty.Over.w f).symm.trans (Category.assoc _ _ _).symm)
  have : Etale (f.left ≫ W.hom) := by
    have : Etale ((f.left ≫ W.hom) ≫ u) := hV ▸ V.prop
    exact MorphismProperty.of_postcomp @Etale _ u ‹_› this
  let V' : X.Etale := Etale.mk (f.left ≫ W.hom)
  let g : V' ⟶ W := MorphismProperty.Over.homMk f.left
  exact ⟨V', g, v, hf V' g (MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans hV))
    (MorphismProperty.Over.Hom.ext (Category.id_comp _)), hv⟩

variable (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ S)
  (p : (pointSmallEtale y).fiber.obj (Etale.mk u)),
    Function.Bijective fun m : M ↦ (pointSmallEtale y).toPresheafFiber _ p F.obj (φ m))

include h

/-- **Recognizing constant étale sheaves on germs.** Let `u : X ⟶ S` be étale and let
`φ : M ⟶ F(X)` be a linear map to the sections over `X` of an étale sheaf of modules `F` on `S`. If
the germs of the sections `φ m`, for `m : M`, run bijectively through the stalk of `F` at each lift
to `X` of a geometric point of `S`, the restriction of `F` to `X` is the constant sheaf on `M`. -/
theorem nonempty_smallEtalePullback_iso_constantSheaf_of_bijective_germ :
    Nonempty ((u.smallEtalePullback (ModuleCat.{u} Λ)).obj F ≅
      (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M) := by
  have hinj : Presheaf.IsLocallyInjective (smallEtaleTopology X) (constToPushforward F u φ) := by
    refine ⟨fun {W} (m : M) (m' : M) hm ↦ mem_of_forall_fiber u _ fun Ω _ _ y w ↦ ?_⟩
    -- `constToPushforward` at `W` is `φ` followed by restriction along `toMk u W.unop`.
    have hm : F.obj.map (toMk u W.unop).op (φ m) = F.obj.map (toMk u W.unop).op (φ m') := hm
    -- The germs of `φ m` and `φ m'` agree at the image of `w` in `X`.
    obtain rfl : m = m' := (h Ω y ((pointSmallEtale y).fiber.map (toMk u W.unop) w)).1 <| by
      -- The germ of `φ m` at the image of `w` in `X`, as a section over `Etale.mk u`.
      change (pointSmallEtale y).toPresheafFiber _ _ F.obj (φ m) =
        (pointSmallEtale y).toPresheafFiber _ _ F.obj (φ m')
      rw [← GrothendieckTopology.Point.toPresheafFiber_w_apply, hm,
        GrothendieckTopology.Point.toPresheafFiber_w_apply]
    exact ⟨_, 𝟙 _, w, by simp, fun V' g k _ ↦ rfl⟩
  have hsurj : Presheaf.IsLocallySurjective (smallEtaleTopology X) (constToPushforward F u φ) := by
    refine ⟨fun {W} s ↦ mem_of_forall_fiber u _ fun Ω _ _ y w ↦ ?_⟩
    -- A section of the pushforward over `W` is a section of `F` over `u.smallEtaleMap.obj W`.
    let s : F.obj.obj (op (u.smallEtaleMap.obj W)) := s
    obtain ⟨m, hm⟩ := (h Ω y ((pointSmallEtale y).fiber.map (toMk u W) w)).2
      ((pointSmallEtale y).toPresheafFiber _ w F.obj s)
    -- The section `s` agrees with the restriction of `φ m` on a neighbourhood `V` of `w`.
    obtain ⟨V, f, v, hv, hf⟩ := ((pointSmallEtale y).toPresheafFiber_eq_iff' (P := F.obj) _ w
      (F.obj.map (toMk u W).op (φ m)) s).1
        ((GrothendieckTopology.Point.toPresheafFiber_w_apply ..).trans hm)
    refine ⟨V, f, v, hv, fun V' g k hk ↦ ⟨m, ?_⟩⟩
    -- Unfold `constToPushforward` at `V'` and the pushforward's restriction along `g`.
    change F.obj.map (toMk u V').op (φ m) = F.obj.map (u.smallEtaleMap.map g).op s
    rw [← map_toMk u g, ← hk, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
    exact congrArg (F.obj.map k.op) hf
  let G := (u.smallEtaleMap.sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology X)
    (smallEtaleTopology S)).obj F
  have := isIso_homMk_sheafifyLift (F := G) _ (constToPushforward F u φ)
  exact ⟨(u.smallEtalePullbackIsoMapPushforward (ModuleCat.{u} Λ)).app F ≪≫
    (asIso (ObjectProperty.homMk (sheafifyLift _ (constToPushforward F u φ) G.property) :
      (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M ⟶ G)).symm⟩

/-- **Recognizing locally constant étale sheaves on germs.** Let `u : X ⟶ S` be étale and
surjective and let `φ : M ⟶ F(X)` be a linear map to the sections over `X` of an étale sheaf of
modules `F` on `S`. If the germs of the sections `φ m`, for `m : M`, run bijectively through the
stalk of `F` at each lift to `X` of a geometric point of `S`, the sheaf `F` is locally constant
with value `M`. -/
theorem _root_.CategoryTheory.Sheaf.IsLocallyConstantIn.of_bijective_germ [Surjective u]
    {P : ObjectProperty (ModuleCat.{u} Λ)} (hM : P M) :
    F.IsLocallyConstantIn (smallEtaleTopology S) P :=
  .of_etaleCover_constantSheaf (fun _ : Unit ↦ u)
    (by simp [Set.iUnion_const, u.surjective.range_eq]) fun _ ↦
    ⟨M, hM, nonempty_smallEtalePullback_iso_constantSheaf_of_bijective_germ F u φ h⟩

end AlgebraicGeometry.Scheme
