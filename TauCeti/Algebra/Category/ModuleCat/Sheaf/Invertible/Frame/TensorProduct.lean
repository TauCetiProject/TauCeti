/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Torsor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
import TauCeti.LinearAlgebra.TensorProduct.Cyclic

/-!
# Frames of a tensor product of sheaves of modules

Let `R` be a sheaf of commutative rings on a site, and `m`, `n` frames over `U` of two sheaves of
`R`-modules `M`, `N`. The section `m ⊗ n` is a frame of `M ⊗ N`: over every `V` over `U`, the
tensor product `M(V) ⊗ N(V)` is free of rank one on `m ⊗ n`, and this property passes to the
sheafification. For invertible `M` and `N`, the map `(m, n) ↦ m ⊗ n` is equivariant in both
variables for the units of `R`, so it induces an isomorphism from the contracted product of the
torsors of frames of `M` and `N` to the torsor of frames of `M ⊗ N`.

## Main declarations

* `SheafOfModules.isFrame_sheafification_unit_app`: frames of the sheafification of a presheaf of
  modules.
* `SheafOfModules.IsFrame.tensorProductTmul`: `m ⊗ n` is a frame if `m` and `n` are.
* `SheafOfModules.frameTorsorMul`: the morphism of torsors from the contracted product of the
  torsors of frames of `M` and `N` to the torsor of frames of `M ⊗ N`.

## References

* [The Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E).
-/

public section

open CategoryTheory Opposite TauCeti.SheafOfModules MonoidalCategory

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} (ringCatSheaf R)} {U V W : Cᵒᵖ}

/-- A section `p` of a presheaf of modules `P` such that, over every `V` over `U`, every section of
`P` is a unique multiple of the restriction of `p` becomes a frame of the sheafification of `P`. -/
theorem isFrame_sheafification_unit_app {P : PresheafOfModules.{u} (ringCatSheaf R).obj}
    {p : P.obj U} (hp : ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V),
      Function.Bijective fun r : (ringCatSheaf R).obj.obj V ↦ r • P.map f p) :
    IsFrame (M := (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P).app
        U p) := by
  let η : P ⟶ ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P
  -- The map of abelian presheaves underlying `η` is `toSheafify`, by definition.
  have hs : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map η) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf))
  have hi : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map η) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P.presheaf))
  have hη ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (r : (ringCatSheaf R).obj.obj V) :
      r • ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P).val.map f
        (η.app U p) = η.app V (r • P.map f p) :=
    (congrArg (r • ·) (PresheafOfModules.naturality_apply η f p)).symm.trans
      ((η.app V).hom.map_smul r _).symm
  refine isFrame_of_locally (fun V f r hr ↦ ?_) fun V f y ↦ ?_
  · refine ⟨_, Presheaf.equalizerSieve_mem J ((PresheafOfModules.toPresheaf _).map η)
      (X := V) (r • P.map f p : P.obj V) (0 : P.obj V) ?_, fun W g hg ↦ ?_⟩
    · exact ((hη f r).symm.trans hr).trans (map_zero (η.app V).hom).symm
    · have h : (P.map g.op) (r • P.map f p) = P.map g.op 0 := hg
      refine (hp (f ≫ g.op)).1 ?_
      refine ((congrArg _ (PresheafOfModules.map_comp_apply P f g.op p)).trans
        (PresheafOfModules.map_smul P g.op r _).symm).trans ?_
      exact (h.trans (map_zero (P.map g.op).hom)).trans
        (zero_smul ((ringCatSheaf R).obj.obj (op W)) _).symm
  · refine ⟨_, Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map η) (U := V) y,
      fun W g ⟨t, ht⟩ ↦ ?_⟩
    obtain ⟨r, hr⟩ := (hp (f ≫ g.op)).2 t
    exact ⟨r, (hη _ r).trans ((congrArg (η.app (op W)) hr).trans ht)⟩

/-- **The tensor product of two frames is a frame** of the tensor product of the sheaves of
modules. -/
theorem IsFrame.tensorProductTmul {m : M.val.obj U} {n : N.val.obj U} (hm : IsFrame m)
    (hn : IsFrame n) : IsFrame (tensorProductTmul R U m n) := by
  rw [tensorProductTmul_def]
  refine IsFrame.map_iso (isFrame_sheafification_unit_app fun V f ↦ ?_)
    (tensorProductIso R M N).symm
  have h := TensorProduct.bijective_smul_tmul (isFrame_iff.1 hm f) (isFrame_iff.1 hn f)
  exact (congrArg (fun t ↦ Function.Bijective fun r : (ringCatSheaf R).obj.obj V ↦ r • t)
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul f m n)).mpr h

section Mul

open CategoryTheory.Sheaf

/-- The frame `m ⊗ n` of `M ⊗ N`, for sections `m`, `n` of the sheaves of frames. -/
private def frameTmul (m : (frameSheaf M).obj.obj U) (n : (frameSheaf N).obj.obj U) :
    (frameSheaf (tensorProduct R M N)).obj.obj U :=
  (frameSheafObjEquiv U).symm ⟨tensorProductTmul R U (frameSheafObjEquiv U m).val
    (frameSheafObjEquiv U n).val,
      (frameSheafObjEquiv U m).property.tensorProductTmul (frameSheafObjEquiv U n).property⟩

private lemma val_frameTmul (m : (frameSheaf M).obj.obj U) (n : (frameSheaf N).obj.obj U) :
    (frameSheafObjEquiv U (frameTmul m n)).val =
      tensorProductTmul R U (frameSheafObjEquiv U m).val (frameSheafObjEquiv U n).val := by
  rw [frameTmul, Equiv.apply_symm_apply]

private lemma map_frameTmul (f : U ⟶ V) (m : (frameSheaf M).obj.obj U)
    (n : (frameSheaf N).obj.obj U) :
    (frameSheaf (tensorProduct R M N)).obj.map f (frameTmul m n) =
      frameTmul ((frameSheaf M).obj.map f m) ((frameSheaf N).obj.map f n) :=
  (frameSheafObjEquiv V).injective <| Subtype.ext <| by
    rw [frameSheafObjEquiv_map, val_frameTmul, val_frameTmul, frameSheafObjEquiv_map,
      frameSheafObjEquiv_map]
    exact map_tensorProductTmul R f _ _

private lemma frameTmul_smul_left (u : (unitsGrpSheaf R).obj.obj U)
    (m : (frameSheaf M).obj.obj U) (n : (frameSheaf N).obj.obj U) :
    frameTmul (u • m) n = u • frameTmul m n :=
  (frameSheafObjEquiv U).injective <| Subtype.ext <| by
    rw [frameSheafObjEquiv_smul, val_frameTmul, val_frameTmul, frameSheafObjEquiv_smul,
      tensorProductTmul_smul_left]

private lemma frameTmul_smul_right (u : (unitsGrpSheaf R).obj.obj U)
    (m : (frameSheaf M).obj.obj U) (n : (frameSheaf N).obj.obj U) :
    frameTmul m (u • n) = u • frameTmul m n :=
  (frameSheafObjEquiv U).injective <| Subtype.ext <| by
    rw [frameSheafObjEquiv_smul, val_frameTmul, val_frameTmul, frameSheafObjEquiv_smul,
      tensorProductTmul_smul_right]

variable [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)]
  [IsInvertible M] [IsInvertible N] [IsInvertible (tensorProduct R M N)]

variable (M N) in
/-- The morphism of `Rˣ`-torsors from the contracted product of the torsors of frames of `M` and
`N` to the torsor of frames of `M ⊗ N`, `[m, n] ↦ m ⊗ n`. As every morphism of torsors, it is an
isomorphism. -/
def frameTorsorMul :
    (frameTorsor M).mul (frameTorsor N) ⟶ frameTorsor (tensorProduct R M N) :=
  Torsor.mulLift
    -- the sections of a product of sheaves of sets are pairs, restricted componentwise
    (ObjectProperty.homMk
      { app U := ↾fun x : (frameSheaf M).obj.obj U × (frameSheaf N).obj.obj U ↦ frameTmul x.1 x.2
        naturality U V f := by
          ext x
          exact (map_frameTmul f x.1 x.2).symm })
    (fun _ u m n ↦ frameTmul_smul_left u m n) (fun _ u m n ↦ frameTmul_smul_right u m n)

/-- The morphism `frameTorsorMul` sends the class `[m, n]` of two frames to the frame `m ⊗ n`. -/
@[simp]
lemma frameTorsorMul_hom_app_mulMk (m : (frameSheaf M).obj.obj U) (n : (frameSheaf N).obj.obj U) :
    (frameSheafObjEquiv U ((frameTorsorMul M N).hom.hom.app U
      (Torsor.mulMk (P := frameTorsor M) (Q := frameTorsor N) m n))).val =
        tensorProductTmul R U (frameSheafObjEquiv U m).val (frameSheafObjEquiv U n).val :=
  (congrArg (fun x ↦ (frameSheafObjEquiv U x).val) (Torsor.mulLift_hom_app_mulMk
    (P := frameTorsor M) (Q := frameTorsor N) _ _ _ m n)).trans (val_frameTmul m n)

end Mul

end SheafOfModules
