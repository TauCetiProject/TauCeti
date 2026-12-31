/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Frame.Torsor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct

/-!
# The torsor of frames of a tensor product

Let `R` be a sheaf of commutative rings on a site, and `M`, `N` invertible sheaves of `R`-modules.
If `m`, `n` are frames of `M`, `N` over `U`, then `m ⊗ n` is a frame of `M ⊗ N`
(`SheafOfModules.IsFrame.tensorProductTmul`). The map `(m, n) ↦ m ⊗ n` is equivariant in both
variables for the units of `R`, so it induces an isomorphism from the contracted product of the
torsors of frames of `M` and `N` to the torsor of frames of `M ⊗ N`.

## Main declarations

* `SheafOfModules.frameTorsorMul`: the morphism of torsors from the contracted product of the
  torsors of frames of `M` and `N` to the torsor of frames of `M ⊗ N`.

## References

* [The Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E).
* The morphism from the contracted product follows that for line bundles on a scheme in
  `TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor`, where the units act on frames by the
  inverse of scalar multiplication.
-/

public section

open CategoryTheory Opposite TauCeti.SheafOfModules MonoidalCategory

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} (ringCatSheaf R)} {U V : Cᵒᵖ}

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
    simp only [frameSheafObjEquiv_map, val_frameTmul]
    exact map_tensorProductTmul R f _ _

private lemma frameTmul_smul_left (u : (unitsGrpSheaf R).obj.obj U)
    (m : (frameSheaf M).obj.obj U) (n : (frameSheaf N).obj.obj U) :
    frameTmul (u • m) n = u • frameTmul m n :=
  (frameSheafObjEquiv U).injective <| Subtype.ext <| by
    simp only [frameSheafObjEquiv_smul, val_frameTmul, tensorProductTmul_smul_left]

private lemma frameTmul_smul_right (u : (unitsGrpSheaf R).obj.obj U)
    (m : (frameSheaf M).obj.obj U) (n : (frameSheaf N).obj.obj U) :
    frameTmul m (u • n) = u • frameTmul m n :=
  (frameSheafObjEquiv U).injective <| Subtype.ext <| by
    simp only [frameSheafObjEquiv_smul, val_frameTmul, tensorProductTmul_smul_right]

variable [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)]
  [IsInvertible M] [IsInvertible N]

variable (M N) in
/-- The morphism of `Rˣ`-torsors from the contracted product of the torsors of frames of `M` and
`N` to the torsor of frames of `M ⊗ N`, `[m, n] ↦ m ⊗ n`. As every morphism of torsors, it is an
isomorphism. -/
def frameTorsorMul :
    haveI : IsInvertible (tensorProduct R M N) := .tensorProduct
    (frameTorsor M).mul (frameTorsor N) ⟶ frameTorsor (tensorProduct R M N) :=
  haveI : IsInvertible (tensorProduct R M N) := .tensorProduct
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

end SheafOfModules
