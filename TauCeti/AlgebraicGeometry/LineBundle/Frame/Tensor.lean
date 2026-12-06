/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Frame.Torsor
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Tensor

/-!
# Tensor products of frames

The tensor product of two frames is compatible with restriction and with the action
of the product of their units.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

noncomputable section

variable {X : Scheme.{u}} {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
  {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology}

/-- Tensor two local frames by applying the pullback tensor comparison and
the canonical identification of the tensor square of the structure sheaf. -/
def frameTensor (T : Over X)
    (p : (frameSheaf M hJ).obj.obj (op T)) (q : (frameSheaf N hJ).obj.obj (op T)) :
    (frameSheaf (M ⊗ N) hJ).obj.obj (op T) :=
  (frameSheafObjEquiv (M ⊗ N) T).symm
    ((pullback T.hom).mapIso (λ_ (𝟙_ X.Modules)).symm ≪≫
      asIso (δ (pullback T.hom) (𝟙_ X.Modules) (𝟙_ X.Modules)) ≪≫
      (frameSheafObjEquiv M T p ⊗ᵢ frameSheafObjEquiv N T q) ≪≫
      (asIso (δ (pullback T.hom) M N)).symm)

/-- The underlying morphism of the tensor frame is the tensor of the frame
morphisms, composed with the pullback comparisons and the inverse unitor. -/
@[simp]
theorem frameSheafObjEquiv_frameTensor (T : Over X)
    (p : (frameSheaf M hJ).obj.obj (op T)) (q : (frameSheaf N hJ).obj.obj (op T)) :
    (frameSheafObjEquiv (M ⊗ N) T (frameTensor T p q)).hom =
      (pullback T.hom).map (λ_ (𝟙_ X.Modules)).inv ≫
        δ (pullback T.hom) (𝟙_ X.Modules) (𝟙_ X.Modules) ≫
        ((frameSheafObjEquiv M T p).hom ⊗ₘ (frameSheafObjEquiv N T q).hom) ≫
        inv (δ (pullback T.hom) M N) := by
  simp only [frameTensor, Equiv.apply_symm_apply, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, tensorIso_hom, asIso_hom, asIso_inv]

/-- Restriction of the tensor of two frames tensors the restricted frames. -/
@[simp]
theorem frameTensor_map {T T' : Over X} (f : T ⟶ T')
    (p : (frameSheaf M hJ).obj.obj (op T')) (q : (frameSheaf N hJ).obj.obj (op T')) :
    (frameSheaf (M ⊗ N) hJ).obj.map f.op (frameTensor T' p q) =
      frameTensor T ((frameSheaf M hJ).obj.map f.op p) ((frameSheaf N hJ).obj.map f.op q) := by
  apply (frameSheafObjEquiv (M ⊗ N) T).injective
  apply Iso.ext
  rw [frameSheafObjEquiv_map_hom, frameSheafObjEquiv_frameTensor, frameSheafObjEquiv_frameTensor,
    frameSheafObjEquiv_map_hom, frameSheafObjEquiv_map_hom]
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := (𝟙_ X.Modules : X.Modules))
    (M₂ := (𝟙_ X.Modules ⊗ 𝟙_ X.Modules : X.Modules)) (M₃ := (M ⊗ N : X.Modules))
    (f₁ := T'.hom) (f₂ := T'.hom) (f₃ := T'.hom) _ _ f.left T.hom T.hom T.hom
    (Over.w f) (Over.w f) (Over.w f)).trans ?_
  have h := Pseudofunctor.pullHom_map (F := modulesPseudofunctor)
    ((λ_ (𝟙_ X.Modules)).inv) T'.hom f.left T.hom (Over.w f)
  rw [← tensorPullbackHom_def T'.hom]
  have hTensor := pullHom_tensorPullbackHom T'.hom
    (frameSheafObjEquiv M T' p).hom (frameSheafObjEquiv N T' q).hom f.left T.hom (Over.w f)
  exact (congrArg₂ (· ≫ ·) h hTensor).trans
    (congrArg ((pullback T.hom).map (λ_ (𝟙_ X.Modules)).inv ≫ ·)
      (tensorPullbackHom_def T.hom _ _))

/-- Tensoring frames on which two units act is the action of the product unit on
their tensor frame. -/
theorem frameTensor_smul (T : Over X) (r s : Γ(T.left, ⊤)ˣ)
    (p : (frameSheaf M hJ).obj.obj (op T)) (q : (frameSheaf N hJ).obj.obj (op T)) :
    frameTensor T (GmGrpObjEquiv (hJ := hJ) T r • p) (GmGrpObjEquiv (hJ := hJ) T s • q) =
      GmGrpObjEquiv (hJ := hJ) T (r * s) • frameTensor T p q := by
  apply (frameSheafObjEquiv (M ⊗ N) T).injective
  apply Iso.ext
  simp only [frameSheafObjEquiv_frameTensor, frameSheafObjEquiv_GmGrpObjEquiv_smul,
    Iso.trans_hom, asIso_hom]
  rw [← tensorHom_comp_tensorHom_assoc, pullback_unitTensor_smul_assoc, mul_inv_rev,
    Units.val_mul, mul_comm (↑s⁻¹ : Γ(T.left, ⊤)) (↑r⁻¹ : Γ(T.left, ⊤))]

end

end AlgebraicGeometry.Scheme.Modules
