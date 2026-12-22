/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct

/-!
# The frame torsor of a tensor product

Let `S` be a scheme and `J` a topology between the Zariski and the fpqc topology. The frame torsor
`Isom(𝒪_S, M)` of an invertible sheaf `M` is a torsor under `𝔾_m` on the big `J`-site of `S`
(`AlgebraicGeometry.Scheme.Modules.frameTorsor`), and taking its class is a bijection from the line
bundle classes of `S` to the torsor classes of `𝔾_m`
(`TauCeti.AlgebraicGeometry.LineBundleClass.frameTorsorClassEquiv`). This file shows that this
bijection is an isomorphism of monoids, from tensor product of line bundles to contracted product
of torsors (`TauCeti.AlgebraicGeometry.LineBundleClass.frameTorsorClassMulEquiv`).

Frames `φ : h^* 𝒪_S ≅ h^* M` and `ψ : h^* 𝒪_S ≅ h^* N` over an `S`-scheme `h : T ⟶ S` have a
tensor product `φ ⊗ ψ : h^* 𝒪_S ≅ h^* (𝒪_S ⊗ 𝒪_S) ≅ h^* 𝒪_S ⊗ h^* 𝒪_S ≅ h^* M ⊗ h^* N ≅ h^* (M ⊗ N)`
(`AlgebraicGeometry.Scheme.Modules.frameTensor`), formed with the strong monoidal structure of
pullback. It commutes with restriction, because the composition isomorphisms of pullback are
monoidal (`AlgebraicGeometry.Scheme.Modules.pullHom_δ_comp_tensorHom_comp_μ`). It is equivariant
in each variable: multiplying either factor of `h^* 𝒪_S ⊗ h^* 𝒪_S` by a unit is multiplying
`h^* 𝒪_S` by it, as `h^* 𝒪_S ≅ 𝒪_T`. So it descends to an isomorphism of `𝔾_m`-torsors from the
contracted product `Isom(𝒪_S, M) ∧ Isom(𝒪_S, N)` to `Isom(𝒪_S, M ⊗ N)`.

The contracted product needs the sheafification of presheaves of sets in `Type u` on the big
`J`-site, which is not automatic as the objects of `Scheme.{u}` live in `Type (u + 1)`; it is
provided for the Zariski, étale and fppf topologies by
`AlgebraicGeometry.Scheme.hasCofinalSmallCovers_etaleTopology` and its companions.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.frameTensor`: the tensor product of two frames, with its
  compatibility with restriction (`pullHom_frameTensor`) and with multiplication by global
  functions (`frameTensor_globalSectionsSmul_comp_left`,
  `frameTensor_globalSectionsSmul_comp_right`).
* `AlgebraicGeometry.Scheme.Modules.frameSheafTensor`: the tensor product of frames as a morphism
  of sheaves `Isom(𝒪_S, M) × Isom(𝒪_S, N) ⟶ Isom(𝒪_S, M ⊗ N)`.
* `AlgebraicGeometry.Scheme.Modules.frameTorsorMulIso`: the isomorphism of `𝔾_m`-torsors
  `Isom(𝒪_S, M) ∧ Isom(𝒪_S, N) ≅ Isom(𝒪_S, M ⊗ N)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.frameTorsorClass_mul`: the frame torsor class map
  is multiplicative.
* `TauCeti.AlgebraicGeometry.LineBundleClass.frameTorsorClassMulEquiv`: the isomorphism of monoids
  between the line bundle classes and the torsor classes of `𝔾_m`.

## References

* [Stacks Project, Theorem 59.24.1 (03P8)](https://stacks.math.columbia.edu/tag/03P8), the
  identification of `Pic(S)` with the group of `𝔾_m`-torsor classes, of which the compatibility of
  the frame torsor bijection with the group laws, on the big `J`-site of `S` for every topology
  `J` between the Zariski and the fpqc topology, is proved here.
* [Stacks Project, Section 21.4 (03AG)](https://stacks.math.columbia.edu/tag/03AG), torsors under
  a sheaf of groups.
-/

public section

open CategoryTheory Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent TauCeti.AlgebraicGeometry.SheafOfModules
open Functor.LaxMonoidal Functor.OplaxMonoidal

section Unitors

variable {X : Scheme.{u}} {P : X.Modules}

/-- On a module `P` isomorphic to `𝒪_X`, multiplying the factor `𝒪_X` of `𝒪_X ⊗ P` by a global
function is multiplying `P` by it, through the left unitor. The statement holds for every `P`, by
bilinearity of the tensor product, but the isomorphism `e` makes the proof purely formal. -/
private lemma leftUnitor_inv_comp_whiskerRight_globalSectionsSmul (e : P ≅ 𝟙_ X.Modules)
    (r : Γ(X, ⊤)) :
    (λ_ P).inv ≫ globalSectionsSmul (𝟙_ X.Modules) r ▷ P = globalSectionsSmul P r ≫ (λ_ P).inv := by
  have hP : (λ_ P).inv = e.hom ≫ (λ_ (𝟙_ X.Modules)).inv ≫ 𝟙_ X.Modules ◁ e.inv := by
    rw [leftUnitor_inv_naturality_assoc, ← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id,
      Category.comp_id]
  rw [hP, Category.assoc, Category.assoc, whisker_exchange, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
    globalSectionsSmul_naturality_assoc e.hom]

/-- On a module `P` isomorphic to `𝒪_X`, multiplying the factor `𝒪_X` of `P ⊗ 𝒪_X` by a global
function is multiplying `P` by it, through the right unitor. Like its left counterpart, it is
stated for `P ≅ 𝒪_X` only so that the proof is purely formal. -/
private lemma rightUnitor_inv_comp_whiskerLeft_globalSectionsSmul (e : P ≅ 𝟙_ X.Modules)
    (r : Γ(X, ⊤)) :
    (ρ_ P).inv ≫ P ◁ globalSectionsSmul (𝟙_ X.Modules) r = globalSectionsSmul P r ≫ (ρ_ P).inv := by
  have hP : (ρ_ P).inv = e.hom ≫ (ρ_ (𝟙_ X.Modules)).inv ≫ e.inv ▷ 𝟙_ X.Modules := by
    rw [rightUnitor_inv_naturality_assoc, ← comp_whiskerRight, e.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  rw [hP, Category.assoc, Category.assoc, ← whisker_exchange, ← unitors_inv_equal,
    ← leftUnitor_inv_naturality_assoc, unitors_inv_equal,
    globalSectionsSmul_naturality_assoc e.hom]

end Unitors

section Tensor

variable {S T : Scheme.{u}} (h : T ⟶ S) {M N : S.Modules}

/-- The tensor product of frames: morphisms `φ : h^* 𝒪_S ⟶ h^* M` and `ψ : h^* 𝒪_S ⟶ h^* N` give
the morphism `h^* 𝒪_S ≅ h^* (𝒪_S ⊗ 𝒪_S) ≅ h^* 𝒪_S ⊗ h^* 𝒪_S ⟶ h^* M ⊗ h^* N ≅ h^* (M ⊗ N)`,
through the strong monoidal structure of pullback. -/
noncomputable def frameTensor (φ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj M)
    (ψ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj N) :
    (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj (M ⊗ N) :=
  (pullback h).map (λ_ (𝟙_ S.Modules)).inv ≫ δ (pullback h) _ _ ≫ (φ ⊗ₘ ψ) ≫ μ (pullback h) M N

variable {h}

instance isIso_frameTensor (φ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj M)
    (ψ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj N) [IsIso φ] [IsIso ψ] :
    IsIso (frameTensor h φ ψ) := by
  rw [frameTensor]
  infer_instance

/-- Multiplying the first frame by a global function multiplies their tensor product by it. -/
lemma frameTensor_globalSectionsSmul_comp_left (r : Γ(T, ⊤))
    (φ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj M)
    (ψ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj N) :
    frameTensor h (globalSectionsSmul _ r ≫ φ) ψ = globalSectionsSmul _ r ≫ frameTensor h φ ψ := by
  have e : (pullback h).obj (𝟙_ S.Modules) ≅ 𝟙_ T.Modules := pullbackObjUnitIso h
  have key : (pullback h).map (λ_ (𝟙_ S.Modules)).inv ≫ δ (pullback h) _ _ ≫
      globalSectionsSmul _ r ▷ _ =
        globalSectionsSmul _ r ≫ (pullback h).map (λ_ (𝟙_ S.Modules)).inv ≫ δ (pullback h) _ _ := by
    simp only [Functor.Monoidal.map_leftUnitor_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
    rw [← comp_whiskerRight, ← globalSectionsSmul_naturality, comp_whiskerRight,
      reassoc_of% leftUnitor_inv_comp_whiskerRight_globalSectionsSmul e]
  rw [frameTensor, frameTensor, ← Category.id_comp ψ, ← tensorHom_comp_tensorHom, Category.id_comp,
    tensorHom_id, Category.assoc, reassoc_of% key]

/-- Multiplying the second frame by a global function multiplies their tensor product by it. -/
lemma frameTensor_globalSectionsSmul_comp_right (r : Γ(T, ⊤))
    (φ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj M)
    (ψ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj N) :
    frameTensor h φ (globalSectionsSmul _ r ≫ ψ) = globalSectionsSmul _ r ≫ frameTensor h φ ψ := by
  have e : (pullback h).obj (𝟙_ S.Modules) ≅ 𝟙_ T.Modules := pullbackObjUnitIso h
  have key : (pullback h).map (λ_ (𝟙_ S.Modules)).inv ≫ δ (pullback h) _ _ ≫
      _ ◁ globalSectionsSmul _ r =
        globalSectionsSmul _ r ≫ (pullback h).map (λ_ (𝟙_ S.Modules)).inv ≫ δ (pullback h) _ _ := by
    simp only [unitors_inv_equal, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [← whiskerLeft_comp, ← globalSectionsSmul_naturality, whiskerLeft_comp,
      reassoc_of% rightUnitor_inv_comp_whiskerLeft_globalSectionsSmul e]
  rw [frameTensor, frameTensor, ← Category.id_comp φ, ← tensorHom_comp_tensorHom, Category.id_comp,
    id_tensorHom, Category.assoc, reassoc_of% key]

/-- Restricting the tensor product of two frames along `g` gives the tensor product of their
restrictions. -/
lemma pullHom_frameTensor (φ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj M)
    (ψ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj N) {T' : Scheme.{u}} (g : T' ⟶ T)
    (gh : T' ⟶ S) (hgh : g ≫ h = gh) :
    pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules))
        (M₂ := (M ⊗ N : S.Modules)) (f₁ := h) (f₂ := h) (frameTensor h φ ψ) g gh gh hgh hgh =
      frameTensor gh
        (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
          (f₁ := h) (f₂ := h) φ g gh gh hgh hgh)
        (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := N)
          (f₁ := h) (f₂ := h) ψ g gh gh hgh hgh) :=
  (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules))
    (M₂ := (𝟙_ S.Modules ⊗ 𝟙_ S.Modules : S.Modules)) (M₃ := (M ⊗ N : S.Modules)) (f₁ := h)
    (f₂ := h) (f₃ := h) ((pullback h).map (λ_ (𝟙_ S.Modules)).inv) _ g gh gh gh hgh hgh hgh).trans
      (congrArg₂ (· ≫ ·)
        (Pseudofunctor.pullHom_map (F := modulesPseudofunctor) (λ_ (𝟙_ S.Modules)).inv h g gh hgh)
        (pullHom_δ_comp_tensorHom_comp_μ φ ψ g gh gh hgh hgh))

/-- Tensoring frames commutes with postcomposition by the pullbacks of module morphisms. -/
lemma frameTensor_comp_pullback_map (h : T ⟶ S)
    {M' N' : S.Modules} (φ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj M)
    (ψ : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj N)
    (f : M ⟶ M') (g : N ⟶ N') :
    frameTensor h (φ ≫ (pullback h).map f) (ψ ≫ (pullback h).map g) =
      frameTensor h φ ψ ≫ (pullback h).map (f ⊗ₘ g) := by
  simp only [frameTensor, ← tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural]

end Tensor

section Torsor

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {M N : S.Modules}
  [M.IsQuasicoherent] [N.IsQuasicoherent] {hJ : J ≤ fpqcTopology}

/-- The tensor product of frames commutes with restriction. -/
private lemma frameSheafTensor_naturality {T T' : Over S} (f : T ⟶ T')
    (e : (frameSheaf M hJ).obj.obj (op T')) (e' : (frameSheaf N hJ).obj.obj (op T')) :
    (frameSheafObjEquiv (M ⊗ N) T).symm (asIso (frameTensor T.hom
        (frameSheafObjEquiv M T ((frameSheaf M hJ).obj.map f.op e)).hom
        (frameSheafObjEquiv N T ((frameSheaf N hJ).obj.map f.op e')).hom)) =
      (frameSheaf (M ⊗ N) hJ).obj.map f.op ((frameSheafObjEquiv (M ⊗ N) T').symm
        (asIso (frameTensor T'.hom (frameSheafObjEquiv M T' e).hom
          (frameSheafObjEquiv N T' e').hom))) := by
  refine (frameSheafObjEquiv (M ⊗ N) T).injective (Iso.ext ?_)
  simp only [Equiv.apply_symm_apply, asIso_hom, frameSheafObjEquiv_map_hom]
  exact (pullHom_frameTensor _ _ f.left T.hom (Over.w f)).symm

variable (M N hJ) in
/-- The tensor product of frames, as a morphism of sheaves
`Isom(𝒪_S, M) × Isom(𝒪_S, N) ⟶ Isom(𝒪_S, M ⊗ N)` on the big site of `S`. -/
noncomputable def frameSheafTensor :
    frameSheaf M hJ ⊗ frameSheaf N hJ ⟶ frameSheaf (M ⊗ N) hJ :=
  ObjectProperty.homMk
    { app T := ↾fun x ↦ (frameSheafObjEquiv (M ⊗ N) T.unop).symm
        (asIso (frameTensor T.unop.hom (frameSheafObjEquiv M T.unop x.1).hom
          (frameSheafObjEquiv N T.unop x.2).hom))
      naturality T T' f := by
        ext x
        exact frameSheafTensor_naturality f.unop x.1 x.2 }

/-- The tensor product of frames sends a pair `(φ, ψ)` of frames to `φ ⊗ ψ`. Not `@[simp]`: the
domain of `frameSheafTensor` is a tensor product of sheaves, whose type `simp` unfolds with
`ObjectProperty.tensorObj_obj`, so its left-hand side is never in simp normal form. -/
lemma frameSheafObjEquiv_frameSheafTensor_hom_app (T : Over S)
    (x : (frameSheaf M hJ ⊗ frameSheaf N hJ).obj.obj (op T)) :
    frameSheafObjEquiv (M ⊗ N) T ((frameSheafTensor M N hJ).hom.app (op T) x) =
      asIso (frameTensor T.hom (frameSheafObjEquiv M T x.1).hom
        (frameSheafObjEquiv N T x.2).hom) :=
  Equiv.apply_symm_apply _ _

/-- The tensor product of frames is equivariant in the first frame. -/
lemma frameSheafTensor_hom_app_smul_left (T : (Over S)ᵒᵖ) (g : (GmGrp S J hJ).obj.obj T)
    (e : (frameSheaf M hJ).obj.obj T) (e' : (frameSheaf N hJ).obj.obj T) :
    (frameSheafTensor M N hJ).hom.app T (g • e, e') =
      g • (frameSheafTensor M N hJ).hom.app T (e, e') := by
  refine (frameSheafObjEquiv (M ⊗ N) T.unop).injective (Iso.ext ?_)
  rw [frameSheafObjEquiv_frameSheafTensor_hom_app, frameSheafObjEquiv_smul,
    frameSheafObjEquiv_smul, frameSheafObjEquiv_frameSheafTensor_hom_app]
  exact frameTensor_globalSectionsSmul_comp_left _ _ _

/-- The tensor product of frames is equivariant in the second frame. -/
lemma frameSheafTensor_hom_app_smul_right (T : (Over S)ᵒᵖ) (g : (GmGrp S J hJ).obj.obj T)
    (e : (frameSheaf M hJ).obj.obj T) (e' : (frameSheaf N hJ).obj.obj T) :
    (frameSheafTensor M N hJ).hom.app T (e, g • e') =
      g • (frameSheafTensor M N hJ).hom.app T (e, e') := by
  refine (frameSheafObjEquiv (M ⊗ N) T.unop).injective (Iso.ext ?_)
  rw [frameSheafObjEquiv_frameSheafTensor_hom_app, frameSheafObjEquiv_smul,
    frameSheafObjEquiv_smul, frameSheafObjEquiv_frameSheafTensor_hom_app]
  exact frameTensor_globalSectionsSmul_comp_right _ _ _

end Torsor

section Invertible

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)
  (hZ : zariskiTopology ≤ J) [HasWeakSheafify (J.over S) (Type u)]
  [(J.over S).WEqualsLocallyBijective (Type u)] (M N : S.Modules) [isInvertible S M]
  [isInvertible S N]

/-- **The frame torsor of a tensor product is the contracted product of the frame torsors.** For
invertible sheaves `M` and `N`, the tensor product of frames `[φ, ψ] ↦ φ ⊗ ψ` is an isomorphism
`Isom(𝒪_S, M) ∧ Isom(𝒪_S, N) ≅ Isom(𝒪_S, M ⊗ N)` of `𝔾_m`-torsors. -/
noncomputable def frameTorsorMulIso :
    (frameTorsor M hJ hZ).mul (frameTorsor N hJ hZ) ≅ frameTorsor (M ⊗ N) hJ hZ :=
  asIso (Sheaf.Torsor.mulLift (frameSheafTensor M N hJ)
    (fun T g e e' ↦ frameSheafTensor_hom_app_smul_left T g e e')
    (fun T g e e' ↦ frameSheafTensor_hom_app_smul_right T g e e'))

/-- The isomorphism `frameTorsorMulIso` sends the class `[φ, ψ]` to `φ ⊗ ψ`. -/
@[simp]
lemma frameTorsorMulIso_hom_hom_hom_app_mulMk (T : (Over S)ᵒᵖ)
    (e : (frameSheaf M hJ).obj.obj T) (e' : (frameSheaf N hJ).obj.obj T) :
    (frameTorsorMulIso hJ hZ M N).hom.hom.hom.app T (Sheaf.Torsor.mulMk e e') =
      (frameSheafTensor M N hJ).hom.app T (e, e') :=
  Sheaf.Torsor.mulLift_hom_app_mulMk (P := frameTorsor M hJ hZ) (Q := frameTorsor N hJ hZ) _ _ _
    e e'

end Invertible

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry Scheme Modules

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)
  (hZ : zariskiTopology ≤ J) [HasWeakSheafify (J.over S) (Type u)]
  [(J.over S).WEqualsLocallyBijective (Type u)]

/-- **The frame torsor class map is multiplicative**: the frame torsor of a tensor product of line
bundles is the contracted product of their frame torsors. -/
@[simp]
theorem frameTorsorClass_mul (x y : LineBundleClass S) :
    frameTorsorClass hJ hZ (x * y) = frameTorsorClass hJ hZ x * frameTorsorClass hJ hZ y := by
  obtain ⟨L, rfl⟩ := mk_surjective x
  obtain ⟨K, rfl⟩ := mk_surjective y
  rw [← mk_tensorProduct, frameTorsorClass_mk, frameTorsorClass_mk, frameTorsorClass_mk,
    Sheaf.NonabelianH1.mk_mul_mk, Sheaf.NonabelianH1.mk_eq_mk_iff]
  exact ⟨frameTorsorIsoOfIso hJ hZ (InvertibleSheaf.tensorProductObjIso L K) ≪≫
    (frameTorsorMulIso hJ hZ L.obj K.obj).symm⟩

/-- **Line bundle classes and `𝔾_m`-torsor classes are isomorphic monoids.** For a topology `J`
between the Zariski and the fpqc topology, `L ↦ [Isom(𝒪_S, L)]` is an isomorphism of monoids from
the line bundle classes of `S`, under tensor product, to the torsor classes of `𝔾_m` on the big
`J`-site of `S`, under contracted product. -/
noncomputable def frameTorsorClassMulEquiv :
    LineBundleClass S ≃* Sheaf.NonabelianH1 (GmGrp S J hJ) :=
  MulEquiv.mk' (frameTorsorClassEquiv hJ hZ) fun x y ↦ by
    simpa only [frameTorsorClassEquiv_apply] using frameTorsorClass_mul hJ hZ x y

@[simp]
lemma frameTorsorClassMulEquiv_apply (x : LineBundleClass S) :
    frameTorsorClassMulEquiv hJ hZ x = frameTorsorClass hJ hZ x :=
  frameTorsorClassEquiv_apply hJ hZ x

end TauCeti.AlgebraicGeometry.LineBundleClass
