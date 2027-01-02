/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Desc
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Tensor products and multiplication of ideal sheaves

For ideal sheaves `I` and `J` on a scheme `X`, products of local functions in `I` and `J` are
local functions in the product ideal sheaf `I * J`. This file packages that multiplication, first
on sections and then as a morphism `I ⊗ J ⟶ I * J` of `𝒪_X`-modules out of the tensor product.
It is the restriction of the multiplication `𝒪_X ⊗ 𝒪_X ≅ 𝒪_X` of the structure sheaf along the
inclusions of `I`, `J` and `I * J` into `𝒪_X`. No hypothesis is placed on `I` or `J`; when `J` is
the ideal sheaf of an effective Cartier divisor the multiplication is an isomorphism
(`Scheme.IdealSheafData.tensorProductSheafIso`).

For a finite locally free module sheaf `M`, a section of `M` lifting through `M ⊗ I` has its
corresponding dual functional's image ideal contained in `I`. If the support of `I` meets the
nonvanishing locus of that functional, the inclusion `M ⊗ I ⟶ M`
(`Scheme.IdealSheafData.tensorSheafι`) is not surjective on global sections.

## Main declarations

* `Scheme.IdealSheafData.mul_mem_sections_mul`: products of sections of `I` and `J` are sections
  of `I * J`, and `Scheme.IdealSheafData.sectionsMul` is the resulting multiplication map
  `Γ(I, U) × Γ(J, U) → Γ(I * J, U)`;
* `Scheme.IdealSheafData.tensorPresheafHom`: the multiplication `I ⊗ J ⟶ I * J` on the
  sectionwise tensor product of presheaves of modules;
* `Scheme.IdealSheafData.sheafMul`: the multiplication morphism `I ⊗ J ⟶ I * J` of
  `𝒪_X`-modules, characterized by `sheafMul_sheafι` as the restriction of the multiplication of
  `𝒪_X`, surjective on sections over affine opens
  (`Scheme.IdealSheafData.sheafMul_app_surjective`) and so an epimorphism
  (`Scheme.IdealSheafData.epi_sheafMul`); `tensorPresheafHom` is likewise locally surjective
  (`Scheme.IdealSheafData.isLocallySurjective_tensorPresheafHom`);
* `Scheme.IdealSheafData.sheafιUnit`: the inclusion `I ⟶ 𝒪_X` read as a morphism to the monoidal
  unit of `X.Modules`, with its transport rule `Scheme.IdealSheafData.eqToHom_sheafιUnit`;
* `Scheme.IdealSheafData.tensorSheafι`: the inclusion `E ⊗ I ⟶ E` of the tensor product of a
  sheaf of modules `E` with `I`;
* `Scheme.Modules.imageIdealSheaf_le_of_tensorLift`: a tensor lift places the functional's
  image ideal in the given ideal sheaf;
* `Scheme.Modules.not_surjective_app_tensorIdeal`: an ideal meeting the nonvanishing locus of
  a dual functional prevents surjectivity on global sections.

## References

* The construction of the multiplication map follows the Cartier divisor version
  `Scheme.CartierDivisor.tensorProductSheafIso` in
  `TauCeti/AlgebraicGeometry/CartierDivisor/TensorProduct.lean`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}}

/-- Products of sections of two ideal sheaves are sections of their product. -/
theorem mul_mem_sections_mul {I J : X.IdealSheafData} {U : X.Opens} {s t : Γ(X, U)}
    (hs : s ∈ I.sections U) (ht : t ∈ J.sections U) : s * t ∈ (I * J).sections U := by
  refine (I * J).mem_sections_of_forall_exists fun x hx ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  refine ⟨W, homOfLE hWU, hxW, ?_⟩
  have hsW := I.map_mem_sections (homOfLE hWU) hs
  have htW := J.map_mem_sections (homOfLE hWU) ht
  rw [I.sections_eq_ideal ⟨W, hW⟩] at hsW
  rw [J.sections_eq_ideal ⟨W, hW⟩] at htW
  rw [map_mul, (I * J).sections_eq_ideal ⟨W, hW⟩, ideal_mul]
  exact Ideal.mul_mem_mul hsW htW

variable (I J : X.IdealSheafData) (U : X.Opens)

/-- The product of the ideals of sections is contained in the sections of the product ideal
sheaf. -/
lemma sections_mul_sections_le : I.sections U * J.sections U ≤ (I * J).sections U :=
  Ideal.mul_le.mpr fun _ hs _ ht ↦ mul_mem_sections_mul hs ht

/-- Multiplication of local functions, as a map from sections of `I` and `J` to sections of
`I * J`. -/
def sectionsMul (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) : Γ((I * J).sheaf, U) :=
  (I * J).sectionMk _ (mul_mem_sections_mul (I.sheafι_app_mem U s) (J.sheafι_app_mem U t))

/-- `sectionsMul` multiplies the underlying local functions. -/
@[simp]
lemma sheafι_app_sectionsMul (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    Scheme.Modules.Hom.app (I * J).sheafι U (sectionsMul I J U s t) =
      HMul.hMul (α := Γ(X, U)) (β := Γ(X, U)) (Scheme.Modules.Hom.app I.sheafι U s)
        (Scheme.Modules.Hom.app J.sheafι U t) :=
  sheafι_app_sectionMk _ _ _

/-- On sections built from local functions `a` and `b`, `sectionsMul` is the product `a * b`. -/
@[simp]
lemma sectionsMul_sectionMk {a b : Γ(X, U)} (ha : a ∈ I.sections U) (hb : b ∈ J.sections U) :
    sectionsMul I J U (I.sectionMk a ha) (J.sectionMk b hb) =
      (I * J).sectionMk (a * b) (mul_mem_sections_mul ha hb) :=
  (I * J).sheafι_app_injective U <| by
    simp only [sectionsMul, sheafι_app_sectionMk]
    -- The two products agree up to the identification of the sections of `𝒪_X` over `U`, as a
    -- module over itself, with the ring `Γ(X, U)`.
    rfl

variable {I J U}

/-- `sectionsMul` is additive in its first argument. -/
@[simp]
lemma sectionsMul_add_left (s s' : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J U (s + s') t = sectionsMul I J U s t + sectionsMul I J U s' t :=
  (I * J).sheafι_app_injective U <| by
    simp only [sectionsMul, map_add, sheafι_app_sectionMk]
    exact add_mul (R := Γ(X, U)) _ _ _

/-- `sectionsMul` is additive in its second argument. -/
@[simp]
lemma sectionsMul_add_right (s : Γ(I.sheaf, U)) (t t' : Γ(J.sheaf, U)) :
    sectionsMul I J U s (t + t') = sectionsMul I J U s t + sectionsMul I J U s t' :=
  (I * J).sheafι_app_injective U <| by
    simp only [sectionsMul, map_add, sheafι_app_sectionMk]
    exact mul_add (R := Γ(X, U)) _ _ _

/-- `sectionsMul` is `Γ(X, U)`-linear in its first argument. -/
@[simp]
lemma sectionsMul_smul_left (r : Γ(X, U)) (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J U (r • s) t = r • sectionsMul I J U s t :=
  (I * J).sheafι_app_injective U <| by
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul (I * J).sheafι r _).symm
    simp only [sectionsMul, sheafι_app_sectionMk]
    refine (congrArg (fun x : Γ(X, U) ↦ x * _)
      (Scheme.Modules.Hom.app_smul I.sheafι r s)).trans ?_
    exact mul_assoc (G := Γ(X, U)) _ _ _

/-- `sectionsMul` is `Γ(X, U)`-linear in its second argument. -/
@[simp]
lemma sectionsMul_smul_right (r : Γ(X, U)) (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J U s (r • t) = r • sectionsMul I J U s t :=
  (I * J).sheafι_app_injective U <| by
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul (I * J).sheafι r _).symm
    simp only [sectionsMul, sheafι_app_sectionMk]
    refine (congrArg (fun x : Γ(X, U) ↦ _ * x)
      (Scheme.Modules.Hom.app_smul J.sheafι r t)).trans ?_
    exact mul_left_comm (G := Γ(X, U)) _ _ _

/-- Restriction commutes with multiplication of sections. -/
@[simp]
lemma sectionsMul_map {V : X.Opens} (i : V ⟶ U) (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    sectionsMul I J V (I.sheaf.presheaf.map i.op s) (J.sheaf.presheaf.map i.op t) =
      (I * J).sheaf.presheaf.map i.op (sectionsMul I J U s t) :=
  (I * J).sheafι_app_injective V <| by
    simp only [sectionsMul, sheafι_app_sectionMk, sheafι_app_map]
    exact (map_mul (X.presheaf.map i.op).hom _ _).symm

variable (I J U)

/-- The multiplication morphism of presheaves of modules `I ⊗ J ⟶ I * J`. -/
def tensorPresheafHom :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.sheaf.obj) I.sheaf.val
      J.sheaf.val ⟶ (I * J).sheaf.val where
  app U := ModuleCat.MonoidalCategory.tensorLift (fun s t ↦ sectionsMul I J U.unop s t)
    sectionsMul_add_left sectionsMul_smul_left sectionsMul_add_right sectionsMul_smul_right
  naturality f := ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ sectionsMul_map f.unop s t

/-- On a pure tensor of sections over `U`, `tensorPresheafHom` is `sectionsMul`. -/
lemma tensorPresheafHom_app_tmul (s : Γ(I.sheaf, U)) (t : Γ(J.sheaf, U)) :
    (tensorPresheafHom I J).app (op U) (s ⊗ₜ t) = sectionsMul I J U s t :=
  (rfl)

/-- Over an affine open `V`, multiplication `I ⊗ J ⟶ I * J` is surjective on sections: the sections
of `I * J` form the ideal `I(V) J(V)`, the range of multiplication `I(V) ⊗ J(V) ⟶ Γ(X, V)`. -/
private lemma tensorPresheafHom_app_surjective {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Surjective ((tensorPresheafHom I J).app (op V)) := by
  -- The inclusion `K ⟶ 𝒪_X` identifies the sections of `K` over `V` with the ideal `K(V)`.
  let ι (K : X.IdealSheafData) : Γ(K.sheaf, V) →ₗ[Γ(X, V)] Γ(X, V) := K.sheafι.appₗ V
  have hι (K : X.IdealSheafData) : ⇑(ι K) = ⇑(K.sheafι.app V) := Modules.Hom.coe_appₗ _ _
  let e (K : X.IdealSheafData) : Γ(K.sheaf, V) ≃ₗ[Γ(X, V)] K.ideal ⟨V, hV⟩ :=
    (K.sheafSectionsEquiv V).trans (LinearEquiv.ofEq _ _ (K.sections_eq_ideal ⟨V, hV⟩))
  have he (K : X.IdealSheafData) (s : Γ(K.sheaf, V)) :
      (e K s : Γ(X, V)) = Scheme.Modules.Hom.app K.sheafι V s :=
    (LinearEquiv.coe_ofEq_apply (K.sections_eq_ideal ⟨V, hV⟩) (K.sheafSectionsEquiv V s)).trans
      (coe_sheafSectionsEquiv_apply K V s)
  -- Under these identifications, multiplication of sections is `Submodule.mulMap`.
  have h : ι (I * J) ∘ₗ ((tensorPresheafHom I J).app (op V)).hom =
      Submodule.mulMap _ _ ∘ₗ (TensorProduct.congr (e I) (e J)).toLinearMap :=
    TensorProduct.ext' fun s t ↦ (congrFun (hι (I * J)) _).trans <|
      (sheafι_app_sectionsMul I J V s t).trans (congrArg₂ (· * ·) (he I s).symm (he J t).symm)
  intro z
  have hz := (I * J).sheafι_app_mem V z
  rw [(I * J).sections_eq_ideal ⟨V, hV⟩, ideal_mul, Pi.mul_apply, ← Submodule.mulMap_range] at hz
  obtain ⟨w, hw⟩ := hz
  refine ⟨(TensorProduct.congr (e I) (e J)).symm w, (I * J).sheafι_app_injective V ?_⟩
  rw [← hw, ← hι (I * J)]
  exact (LinearMap.congr_fun h _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _))

/-- **Multiplication of ideal sheaves is locally surjective**, being surjective on sections over
affine opens. -/
lemma isLocallySurjective_tensorPresheafHom :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (tensorPresheafHom I J)) where
  imageSieve_mem {U} z x hx := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    obtain ⟨w, hw⟩ := tensorPresheafHom_app_surjective I J hV
      ((I * J).sheaf.presheaf.map (homOfLE hVU).op z)
    exact ⟨V, homOfLE hVU, ⟨w, hw⟩, hxV⟩

section SheafMul

open MonoidalCategory

/-- The sectionwise monoidal structure on presheaves of modules over the ring sheaf of `X`.
Instance search does not find it, nor the two instances below, as it cannot unify the topological
sheaf `X.sheaf` with a sheaf on a site; they are supplied here. -/
local instance : MonoidalCategory
    (_root_.PresheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj) :=
  TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf X.sheaf

/-- The monoidal structure on sheaves of modules over the ring sheaf of `X`, as on `X.Modules`. -/
local instance : MonoidalCategory
    (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
  TauCeti.SheafOfModules.monoidalCategory X.sheaf

/-- The inclusion of sheaves of modules into presheaves of modules is lax monoidal. -/
local instance :
    (SheafOfModules.forget.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).LaxMonoidal :=
  TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf

/-- On presheaves, multiplication of local functions `I ⊗ J ⟶ I * J` followed by the inclusion
into `𝒪_X` is the inclusion `I ⊗ J ⟶ 𝒪_X ⊗ 𝒪_X` followed by the multiplication of `𝒪_X`. -/
private lemma tensorPresheafHom_comp_sheafι :
    tensorPresheafHom I J ≫ (I * J).sheafι.val =
      (I.sheafι.val ⊗ₘ J.sheafι.val) ≫
        (λ_ (𝟙_ (_root_.PresheafOfModules.{u}
          (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj))).hom := by
  ext1 U
  refine ModuleCat.MonoidalCategory.tensor_ext fun s t ↦ ?_
  -- Both sides are the product of the two local functions: on the left by
  -- `sheafι_app_sectionMk`, on the right because the left unitor of `𝒪_X(U)` is its
  -- multiplication.
  exact (sheafι_app_sectionMk _ _ _).trans rfl

/-- Multiplication of local functions `I ⊗ J ⟶ I * J`, as a morphism of `𝒪_X`-modules out of the
tensor product. It is the restriction of the multiplication of `𝒪_X` (`sheafMul_sheafι`). -/
def sheafMul : I.sheaf ⊗ J.sheaf ⟶ (I * J).sheaf :=
  TauCeti.SheafOfModules.tensorDesc (R := X.sheaf) (tensorPresheafHom I J)

/-- Multiplication `I ⊗ J ⟶ I * J`, followed by the inclusion `I * J ⟶ 𝒪_X`, is the inclusion
`I ⊗ J ⟶ 𝒪_X ⊗ 𝒪_X` followed by the multiplication `𝒪_X ⊗ 𝒪_X ≅ 𝒪_X`. As the inclusion is a
monomorphism, this characterizes `sheafMul`. -/
@[reassoc]
theorem sheafMul_sheafι :
    sheafMul I J ≫ (I * J).sheafι = (I.sheafι ⊗ₘ J.sheafι) ≫ (λ_ (𝟙_ X.Modules)).hom := by
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) ?_
  -- The composites are taken in `X.Modules` and in the category of sheaves of modules over
  -- `ringCatSheaf X.sheaf`, which agree only up to unfolding, so they are rewritten with `erw`.
  erw [Functor.map_comp, TauCeti.SheafOfModules.forget_μ_comp_tensorDesc_val_assoc
    (R := X.sheaf) (tensorPresheafHom I J), Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_assoc]
  -- The inclusion of sheaves of modules has identity unit map, so its left unitality reads
  -- `μ ≫ forget.map λ = λ` on `𝒪_X`.
  have h := Functor.LaxMonoidal.left_unitality
    (F := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) (𝟙_ _)
  have hε : Functor.LaxMonoidal.ε
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) = 𝟙 _ :=
    TauCeti.SheafOfModules.forget_ε X.sheaf
  rw [hε] at h
  erw [id_whiskerRight, Category.id_comp] at h
  erw [← h]
  exact tensorPresheafHom_comp_sheafι I J

/-- **Multiplication of ideal sheaves is surjective on affine sections.** Over an affine open `V`,
every section of `I * J` is the image under `sheafMul` of a section of `I ⊗ J`: the sections of
`I * J` form the ideal `I(V) J(V)`, whose elements are sums of products. -/
theorem sheafMul_app_surjective {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Surjective (Scheme.Modules.Hom.app (sheafMul I J) V) := fun z ↦ by
  obtain ⟨w, rfl⟩ := tensorPresheafHom_app_surjective I J hV z
  -- On sections, `sheafMul` after the comparison of tensor products is `tensorPresheafHom`.
  exact ⟨_, TauCeti.SheafOfModules.tensorDesc_val_app_forget_μ_app (R := X.sheaf)
    (tensorPresheafHom I J) (op V) w⟩

/-- **Multiplication of ideal sheaves is an epimorphism.** Multiplication of local functions
`I ⊗ J ⟶ I * J` is an epimorphism of `𝒪_X`-modules, for all ideal sheaves `I` and `J`, as it is
surjective on sections over affine opens. -/
theorem epi_sheafMul : Epi (sheafMul I J) :=
  Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun _ ↦ sheafMul_app_surjective I J

end SheafMul

section SheafιUnit

open MonoidalCategory

/-- The inclusion `I ⟶ 𝒪_X`, read as a morphism to the monoidal unit of `X.Modules`, so that
composites with morphisms out of tensor products are formed in a single category. -/
def sheafιUnit (J : X.IdealSheafData) : J.sheaf ⟶ 𝟙_ X.Modules :=
  J.sheafι

/-- The inclusion `J ⟶ 𝒪_X`, read as a morphism to the monoidal unit, is `sheafι`. -/
theorem sheafιUnit_def (J : X.IdealSheafData) : J.sheafιUnit = J.sheafι :=
  (rfl)

/-- The inclusion `J ⟶ 𝒪_X`, read as a morphism to the monoidal unit, is a monomorphism. -/
instance mono_sheafιUnit (J : X.IdealSheafData) : Mono J.sheafιUnit :=
  inferInstanceAs (Mono J.sheafι)

/-- Transport along an equality of ideal sheaves commutes with the inclusions into `𝒪_X`. -/
@[reassoc]
lemma eqToHom_sheafιUnit {J K : X.IdealSheafData} (h : J = K) :
    eqToHom (congrArg sheaf h) ≫ K.sheafιUnit = J.sheafιUnit := by
  subst h
  exact Category.id_comp _

/-- The inclusion of a smaller ideal into the monoidal unit factors through the larger ideal. -/
@[reassoc (attr := simp)]
lemma sheafHomOfLE_sheafιUnit (I : X.IdealSheafData) {J : X.IdealSheafData} (h : I ≤ J) :
    I.sheafHomOfLE h ≫ J.sheafιUnit = I.sheafιUnit := by
  rw [sheafιUnit_def, sheafιUnit_def, sheafHomOfLE_sheafι]

/-- Multiplication of ideals followed by inclusion into the monoidal unit is multiplication
of the two inclusions. -/
@[reassoc]
lemma sheafMul_sheafιUnit (I J : X.IdealSheafData) :
    sheafMul I J ≫ (I * J).sheafιUnit =
      (I.sheafιUnit ⊗ₘ J.sheafιUnit) ≫ (λ_ (𝟙_ X.Modules)).hom := by
  rw [sheafιUnit_def, sheafιUnit_def, sheafιUnit_def]
  exact sheafMul_sheafι I J

/-- The inclusion `E ⊗ I ⟶ E ⊗ 𝒪_X ≅ E` of the tensor product of a sheaf of modules `E` with the
ideal sheaf `I`. -/
def tensorSheafι (I : X.IdealSheafData) (E : X.Modules) : E ⊗ I.sheaf ⟶ E :=
  E ◁ I.sheafι ≫ (ρ_ E).hom

/-- The inclusion `E ⊗ I ⟶ E` is `E ◁ I.sheafι` followed by the right unitor. -/
theorem tensorSheafι_def (I : X.IdealSheafData) (E : X.Modules) :
    I.tensorSheafι E = E ◁ I.sheafι ≫ (ρ_ E).hom :=
  (rfl)

/-- The inclusion `E ⊗ I ⟶ E` in terms of `sheafιUnit`. The composite is formed in `X.Modules`, so
the lemmas on monoidal categories apply to it. -/
theorem tensorSheafι_eq_whiskerLeft_sheafιUnit (I : X.IdealSheafData) (E : X.Modules) :
    I.tensorSheafι E = E ◁ I.sheafιUnit ≫ (ρ_ E).hom :=
  (rfl)

/-- The inclusion `E ⊗ I ⟶ E` is natural in the sheaf of modules `E`. -/
@[reassoc (attr := simp)]
theorem tensorSheafι_naturality (I : X.IdealSheafData) {E F : X.Modules} (f : E ⟶ F) :
    f ▷ I.sheaf ≫ I.tensorSheafι F = I.tensorSheafι E ≫ f := by
  rw [tensorSheafι_eq_whiskerLeft_sheafιUnit, tensorSheafι_eq_whiskerLeft_sheafιUnit,
    Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc]

/-- Tensoring the inclusion of an ideal with the monoidal unit gives the inclusion
after the left unitor. -/
lemma tensorSheafι_tensorUnit (I : X.IdealSheafData) :
    I.tensorSheafι (𝟙_ X.Modules) = (λ_ I.sheaf).hom ≫ I.sheafιUnit := by
  rw [tensorSheafι_eq_whiskerLeft_sheafιUnit, ← unitors_equal, leftUnitor_naturality]

/-- The inclusion `(L ⊗ E) ⊗ I ⟶ L ⊗ E` is obtained from `E ⊗ I ⟶ E` by tensoring with `L`. -/
theorem tensorSheafι_tensor (I : X.IdealSheafData) (L E : X.Modules) :
    I.tensorSheafι (L ⊗ E) = (α_ L E I.sheaf).hom ≫ L ◁ I.tensorSheafι E := by
  simp [tensorSheafι_eq_whiskerLeft_sheafιUnit]

/-- The inclusion `E ⊗ (I * J) ⟶ E`, on the image of `E ⊗ I ⊗ J`, is the composite of the inclusions
`(E ⊗ I) ⊗ J ⟶ E ⊗ I` and `E ⊗ I ⟶ E`. -/
@[reassoc]
theorem whiskerLeft_sheafMul_tensorSheafι (I J : X.IdealSheafData) (E : X.Modules) :
    E ◁ sheafMul I J ≫ (I * J).tensorSheafι E =
      (α_ E I.sheaf J.sheaf).inv ≫ J.tensorSheafι (E ⊗ I.sheaf) ≫ I.tensorSheafι E := by
  simp only [tensorSheafι_eq_whiskerLeft_sheafιUnit, ← whiskerLeft_comp_assoc,
    sheafMul_sheafιUnit, tensorHom_def', unitors_equal, Category.assoc, rightUnitor_naturality]
  simp

/-- If the multiplication `N ⊗ I ⟶ N` is zero, so is `(M ⊗ N) ⊗ I ⟶ M ⊗ N`. -/
theorem tensorSheafι_tensor_eq_zero_right (I : X.IdealSheafData) (M : X.Modules) {N : X.Modules}
    (h : I.tensorSheafι N = 0) : I.tensorSheafι (M ⊗ N) = 0 := by
  rw [tensorSheafι_tensor, h, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- If the multiplication `M ⊗ I ⟶ M` is zero, so is `(M ⊗ N) ⊗ I ⟶ M ⊗ N`. -/
theorem tensorSheafι_tensor_eq_zero_left (I : X.IdealSheafData) {M : X.Modules}
    (h : I.tensorSheafι M = 0)
    (N : X.Modules) : I.tensorSheafι (M ⊗ N) = 0 := by
  rw [← cancel_mono (β_ M N).hom, ← tensorSheafι_naturality,
    tensorSheafι_tensor_eq_zero_right I N h, Limits.comp_zero, Limits.zero_comp]

end SheafιUnit

end

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

open MonoidalCategory MonoidalClosed TauCeti

noncomputable section

variable {X : Scheme.{u}}

/-- If the section corresponding to a functional lifts through tensoring with an ideal sheaf,
the image ideal of the functional is contained in that ideal sheaf. -/
theorem imageIdealSheaf_le_of_tensorLift (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType]
    (I : X.IdealSheafData)
    (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules)
    (t : 𝟙_ X.Modules ⟶ M ⊗ I.sheaf)
    (ht : t ≫ I.tensorSheafι M = dualHomUnitEquiv M φ) :
    φ.imageIdealSheaf ≤ I := by
  let D := (ihom M).obj (𝟙_ X.Modules)
  let : ExactPairing D M := exactPairingOfIsIsoDualTensorIhom
  let i : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι
  let ψ : D ⟶ I.sheaf := (λ_ D).inv ≫
    (tensorRightHomEquiv (𝟙_ X.Modules) D M I.sheaf).symm (t ≫ (β_ M I.sheaf).hom)
  have hφ : tensorRightHomEquiv (𝟙_ X.Modules) D M (𝟙_ X.Modules) ((λ_ D).hom ≫ φ) =
      dualHomUnitEquiv M φ ≫ (λ_ M).inv := by
    rw [dualHomUnitEquiv_apply, ← exactPairingOfIsIsoDualTensorIhom_coevaluation]
    dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
    simp only [comp_whiskerRight]
    monoidal
  have hψ : ψ ≫ i = φ := by
    apply (cancel_epi (λ_ D).hom).mp
    apply (tensorRightHomEquiv (𝟙_ X.Modules) D M (𝟙_ X.Modules)).injective
    dsimp only [ψ]
    rw [← Category.assoc, Iso.hom_inv_id_assoc, tensorRightHomEquiv_naturality,
      Equiv.apply_symm_apply, Category.assoc,
      ← BraidedCategory.braiding_naturality_right, hφ, ← ht]
    simp only [braiding_tensorUnit_right, Category.assoc]
    rfl
  exact φ.imageIdealSheaf_le_of_factor I ψ hψ

/-- Tensoring with an ideal sheaf does not surject onto global sections of a finite locally
free sheaf when the ideal support meets the nonvanishing locus of a dual functional. -/
theorem not_surjective_app_tensorIdeal (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType]
    (I : X.IdealSheafData) (φ : (ihom M).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules)
    (x : X) (hxI : x ∈ I.support) (hxφ : x ∉ φ.imageIdealSheaf.support) :
    ¬Function.Surjective ((I.tensorSheafι M).app ⊤) := by
  intro hsurj
  obtain ⟨t, ht⟩ := exists_unitHom_comp_eq_of_surjective_app_top hsurj (dualHomUnitEquiv M φ)
  exact hxφ (IdealSheafData.support_antitone
    (imageIdealSheaf_le_of_tensorLift M I φ t ht) hxI)

end

end AlgebraicGeometry.Scheme.Modules
