/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Limits.Shapes.NormalMono.Basic

/-!
# Additional limit and colimit lemmas for subobjects

Lemmas relating `Subobject` to kernels, cokernels, images, products, and coproducts. If `P` is a
detecting family, every subobject is the least upper bound of the images of the morphisms from
objects satisfying `P` which factor through it
(`CategoryTheory.Subobject.isLUB_imageSubobject_of_isDetecting`).
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- Equal morphisms have equal images, whatever the `HasImage` instances. -/
theorem imageSubobject_congr {X Y : C} {f g : X ⟶ Y} [HasImage f] [HasImage g] (h : f = g) :
    imageSubobject f = imageSubobject g := by
  subst h
  rfl

/-- The kernel subobject of `f` is `⊤` if and only if `f = 0`. -/
@[simp]
theorem kernelSubobject_eq_top_iff [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) [HasKernel f] :
    kernelSubobject f = ⊤ ↔ f = 0 :=
  ⟨fun h ↦ by
    have : IsIso (kernelSubobject f).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr h
    rw [← cancel_epi (kernelSubobject f).arrow]
    simp,
   fun h ↦ h ▸ kernelSubobject_zero⟩

/-- The image subobject of `f` is `⊥` if and only if `f = 0`. -/
@[simp]
theorem imageSubobject_eq_bot_iff [HasZeroMorphisms C] [HasZeroObject C] {X Y : C} (f : X ⟶ Y)
    [HasImage f] : imageSubobject f = ⊥ ↔ f = 0 :=
  ⟨fun h ↦ by
    have harrow : (imageSubobject f).arrow = 0 := by rw [h, Subobject.bot_arrow]
    rw [← imageSubobject_arrow_comp f, harrow, comp_zero],
   fun h ↦ h ▸ imageSubobject_zero⟩

/-- For a normal monomorphism `f`, the kernel subobject of `cokernel.π f` is `mk f`. -/
@[simp]
theorem kernelSubobject_cokernel_π [HasZeroMorphisms C] {X Y : C}
    (f : X ⟶ Y) [NormalMono f] [HasCokernel f] [HasKernel (cokernel.π f)] :
    kernelSubobject (cokernel.π f) = Subobject.mk f := by
  refine le_antisymm ?_ (le_kernelSubobject _ _ (by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk f, Category.assoc, cokernel.condition, comp_zero]))
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (NormalMono.isLimitKernelForkCokernelπ f)
    (kernelSubobject (cokernel.π f)).arrow (kernelSubobject_arrow_comp _)
  exact Subobject.le_mk_of_comm l hl

/-- In a normal-mono category, the kernel subobject of `cokernel.π f` for a mono `f` is `mk f`. -/
@[simp]
theorem kernelSubobject_cokernel_π_of_isNormalMonoCategory [HasZeroMorphisms C]
    [IsNormalMonoCategory C] {X Y : C} (f : X ⟶ Y) [Mono f] [HasCokernel f]
    [HasKernel (cokernel.π f)] :
    kernelSubobject (cokernel.π f) = Subobject.mk f :=
  let := normalMonoOfMono f
  kernelSubobject_cokernel_π f

/-- An image subobject `imageSubobject f` lies below `S` if and only if `f` factors through `S`. -/
theorem imageSubobject_le_iff_factors {X Y : C} (f : X ⟶ Y) [HasImage f] (S : Subobject Y) :
    imageSubobject f ≤ S ↔ S.Factors f :=
  ⟨fun h ↦ Subobject.factors_of_le f h (by simpa using imageSubobject_factors_comp_self f (𝟙 _)),
   fun h ↦ imageSubobject_le f (S.factorThru f h) (Subobject.factorThru_arrow _ _ _)⟩

end CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C]

/-- If `(Subobject.exists f).obj S ≤ T`, then `S.arrow ≫ f` factors through `T`. -/
theorem factors_of_exists_le [HasImages C] {X Y : C} {f : X ⟶ Y}
    {S : Subobject X} {T : Subobject Y} (h : (Subobject.exists f).obj S ≤ T) :
    T.Factors (S.arrow ≫ f) :=
  factors_of_le _ h ((Subobject.imageFactorisation f S).F.fac ▸
    factors_comp_arrow (Subobject.imageFactorisation f S).F.e)

/-- If `S.arrow ≫ f` factors through `T`, then `(Subobject.exists f).obj S ≤ T`. -/
theorem exists_le_of_factors [HasImages C] {X Y : C} {f : X ⟶ Y}
    {S : Subobject X} {T : Subobject Y} (h : T.Factors (S.arrow ≫ f)) :
    (Subobject.exists f).obj S ≤ T :=
  exists_le_of_comm f (T.factorThru _ h) (factorThru_arrow _ _ _)

/-- If `f ≫ g` is a monomorphism, then the subobject `Subobject.mk f` meets the kernel of `g`
trivially. -/
theorem disjoint_mk_kernelSubobject [HasZeroMorphisms C] [HasZeroObject C] [HasPullbacks C]
    {X Y Z : C} (f : Y ⟶ X) [Mono f] (g : X ⟶ Z) [HasKernel g] [Mono (f ≫ g)] :
    Disjoint (Subobject.mk f) (kernelSubobject g) := by
  rw [disjoint_iff]
  set T := Subobject.mk f ⊓ kernelSubobject g
  let a := Subobject.ofLE T (Subobject.mk f) _root_.inf_le_left ≫
    (Subobject.underlyingIso f).hom
  have ha : T.arrow = a ≫ f := by
    simp only [a, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]
  have hzero : a ≫ (f ≫ g) = 0 := by
    rw [← Category.assoc, ← ha, ← ofLE_arrow (_root_.inf_le_right : T ≤ kernelSubobject g),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  rw [← Subobject.mk_arrow T, Subobject.mk_eq_bot_iff_zero, ha, zero_of_comp_mono _ hzero,
    zero_comp]

/-- When every `(S i).arrow` is a normal monomorphism having a cokernel, the kernel subobject of
`A ⟶ ∏ᵢ cokernel (S i).arrow` is the greatest lower bound of `S : ι → Subobject A`. -/
theorem isGLB_kernelSubobject_piLift [HasZeroMorphisms C] {A : C} {ι : Type*}
    (S : ι → Subobject A) [∀ i, NormalMono (S i).arrow] [∀ i, HasCokernel (S i).arrow]
    [HasProduct fun i ↦ cokernel (S i).arrow]
    [HasKernel (Pi.lift fun i ↦ cokernel.π (S i).arrow)] :
    IsGLB (Set.range S) (kernelSubobject (Pi.lift fun i ↦ cokernel.π (S i).arrow)) := by
  set φ : A ⟶ ∏ᶜ fun i ↦ cokernel (S i).arrow := Pi.lift fun i ↦ cokernel.π (S i).arrow
  refine ⟨?_, fun T hT ↦ le_kernelSubobject φ T (by
    ext i; simp only [φ, Category.assoc, Pi.lift_comp_π, zero_comp]
    rw [← ofLE_arrow (hT (Set.mem_range_self i)), Category.assoc, cokernel.condition, comp_zero])⟩
  rintro _ ⟨i, rfl⟩
  have hcomp : (kernelSubobject φ).arrow ≫ cokernel.π (S i).arrow = 0 := by
    have hpi : (kernelSubobject φ).arrow ≫ φ ≫ Pi.π (fun j ↦ cokernel (S j).arrow) i = 0 := by
      rw [kernelSubobject_arrow_comp_assoc, zero_comp]
    simpa [φ] using hpi
  have : HasKernel (cokernel.π (S i).arrow) :=
    ⟨⟨⟨KernelFork.ofι (S i).arrow (cokernel.condition _),
      NormalMono.isLimitKernelForkCokernelπ (S i).arrow⟩⟩⟩
  rw [← Subobject.mk_arrow (S i), ← kernelSubobject_cokernel_π (S i).arrow]
  exact le_kernelSubobject _ _ hcomp

/-- In a normal-mono category with cokernels, the kernel subobject of
`A ⟶ ∏ᵢ cokernel (S i).arrow` is the greatest lower bound of `S : ι → Subobject A`. -/
theorem isGLB_kernelSubobject_piLift_of_isNormalMonoCategory [HasZeroMorphisms C]
    [IsNormalMonoCategory C] {A : C} {ι : Type*} (S : ι → Subobject A)
    [∀ i, HasCokernel (S i).arrow] [HasProduct fun i ↦ cokernel (S i).arrow]
    [HasKernel (Pi.lift fun i ↦ cokernel.π (S i).arrow)] :
    IsGLB (Set.range S) (kernelSubobject (Pi.lift fun i ↦ cokernel.π (S i).arrow)) :=
  let := fun i ↦ normalMonoOfMono (S i).arrow
  isGLB_kernelSubobject_piLift S

/-- The image of a map from a coproduct is the least upper bound of the images of its
composites with the coproduct inclusions. -/
theorem isLUB_imageSubobject_cofan {A : C} {ι : Type*} {B : ι → C} {c : Cofan B}
    (hc : IsColimit c) (p : c.pt ⟶ A) [HasImage p] [∀ i, HasImage (c.inj i ≫ p)] :
    IsLUB (Set.range fun i ↦ imageSubobject (c.inj i ≫ p)) (imageSubobject p) := by
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact imageSubobject_comp_le (c.inj i) p
  · have h i : T.Factors (c.inj i ≫ p) :=
      (imageSubobject_le_iff_factors _ _).1 (hT (Set.mem_range_self i))
    refine imageSubobject_le p (Cofan.IsColimit.desc hc fun i ↦ T.factorThru _ (h i)) ?_
    apply Cofan.IsColimit.hom_ext hc
    intro i
    rw [Cofan.IsColimit.fac_assoc]
    exact T.factorThru_arrow _ (h i)

/-- If the coproduct inclusions are monomorphisms, their images have least upper bound `⊤`. -/
theorem isLUB_range_mk_sigma_ι {ι : Type*} (B : ι → C) [HasCoproduct B]
    [∀ i, Mono (Sigma.ι B i)] : IsLUB (Set.range fun i ↦ Subobject.mk (Sigma.ι B i)) ⊤ := by
  have (i : ι) : Mono ((Cofan.mk (∐ B) (Sigma.ι B)).inj i) := by
    rw [cofan_mk_inj]
    infer_instance
  have h := isLUB_imageSubobject_cofan (A := ∐ B) (coproductIsCoproduct B) (𝟙 _)
  simp only [Cofan.mk_pt, cofan_mk_inj, Category.comp_id, imageSubobject_mono] at h
  rwa [top_eq_id]

/-- The image subobject of `∐ᵢ (S i : C) ⟶ A` is the least upper bound of `S : ι → Subobject A`. -/
theorem isLUB_imageSubobject_sigmaDesc {A : C} {ι : Type*} (S : ι → Subobject A)
    [HasCoproduct fun i ↦ (S i : C)] [HasImage (Sigma.desc fun i ↦ (S i).arrow)] :
    IsLUB (Set.range S) (imageSubobject (Sigma.desc fun i ↦ (S i).arrow)) := by
  let B := fun i ↦ (S i : C)
  let p := Sigma.desc fun i ↦ (S i).arrow
  let c : Cofan B := colimit.cocone (Discrete.functor B)
  have h (i : ι) : c.inj i ≫ p = (S i).arrow := Sigma.ι_comp_desc _ i
  have (i : ι) : Mono (c.inj i ≫ p) := h i ▸ inferInstanceAs (Mono (S i).arrow)
  have hS (i : ι) : imageSubobject (c.inj i ≫ p) = S i := by
    rw [imageSubobject_mono]
    exact mk_eq_of_comm _ (Iso.refl _) (by
      simpa only [Iso.refl_hom, Category.id_comp] using (h i).symm)
  have hc : IsColimit c := colimit.isColimit _
  simpa only [hS] using isLUB_imageSubobject_cofan hc p

/-- **A subobject is generated by its elements.** If `P` is a detecting family of objects, a
subobject `S` of `X` is the least upper bound of the images of the morphisms `G ⟶ X` which factor
through `S`, for `G` satisfying `P`. -/
theorem isLUB_imageSubobject_of_isDetecting [HasPullbacks C] [HasImages C] {P : ObjectProperty C}
    (hP : P.IsDetecting) {X : C} (S : Subobject X) :
    IsLUB {T | ∃ (G : C) (_ : P G) (f : G ⟶ X), S.Factors f ∧ imageSubobject f = T} S := by
  refine ⟨?_, fun T hT ↦ ?_⟩
  · rintro _ ⟨G, -, f, hf, rfl⟩
    exact (imageSubobject_le_iff_factors f S).2 hf
  · rw [← inf_eq_of_isDetecting hP S T fun G hG f hf ↦
      (imageSubobject_le_iff_factors f T).1 (hT ⟨G, hG, f, hf, rfl⟩)]
    exact _root_.inf_le_right

end CategoryTheory.Subobject
