/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Isomorphisms in fibers

The inclusion of a fiber reflects isomorphisms: an inverse to a vertical isomorphism
is again vertical. This lets invertibility be checked in the ambient category while
retaining the specified base object.

The section on cartesian morphisms builds morphisms of a fiber from vertical morphisms of the
ambient category (`Fiber.homOfLift`), shows that morphisms of a fiber into the domain of a
cartesian morphism are determined by their composites with it (`Fiber.hom_ext_of_isCartesian`),
and gives the isomorphism in a fiber between the domains of two cartesian morphisms over the same
base morphism with the same codomain (`Fiber.isoOfIsCartesian`), lifting Mathlib's
`IsCartesian.domainUniqueUpToIso` to the fiber. That section is not part of the adaptation below.

The reflection of isomorphisms is adapted from `Mei/CategoryTheory/FiberedCategory/Fiber.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `68536122a97fed8e87bc6870b9427151971b9ab2` (Apache 2.0).
-/

public section

namespace CategoryTheory.Functor.Fiber

variable {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {d : D}

/-- The inclusion of a fiber reflects isomorphisms. -/
instance : (fiberInclusion : Fiber p d ⥤ C).ReflectsIsomorphisms where
  reflects {a b} f hf := by
    have : IsIso (fiberInclusion.map f) := hf
    -- Fix homMk's lift-determined endpoints before using functor laws.
    let g : b ⟶ a := homMk p d (CategoryTheory.inv (fiberInclusion.map f))
    have hg : fiberInclusion.map g = CategoryTheory.inv (fiberInclusion.map f) :=
      fiberInclusion_homMk p d _
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply hom_ext
      rw [fiberInclusion.map_comp, hg]
      simp
    · apply hom_ext
      rw [fiberInclusion.map_comp, hg]
      simp

section Cartesian

open Category

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] {p : 𝒳 ⥤ 𝒮} {R S : 𝒮}


/-- The morphism in the fibre over `S` given by a morphism between the underlying objects lying
over `𝟙 S`. Unlike `Fiber.homMk`, its endpoints are the given objects of the fibre. -/
def homOfLift {a b : Fiber p S} (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b)
    [hφ : IsHomLift p (𝟙 S) φ] : a ⟶ b :=
  ⟨φ, hφ⟩

instance isHomLift_id (a : Fiber p S) : IsHomLift p (𝟙 S) (𝟙 (fiberInclusion.obj a)) :=
  IsHomLift.id a.property

@[simp]
lemma fiberInclusion_map_homOfLift {a b : Fiber p S}
    (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p (𝟙 S) φ] :
    fiberInclusion.map (homOfLift φ) = φ :=
  (rfl)

/-- Morphisms in the fibre over `R` into the domain of a cartesian morphism are determined by
their composites with it. -/
lemma hom_ext_of_isCartesian {a b : Fiber p R} {c : 𝒳} (f : R ⟶ S)
    (φ : fiberInclusion.obj b ⟶ c) [IsCartesian p f φ] {ψ ψ' : a ⟶ b}
    (h : fiberInclusion.map ψ ≫ φ = fiberInclusion.map ψ' ≫ φ) : ψ = ψ' :=
  hom_ext (IsCartesian.ext p f φ _ _ h)

/-- The isomorphism in the fibre over `R` between the domains of two cartesian morphisms over
`f : R ⟶ S` with the same codomain. -/
noncomputable def isoOfIsCartesian {a b : Fiber p R} {c : 𝒳} (f : R ⟶ S)
    (φ : fiberInclusion.obj a ⟶ c) (ψ : fiberInclusion.obj b ⟶ c) [IsCartesian p f φ]
    [IsCartesian p f ψ] : a ≅ b where
  hom := homOfLift (IsCartesian.domainUniqueUpToIso p f ψ φ).hom
  inv := homOfLift (IsCartesian.domainUniqueUpToIso p f ψ φ).inv
  hom_inv_id := hom_ext (IsCartesian.domainUniqueUpToIso p f ψ φ).hom_inv_id
  inv_hom_id := hom_ext (IsCartesian.domainUniqueUpToIso p f ψ φ).inv_hom_id

section isoOfIsCartesian

variable {a b : Fiber p R} {c : 𝒳} (f : R ⟶ S) (φ : fiberInclusion.obj a ⟶ c)
  (ψ : fiberInclusion.obj b ⟶ c) [IsCartesian p f φ] [IsCartesian p f ψ]

@[reassoc (attr := simp)]
lemma isoOfIsCartesian_hom_fac : fiberInclusion.map (isoOfIsCartesian f φ ψ).hom ≫ ψ = φ :=
  IsCartesian.fac p f ψ φ

@[reassoc (attr := simp)]
lemma isoOfIsCartesian_inv_fac : fiberInclusion.map (isoOfIsCartesian f φ ψ).inv ≫ φ = ψ :=
  IsCartesian.fac p f φ ψ

/-- A form of `isoOfIsCartesian_hom_fac` for a composite cartesian morphism, in the shape
produced by reassociating. -/
@[reassoc]
lemma isoOfIsCartesian_hom_fac_comp {d : 𝒳} (ψ₁ : fiberInclusion.obj b ⟶ d) (ψ₂ : d ⟶ c)
    [IsCartesian p f (ψ₁ ≫ ψ₂)] :
    fiberInclusion.map (isoOfIsCartesian f φ (ψ₁ ≫ ψ₂)).hom ≫ ψ₁ ≫ ψ₂ = φ :=
  isoOfIsCartesian_hom_fac f φ (ψ₁ ≫ ψ₂)

@[simp]
lemma fiberInclusion_map_isoOfIsCartesian_id_hom (φ' : fiberInclusion.obj a ⟶ fiberInclusion.obj b)
    [IsCartesian p f φ'] [IsCartesian p f (𝟙 (fiberInclusion.obj b))] :
    fiberInclusion.map (isoOfIsCartesian f φ' (𝟙 _)).hom = φ' :=
  (comp_id _).symm.trans (isoOfIsCartesian_hom_fac f φ' (𝟙 _))

end isoOfIsCartesian

end Cartesian

end CategoryTheory.Functor.Fiber
