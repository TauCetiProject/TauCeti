/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.HasFibers
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.CategoryTheory.FiberedCategory.HomLift
public import TauCeti.CategoryTheory.Functor.Basic

/-!
# Isomorphisms and opposites of fibers

The inclusion of a fiber reflects isomorphisms: an inverse to a vertical isomorphism
is again vertical. This lets invertibility be checked in the ambient category while
retaining the specified base object. In particular the fibers of a functor which reflects
isomorphisms are groupoids.

The section on cartesian morphisms builds morphisms of a fiber from vertical morphisms of the
ambient category (`Fiber.homOfLift`), shows that morphisms of a fiber into the domain of a
cartesian morphism are determined by their composites with it (`Fiber.hom_ext_of_isCartesian`),
and gives the isomorphism in a fiber between the domains of two cartesian morphisms over the same
base morphism with the same codomain (`Fiber.isoOfIsCartesian`), lifting Mathlib's
`IsCartesian.domainUniqueUpToIso` to the fiber, together with the dual cocartesian statements
(`Fiber.hom_ext_of_isCocartesian`, `Fiber.isoOfIsCocartesian`).

The section on opposite categories defines the mutually inverse functors `Fiber.opFunctor` and
`Fiber.unopFunctor` and packages them into the canonical equivalence
`Fiber.opEquivalence : (Fiber p S)ᵒᵖ ≌ Fiber p.op (op S)` between the opposite of a fiber of `p`
and the corresponding fiber of `p.op`, together with its compatibility with `fiberInclusion`.

The functoriality section defines `Fiber.mapSquare` for a strictly commuting square
`w : F ⋙ q = p ⋙ f` together with its basic equations, functoriality, inheritance of
faithfulness from `F` and of fullness from `F` when `f` is faithful, and compatibility with
`Fiber.opFunctor`.

The groupoid instance and the cartesian, opposite, and functoriality sections are not part of the
adaptation below. The reflection of isomorphisms is adapted from
`Mei/CategoryTheory/FiberedCategory/Fiber.lean` in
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

/-- The fibers of a functor which reflects isomorphisms are groupoids. -/
instance isGroupoid [p.ReflectsIsomorphisms] : IsGroupoid (Fiber p d) where
  all_isIso φ := by
    have : IsIso (p.map (fiberInclusion.map φ)) := by
      rw [IsHomLift.fac' p (𝟙 d) (fiberInclusion.map φ)]
      infer_instance
    have := isIso_of_reflects_iso (fiberInclusion.map φ) p
    exact isIso_of_reflects_iso φ fiberInclusion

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
    (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [hφ : IsHomLift p (𝟙 S) φ] :
    fiberInclusion.map (homOfLift (hφ := hφ) φ) = φ :=
  (rfl)

/-- The isomorphism in the fibre over `S` given by an isomorphism between the underlying objects
lying over `𝟙 S`. -/
def isoOfLift {a b : Fiber p S} (e : fiberInclusion.obj a ≅ fiberInclusion.obj b)
    [he : IsHomLift p (𝟙 S) e.hom] : a ≅ b where
  hom := homOfLift (hφ := he) e.hom
  inv := homOfLift e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
lemma fiberInclusion_map_isoOfLift_hom {a b : Fiber p S}
    (e : fiberInclusion.obj a ≅ fiberInclusion.obj b) [he : IsHomLift p (𝟙 S) e.hom] :
    fiberInclusion.map (isoOfLift (he := he) e).hom = e.hom :=
  (rfl)

@[simp]
lemma fiberInclusion_map_isoOfLift_inv {a b : Fiber p S}
    (e : fiberInclusion.obj a ≅ fiberInclusion.obj b) [he : IsHomLift p (𝟙 S) e.hom] :
    fiberInclusion.map (isoOfLift (he := he) e).inv = e.inv :=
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
    [IsCartesian p f ψ] : a ≅ b :=
  letI : HasFibers p := HasFibers.canonical p
  HasFibers.Fib.isoMk (p := p) (S := R) (a := a) (b := b)
    (IsCartesian.domainUniqueUpToIso p f ψ φ) inferInstance

section isoOfIsCartesian

variable {a b : Fiber p R} {c : 𝒳} (f : R ⟶ S) (φ : fiberInclusion.obj a ⟶ c)
  (ψ : fiberInclusion.obj b ⟶ c) [IsCartesian p f φ] [IsCartesian p f ψ]

@[reassoc (attr := simp)]
lemma isoOfIsCartesian_hom_fac : fiberInclusion.map (isoOfIsCartesian f φ ψ).hom ≫ ψ = φ := by
  let _inst : HasFibers p := HasFibers.canonical p
  have h : fiberInclusion.map (isoOfIsCartesian f φ ψ).hom =
      (IsCartesian.domainUniqueUpToIso p f ψ φ).hom :=
    HasFibers.Fib.map_homMk (p := p) (IsCartesian.domainUniqueUpToIso p f ψ φ).hom
  rw [h]
  exact IsCartesian.fac p f ψ φ

@[reassoc (attr := simp)]
lemma isoOfIsCartesian_inv_fac : fiberInclusion.map (isoOfIsCartesian f φ ψ).inv ≫ φ = ψ := by
  let _inst : HasFibers p := HasFibers.canonical p
  have h : fiberInclusion.map (isoOfIsCartesian f φ ψ).inv =
      (IsCartesian.domainUniqueUpToIso p f ψ φ).inv :=
    HasFibers.Fib.map_homMk (p := p) (IsCartesian.domainUniqueUpToIso p f ψ φ).inv
  rw [h]
  exact IsCartesian.fac p f φ ψ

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

section Cocartesian

open Category

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] {p : 𝒳 ⥤ 𝒮} {R S : 𝒮}

/-- Morphisms in the fibre over `S` out of the codomain of a cocartesian morphism are determined by
their composites with it. -/
lemma hom_ext_of_isCocartesian {a : 𝒳} {b c : Fiber p S} (f : R ⟶ S)
    (φ : a ⟶ fiberInclusion.obj b) [IsCocartesian p f φ] {ψ ψ' : b ⟶ c}
    (h : φ ≫ fiberInclusion.map ψ = φ ≫ fiberInclusion.map ψ') : ψ = ψ' :=
  hom_ext (IsCocartesian.ext p f φ _ _ h)

/-- The isomorphism in the fibre over `S` between the codomains of two cocartesian morphisms over
`f : R ⟶ S` with the same domain. -/
noncomputable def isoOfIsCocartesian {a : 𝒳} {b c : Fiber p S} (f : R ⟶ S)
    (φ : a ⟶ fiberInclusion.obj b) (ψ : a ⟶ fiberInclusion.obj c) [IsCocartesian p f φ]
    [IsCocartesian p f ψ] : b ≅ c :=
  have : p.IsHomLift (𝟙 S) (IsCocartesian.codomainUniqueUpToIso p f φ ψ).hom := by
    simpa only [IsCocartesian.codomainUniqueUpToIso] using IsCocartesian.map_isHomLift p f φ ψ
  isoOfLift (IsCocartesian.codomainUniqueUpToIso p f φ ψ)

section isoOfIsCocartesian

variable {a : 𝒳} {b c : Fiber p S} (f : R ⟶ S) (φ : a ⟶ fiberInclusion.obj b)
  (ψ : a ⟶ fiberInclusion.obj c) [IsCocartesian p f φ] [IsCocartesian p f ψ]

@[reassoc (attr := simp)]
lemma isoOfIsCocartesian_hom_fac : φ ≫ fiberInclusion.map (isoOfIsCocartesian f φ ψ).hom = ψ :=
  IsCocartesian.fac p f φ ψ

@[reassoc (attr := simp)]
lemma isoOfIsCocartesian_inv_fac : ψ ≫ fiberInclusion.map (isoOfIsCocartesian f φ ψ).inv = φ :=
  IsCocartesian.fac p f ψ φ

@[simp]
lemma fiberInclusion_map_isoOfIsCocartesian_id_inv {a b : Fiber p S} (f : R ⟶ S)
    (φ' : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsCocartesian p f φ']
    [IsCocartesian p f (𝟙 (fiberInclusion.obj a))] :
    fiberInclusion.map (isoOfIsCocartesian f φ' (𝟙 _)).inv = φ' :=
  (id_comp _).symm.trans (isoOfIsCocartesian_inv_fac f φ' (𝟙 _))

end isoOfIsCocartesian

end Cocartesian

section Opposite

open Opposite

variable {𝒮 : Type*} {𝒳 : Type*} [Category* 𝒮] [Category* 𝒳]

/-- The canonical functor `(Fiber p S)ᵒᵖ ⥤ Fiber p.op (op S)`. -/
-- Exposed: the statements of `fiberInclusion_map_opFunctor_map`, `opEquivalence_unitIso`, and
-- `opEquivalence_counitIso` only typecheck when `opFunctor` unfolds.
@[expose]
def opFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) : (Fiber p S)ᵒᵖ ⥤ Fiber p.op (op S) where
  obj x := mk (congrArg op x.unop.property)
  map φ :=
    have : p.IsHomLift (𝟙 S) φ.unop.val := φ.unop.property
    ⟨φ.unop.val.op, IsHomLift.op (𝟙 S) φ.unop.val⟩

/-- The canonical functor `Fiber p.op (op S) ⥤ (Fiber p S)ᵒᵖ`. -/
-- Exposed: the statements of `fiberInclusion_map_unopFunctor_map`, `opEquivalence_unitIso`, and
-- `opEquivalence_counitIso` only typecheck when `unopFunctor` unfolds.
@[expose]
def unopFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) : Fiber p.op (op S) ⥤ (Fiber p S)ᵒᵖ where
  obj x := op (mk (congrArg unop x.property))
  map φ :=
    have : p.op.IsHomLift (𝟙 (op S)) φ.val := φ.property
    op ⟨φ.val.unop, IsHomLift.unop (𝟙 (op S)) φ.val⟩

@[simp]
lemma fiberInclusion_obj_opFunctor_obj (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (x : (Fiber p S)ᵒᵖ) :
    fiberInclusion.obj ((opFunctor p S).obj x) = op (fiberInclusion.obj x.unop) :=
  rfl

@[simp]
lemma fiberInclusion_map_opFunctor_map (p : 𝒳 ⥤ 𝒮) (S : 𝒮) {x y : (Fiber p S)ᵒᵖ} (φ : x ⟶ y) :
    fiberInclusion.map ((opFunctor p S).map φ) = (fiberInclusion.map φ.unop).op :=
  rfl

@[simp]
lemma fiberInclusion_obj_unopFunctor_obj (p : 𝒳 ⥤ 𝒮) (S : 𝒮) (x : Fiber p.op (op S)) :
    fiberInclusion.obj ((unopFunctor p S).obj x).unop = (fiberInclusion.obj x).unop :=
  rfl

@[simp]
lemma fiberInclusion_map_unopFunctor_map (p : 𝒳 ⥤ 𝒮) (S : 𝒮) {x y : Fiber p.op (op S)}
    (φ : x ⟶ y) :
    fiberInclusion.map ((unopFunctor p S).map φ).unop = (fiberInclusion.map φ).unop :=
  rfl

@[simp]
lemma opFunctor_comp_unopFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    opFunctor p S ⋙ unopFunctor p S = 𝟭 (Fiber p S)ᵒᵖ :=
  rfl

@[simp]
lemma unopFunctor_comp_opFunctor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    unopFunctor p S ⋙ opFunctor p S = 𝟭 (Fiber p.op (op S)) :=
  rfl

lemma opFunctor_comp_fiberInclusion (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    opFunctor p S ⋙ fiberInclusion = (fiberInclusion (p := p) (S := S)).op :=
  rfl

lemma unopFunctor_comp_fiberInclusion (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    unopFunctor p S ⋙ (fiberInclusion (p := p) (S := S)).op = fiberInclusion :=
  rfl

/-- The canonical equivalence `(Fiber p S)ᵒᵖ ≌ Fiber p.op (op S)`. -/
-- Exposed: the statements of `opEquivalence_unitIso` and `opEquivalence_counitIso` only
-- typecheck when `opEquivalence` unfolds.
@[expose]
def opEquivalence (p : 𝒳 ⥤ 𝒮) (S : 𝒮) : (Fiber p S)ᵒᵖ ≌ Fiber p.op (op S) where
  functor := opFunctor p S
  inverse := unopFunctor p S
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    -- `opFunctor p S ⋙ unopFunctor p S` and `unopFunctor p S ⋙ opFunctor p S` are
    -- definitionally `𝟭`, so the `Iso.refl _` unit and counit components are `𝟙`.
    change (opFunctor p S).map (𝟙 X) ≫ 𝟙 ((opFunctor p S).obj X) = 𝟙 ((opFunctor p S).obj X)
    rw [Functor.map_id, Category.comp_id]

@[simp]
lemma opEquivalence_functor (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).functor = opFunctor p S :=
  (rfl)

@[simp]
lemma opEquivalence_inverse (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).inverse = unopFunctor p S :=
  (rfl)

@[simp]
lemma opEquivalence_unitIso (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).unitIso = Iso.refl _ :=
  (rfl)

@[simp]
lemma opEquivalence_counitIso (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    (opEquivalence p S).counitIso = Iso.refl _ :=
  (rfl)

end Opposite

section MapSquare

open Category Opposite

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴]
variable {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯}

/-- The functor `Fiber p S ⥤ Fiber q (f.obj S)` induced by a strictly commuting square
`w : F ⋙ q = p ⋙ f`. -/
-- Exposed: `fiberInclusion_map_mapSquare_map` and downstream `BasedFunctor.fiberFunctor` consumers
-- only typecheck when `mapSquare` unfolds so that `fiberInclusion.obj ((mapSquare w S).obj x)`
-- is definitionally `F.obj (fiberInclusion.obj x)`.
@[expose, implicit_reducible]
def mapSquare {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) (S : 𝒮) :
    Fiber p S ⥤ Fiber q (f.obj S) :=
  Fiber.inducedFunctor (F := fiberInclusion ⋙ F)
    (by
      rw [Functor.assoc, w, ← Functor.assoc, fiberInclusion_comp_eq_const]
      exact Functor.ext (fun _ => rfl) (fun _ => by simp))

variable {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) (S : 𝒮)

/-- `Fiber.mapSquare w S` acts on underlying objects by `F`. -/
@[simp]
lemma fiberInclusion_obj_mapSquare_obj (x : Fiber p S) :
    fiberInclusion.obj ((Fiber.mapSquare w S).obj x) = F.obj (fiberInclusion.obj x) :=
  (rfl)

/-- `Fiber.mapSquare w S` acts on underlying morphisms by `F`. -/
@[simp]
lemma fiberInclusion_map_mapSquare_map {x y : Fiber p S} (φ : x ⟶ y) :
    fiberInclusion.map ((Fiber.mapSquare w S).map φ) = F.map (fiberInclusion.map φ) :=
  (rfl)

/-- `Fiber.mapSquare w S` intertwines the fiber inclusions with `F`. -/
lemma mapSquare_comp_fiberInclusion :
    Fiber.mapSquare w S ⋙ fiberInclusion = fiberInclusion ⋙ F :=
  (rfl)

/-- `Fiber.mapSquare` on the identity square is the identity functor on the fiber. -/
@[simp]
lemma mapSquare_id (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    Fiber.mapSquare (p := p) (q := p) (F := 𝟭 𝒳) (f := 𝟭 𝒮) rfl S = 𝟭 (Fiber p S) :=
  (rfl)

/-- `Fiber.mapSquare` respects composition of commuting squares. -/
lemma mapSquare_comp {𝒵 𝒰 : Type*} [Category* 𝒵] [Category* 𝒰] {r : 𝒵 ⥤ 𝒰}
    {G : 𝒴 ⥤ 𝒵} {g : 𝒯 ⥤ 𝒰} (w₂ : G ⋙ r = q ⋙ g) :
    Fiber.mapSquare w S ⋙ Fiber.mapSquare w₂ (f.obj S) =
      Fiber.mapSquare (Functor.comp_square w w₂) S :=
  (rfl)

/-- If `F` is faithful, every induced fiber functor `Fiber.mapSquare w S` is faithful. -/
lemma faithful_mapSquare [F.Faithful] : (Fiber.mapSquare w S).Faithful :=
  Functor.Faithful.of_comp_eq (mapSquare_comp_fiberInclusion w S)

/-- If `F` is full and `f` is faithful, every induced fiber functor `Fiber.mapSquare w S` is
full. -/
lemma full_mapSquare [F.Full] [f.Faithful] : (Fiber.mapSquare w S).Full where
  map_surjective {x y} ψ := by
    let ψ' : F.obj (fiberInclusion.obj x) ⟶ F.obj (fiberInclusion.obj y) :=
      fiberInclusion.map ψ
    have hpre : F.map (F.preimage ψ') = ψ' := F.map_preimage ψ'
    have hq0 : q.IsHomLift (𝟙 (f.obj S)) ψ' := ψ.property
    have hq : q.IsHomLift (f.map (𝟙 S)) (F.map (F.preimage ψ')) := by
      rw [hpre]
      simpa using hq0
    have hlift : p.IsHomLift (𝟙 S) (F.preimage ψ') :=
      _root_.CategoryTheory.IsHomLift.of_map_of_comp_eq w (𝟙 S) _ x.property y.property
    refine ⟨Fiber.homOfLift (F.preimage ψ'), Fiber.hom_ext ?_⟩
    simp only [fiberInclusion_map_mapSquare_map, Fiber.fiberInclusion_map_homOfLift]
    rw [hpre]

/-- Under `Fiber.opFunctor`, `Fiber.mapSquare` of the opposite square intertwines with
`(Fiber.mapSquare w S).op`. -/
lemma opFunctor_comp_mapSquare_op (wop : F.op ⋙ q.op = p.op ⋙ f.op) :
    opFunctor p S ⋙ Fiber.mapSquare wop (op S) =
      (Fiber.mapSquare w S).op ⋙ opFunctor q (f.obj S) :=
  (rfl)

/-- A fiber functor `Fiber.mapSquare w S` is an equivalence iff the opposite fiber functor is an
equivalence. -/
lemma isEquivalence_mapSquare_op_iff (wop : F.op ⋙ q.op = p.op ⋙ f.op) :
    (Fiber.mapSquare wop (op S)).IsEquivalence ↔ (Fiber.mapSquare w S).IsEquivalence := by
  have hqop : (opFunctor q (f.obj S)).IsEquivalence :=
    (opEquivalence q (f.obj S)).isEquivalence_functor
  have hpop : (opFunctor p S).IsEquivalence :=
    (opEquivalence p S).isEquivalence_functor
  constructor
  · intro _
    have h1 : ((Fiber.mapSquare w S).op ⋙ opFunctor q (f.obj S)).IsEquivalence :=
      (opFunctor_comp_mapSquare_op w S wop) ▸ inferInstance
    have h2 : (Fiber.mapSquare w S).op.IsEquivalence :=
      Functor.isEquivalence_of_comp_right (Fiber.mapSquare w S).op (opFunctor q (f.obj S))
    have h3 : (Fiber.mapSquare w S).op.unop.IsEquivalence :=
      (Functor.asEquivalence (Fiber.mapSquare w S).op).unop.isEquivalence_functor
    exact Functor.isEquivalence_of_iso (Functor.opUnopIso (Fiber.mapSquare w S))
  · intro _
    have h1 : (opFunctor p S ⋙ Fiber.mapSquare wop (op S)).IsEquivalence :=
      (opFunctor_comp_mapSquare_op w S wop).symm ▸ inferInstance
    exact Functor.isEquivalence_of_comp_left (opFunctor p S) (Fiber.mapSquare wop (op S))

end MapSquare

end CategoryTheory.Functor.Fiber
