/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Projective
public import TauCeti.Algebra.Category.GradedModuleCat.Shift
public import TauCeti.CategoryTheory.Exact.Projective
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Laurent.FullSubcategory
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic

/-!
# The graded Cartan map

Let `A` be a `k`-algebra with homogeneous pieces `𝒜 : ℤ → Submodule k A`. The finitely generated
graded `A`-modules and the finitely generated graded modules whose underlying `A`-modules are
projective are shift-stable full subcategories of `TauCeti.GradedModuleCat 𝒜`. This file equips
them with their induced graded exact structures and constructs the Laurent-linear Cartan map

```text
c_A^gr : K₀^gr(proj A) ⟶ G₀^gr(mod A).
```

Here `K₀^gr(proj A)` and `G₀^gr(mod A)` name the Laurent Grothendieck groups of the finite graded
modules with projective underlying module and of all finite graded modules. For a graded algebra
(`GradedAlgebra 𝒜`), the first is the textbook group of finite graded projectives; the second is
the textbook `G₀^gr(mod A)` when `A` is moreover noetherian.

Both subcategories are extension closed for any grading data: finite generation passes to
extensions, and a short exact sequence with projective quotient splits on underlying modules.
Finite graded modules with projective underlying module are also extension closed inside finite
graded modules and closed under kernels of epimorphisms onto modules with projective underlying
module, without a decomposition hypothesis.
When `𝒜` is a decomposition of `A`, the exact structure on the graded projectives is moreover
split: a conflation with projective quotient splits in the graded module category. The inclusion
into the finite graded modules is compatible with the grading shift, so its map on Grothendieck
groups is linear over `ℤ[q,q⁻¹]`.

The map is constructed for arbitrary grading data, since its construction uses only extension
closure and shift stability. When `𝒜` is a decomposition of `A`, finite graded modules with
projective underlying module are projective objects of the graded module category
(`TauCeti.GradedModuleCat.projective_of_module_projective`), and their induced exact structure is
the split one (`TauCeti.gradedFiniteProjectiveModulesExactStructure_eq_split`).

The smallness argument uses an explicit small model. A finite graded module is transported to a
quotient of a finite-rank free `A`-module using Mathlib's `FGModuleRepr`; the grading and its
compatibility with `𝒜` transport across the resulting linear equivalence. Thus both graded
Grothendieck groups live in the same universe as the coefficient data.

A third shift-stable full subcategory consists of the graded modules that are finite over the
base ring `k`: the finite-dimensional graded modules when `k` is a field, which are the graded
modules whose graded dimension is a Laurent polynomial. It lies inside the finitely generated
graded modules, equals them when `A` is finite over `k`, and is smaller otherwise. It is closed
under quotients and extensions, and is a Serre class when `k` is noetherian. It carries the
induced graded exact structure, whose Laurent Grothendieck group is `G₀^gr(fdmod A)`.

## Main definitions

* `TauCeti.gradedFiniteModules` and `TauCeti.gradedFiniteProjectiveModules`: the two object
  properties.
* `TauCeti.gradedFiniteModulesExactStructure` and
  `TauCeti.gradedFiniteProjectiveModulesExactStructure`: their induced graded exact structures.
* `TauCeti.gradedCartanMap`: the Laurent-linear graded Cartan map.
* `TauCeti.gradedBaseFiniteModules`: the object property of being finite over the base ring.
* `TauCeti.gradedBaseFiniteModulesExactStructure`: its induced graded exact structure.

## Main results

* `TauCeti.isExtensionClosed_gradedFiniteModules` and
  `TauCeti.isExtensionClosed_gradedFiniteProjectiveModules`: both properties are extension closed
  in the abelian category of graded modules.
* `TauCeti.isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules`: extension closure
  inside the exact category of finite graded modules.
* `TauCeti.gradedFiniteProjectiveModules_in_finiteModules_prop_X₁`: kernel closure inside the
  exact category of finite graded modules.
* `TauCeti.gradedFiniteProjectiveModules_prop_X₁`: kernel closure when the middle term has finite
  projective underlying module and the quotient has projective underlying module.
* `TauCeti.gradedFiniteModules_shift` and `TauCeti.gradedFiniteProjectiveModules_shift`: both
  properties are stable under the grading shift.
* `TauCeti.gradedFiniteModulesExactStructure_conflation_iff` and
  `TauCeti.gradedFiniteProjectiveModulesExactStructure_conflation_iff`: the conflations of the two
  structures are the short exact sequences of graded modules with terms in the subcategory.
* `TauCeti.gradedFiniteModulesExactStructureShiftFunctorCompιIso` and
  `TauCeti.gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso`: the restricted shifts
  agree with the ambient grading shift after inclusion.
* `TauCeti.laurentK0_of_shiftObj`: `[M{d}] = qᵈ [M]` in the graded Grothendieck group of finite
  graded modules.
* `TauCeti.laurentK0_projective_of_shiftObj`: `[P{d}] = qᵈ [P]` in the graded Grothendieck group
  of finite graded projectives.
* `TauCeti.laurentK0_of_directSumObj` and `TauCeti.laurentK0_projective_of_directSumObj`:
  additivity of graded `K₀` classes on finite degreewise direct sums.
* `TauCeti.gradedFiniteProjectiveModulesExactStructure_eq_split`: the underlying exact structure
  on finite graded projectives is split when `𝒜` is a decomposition of `A`.
* `TauCeti.gradedCartanMap_of`: the graded Cartan map sends the class of a projective to the class
  of the same graded module in the finite-module category.
* `TauCeti.gradedBaseFiniteModules_le_finiteModules` and
  `TauCeti.gradedBaseFiniteModules_eq_finiteModules`: modules finite over the base ring are
  finitely generated, and conversely when `A` is finite over `k`.
* The instance `(TauCeti.gradedBaseFiniteModules 𝒜).IsSerreClass` for noetherian `k`: closure
  under graded submodules, quotients and extensions. Closure under quotients and extensions
  holds over every commutative ring.
* `TauCeti.gradedBaseFiniteModulesExactStructure_conflation_iff`: the conflations are the short
  exact sequences of graded modules with terms finite over the base ring.
* `TauCeti.laurentK0_baseFinite_of_shiftObj` and `TauCeti.laurentK0_baseFinite_of_directSumObj`:
  `[M{d}] = qᵈ [M]` and additivity on finite direct sums in the graded Grothendieck group of
  graded modules finite over the base ring.
* `TauCeti.gradedFiniteModulesLaurentK0EquivBaseFinite`: when `A` is finite over `k`, the
  graded Grothendieck groups of finite graded modules and of graded modules finite over `k` are
  identified, sending `[M]` to `[M]`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded
  projective modules and grading shifts.
* Z. Dancso and A. Licata, "Koszul algebras and flow lattices", Section 2.2, for the graded
  Cartan map over the Laurent coefficient ring.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), for the category `R(ν)-fmod` of finite-dimensional graded modules
  and its Grothendieck group.

The construction adapts the ungraded Cartan map of
`TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic` (`TauCeti.cartanMap`) to graded modules and
the Laurent-linear Grothendieck group.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty ZeroObject

universe v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A)

/-! ### Finite graded modules -/

/-- The object property of having a finitely generated underlying module. -/
def gradedFiniteModules : ObjectProperty (GradedModuleCat.{uA} 𝒜) :=
  fun M => Module.Finite A M

/-- The object property of having a finitely generated projective underlying module. -/
def gradedFiniteProjectiveModules : ObjectProperty (GradedModuleCat.{uA} 𝒜) :=
  fun M => Module.Finite A M ∧ Module.Projective A M

variable {𝒜}

@[simp]
theorem gradedFiniteModules_iff {M : GradedModuleCat.{uA} 𝒜} :
    gradedFiniteModules 𝒜 M ↔ Module.Finite A M :=
  Iff.rfl

@[simp]
theorem gradedFiniteProjectiveModules_iff {M : GradedModuleCat.{uA} 𝒜} :
    gradedFiniteProjectiveModules 𝒜 M ↔ Module.Finite A M ∧ Module.Projective A M :=
  Iff.rfl

/-- A finite graded projective is, in particular, a finite graded module. -/
theorem gradedFiniteProjectiveModules_le_finiteModules :
    gradedFiniteProjectiveModules 𝒜 ≤ gradedFiniteModules 𝒜 :=
  fun _ h => h.1

instance (M : (gradedFiniteModules 𝒜).FullSubcategory) : Module.Finite A M.obj :=
  M.property

/-- Over an algebra finite as a module over its base ring, a finite graded module is finite over
the base ring. -/
instance [Module.Finite k A] (M : (gradedFiniteModules 𝒜).FullSubcategory) :
    Module.Finite k M.obj :=
  Module.Finite.trans A M.obj

instance (M : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) : Module.Finite A M.obj :=
  M.property.1

instance (M : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) : Module.Projective A M.obj :=
  M.property.2

/-- Over an algebra finite as a module over its base ring, a finite graded projective is finite
over the base ring. -/
instance [Module.Finite k A] (M : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    Module.Finite k M.obj :=
  Module.Finite.trans A M.obj

instance : (gradedFiniteModules 𝒜).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    let _ : Module.Finite A ↑((GradedModuleCat.toModuleCat (𝒜 := 𝒜)).obj M) := hM
    exact Module.Finite.equiv
      (((GradedModuleCat.toModuleCat (𝒜 := 𝒜)).mapIso e).toLinearEquiv)

/-- A graded quotient of a finitely generated graded module is finitely generated. -/
instance : (gradedFiniteModules 𝒜).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    have := gradedFiniteModules_iff.1 hM
    exact gradedFiniteModules_iff.2
      (Module.Finite.of_surjective f.hom ((GradedModuleCat.epi_iff_surjective f).1 inferInstance))

/-- A retract of a finite graded projective is a finite graded projective: its underlying module is
a direct summand of a finitely generated projective module. -/
instance : (gradedFiniteProjectiveModules 𝒜).IsStableUnderRetracts where
  of_retract {M N} h hN := by
    let _ : Module.Finite A N := hN.1
    let _ : Module.Projective A N := hN.2
    have hri : h.r.hom ∘ₗ h.i.hom = LinearMap.id := by
      rw [← GradedModuleCat.hom_comp, h.retract, GradedModuleCat.hom_id]
    exact ⟨Module.Finite.of_surjective h.r.hom fun x ↦ ⟨h.i.hom x, LinearMap.congr_fun hri x⟩,
      Module.Projective.of_split h.i.hom h.r.hom hri⟩

/-! ### A small model -/

namespace GradedFGModuleRepr

/-- The canonical scalar-restricted module structure on a finite-module representative. -/
private noncomputable instance moduleBase (M : FGModuleRepr A) : Module k M :=
  Module.compHom _ (algebraMap k A)

/-- Scalar restriction along `k → A` is compatible with the original `A`-module structure. -/
private instance scalarTower (M : FGModuleRepr A) : IsScalarTower k A M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

end GradedFGModuleRepr

/-- A small representative of a finitely generated graded module. Its underlying module is one
of Mathlib's quotients of a finite-rank free module. -/
private structure GradedFGModuleRepr where
  /-- The small representative of the underlying finitely generated module. -/
  moduleRepr : FGModuleRepr A
  /-- The internal grading on the representative. -/
  grading : InternalGrading k moduleRepr ℤ
  /-- Multiplication by a homogeneous algebra element shifts the degree as prescribed. -/
  [gradedSMul : SetLike.GradedSMul 𝒜 grading.piece]

namespace GradedFGModuleRepr

attribute [instance] gradedSMul

/-- A small graded representative as an object of the graded module category. -/
private abbrev toGradedModuleCat (M : GradedFGModuleRepr (𝒜 := 𝒜)) :
    GradedModuleCat.{uA} 𝒜 where
  carrier := M.moduleRepr
  grading := M.grading

private instance : Category (GradedFGModuleRepr (𝒜 := 𝒜)) :=
  inferInstanceAs (Category (InducedCategory _ toGradedModuleCat))

private instance : SmallCategory (GradedFGModuleRepr (𝒜 := 𝒜)) where

/-- The small representatives embed in the category of finite graded modules. -/
private def embed (𝒜 : ℤ → Submodule k A) :
    GradedFGModuleRepr (𝒜 := 𝒜) ⥤ (gradedFiniteModules 𝒜).FullSubcategory :=
  (gradedFiniteModules 𝒜).lift (inducedFunctor toGradedModuleCat)
    (fun M => (inferInstance : Module.Finite A (toGradedModuleCat M)))

private instance : (embed 𝒜).Faithful := by
  let _ : (inducedFunctor (toGradedModuleCat (𝒜 := 𝒜))).Faithful :=
    (fullyFaithfulInducedFunctor (toGradedModuleCat (𝒜 := 𝒜))).faithful
  exact Functor.Faithful.of_comp_iso
    ((gradedFiniteModules 𝒜).liftCompιIso
      (inducedFunctor (toGradedModuleCat (𝒜 := 𝒜))) _)

private instance : (embed 𝒜).Full := by
  let _ : (inducedFunctor (toGradedModuleCat (𝒜 := 𝒜))).Full :=
    (fullyFaithfulInducedFunctor (toGradedModuleCat (𝒜 := 𝒜))).full
  exact Functor.Full.of_comp_faithful_iso
    ((gradedFiniteModules 𝒜).liftCompιIso
      (inducedFunctor (toGradedModuleCat (𝒜 := 𝒜))) _)

variable (M : GradedModuleCat.{uA} 𝒜) [Module.Finite A M]

private noncomputable def moduleEquiv :
    FGModuleRepr.ofFinite A M ≃ₗ[A] M :=
  FGModuleRepr.ofFiniteEquiv A M

private noncomputable def smallGrading :
    InternalGrading k (FGModuleRepr.ofFinite A M) ℤ :=
  M.grading.map ((moduleEquiv M).symm.restrictScalars k)

private noncomputable instance smallGradedSMul :
    SetLike.GradedSMul 𝒜 (smallGrading M).piece where
  smul_mem := fun {i j} a x ha hx => by
    have hx' := (M.grading.mem_map_piece_iff
      ((moduleEquiv M).symm.restrictScalars k) j x).1 hx
    apply (M.grading.mem_map_piece_iff
      ((moduleEquiv M).symm.restrictScalars k) (i + j) (a • x)).2
    simpa using SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hx'

/-- A chosen small representative of a finite graded module. -/
private noncomputable abbrev ofFinite : GradedFGModuleRepr (𝒜 := 𝒜) where
  moduleRepr := FGModuleRepr.ofFinite A M
  grading := smallGrading M

/-- A finite graded module is isomorphic to its chosen small representative. -/
private noncomputable def ofFiniteIso : toGradedModuleCat (ofFinite M) ≅ M :=
  GradedModuleCat.isoMk (moduleEquiv M) fun p x =>
    M.grading.mem_map_piece_iff ((moduleEquiv M).symm.restrictScalars k) p x

private instance : (embed 𝒜).EssSurj where
  mem_essImage M := ⟨ofFinite M.obj,
    ⟨ObjectProperty.isoMk (P := gradedFiniteModules 𝒜) (ofFiniteIso M.obj)⟩⟩

private instance : (embed 𝒜).IsEquivalence where

end GradedFGModuleRepr

/-- Finite graded modules form an essentially small category. -/
instance : ObjectProperty.EssentiallySmall.{uA} (gradedFiniteModules 𝒜) :=
  (ObjectProperty.exists_equivalence_iff.{uA, uA} _).1
    ⟨_, _, ⟨(GradedFGModuleRepr.embed 𝒜).asEquivalence.symm⟩⟩

/-- Finite graded projective modules form an essentially small category. -/
instance : ObjectProperty.EssentiallySmall.{uA}
    (gradedFiniteProjectiveModules 𝒜) :=
  ObjectProperty.EssentiallySmall.of_le gradedFiniteProjectiveModules_le_finiteModules

/-! ### Induced graded exact structures -/

private abbrev finiteZero : GradedModuleCat.{uA} 𝒜 where
  carrier := PUnit
  grading :=
    { piece := fun _ => ⊥
      isInternal :=
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ }
  gradedSMul := ⟨fun _ _ => by simp⟩

private theorem isZero_finiteZero : IsZero (finiteZero (𝒜 := 𝒜)) :=
  GradedModuleCat.isZero_of_subsingleton _

private theorem finite_finiteZero : Module.Finite A (finiteZero (𝒜 := 𝒜)) :=
  inferInstance

private theorem projective_finiteZero : Module.Projective A (finiteZero (𝒜 := 𝒜)) :=
  inferInstance

instance : (gradedFiniteModules 𝒜).ContainsZero where
  exists_zero := ⟨finiteZero, isZero_finiteZero, finite_finiteZero⟩

instance : (gradedFiniteProjectiveModules 𝒜).ContainsZero where
  exists_zero := ⟨finiteZero, isZero_finiteZero,
    ⟨finite_finiteZero, projective_finiteZero⟩⟩

/-- Finite graded modules are extension closed in the abelian category of graded modules. -/
theorem isExtensionClosed_gradedFiniteModules :
    (ExactStructure.abelian (GradedModuleCat.{uA} 𝒜)).IsExtensionClosed
      (gradedFiniteModules 𝒜) where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS
    let _ : Module.Finite A S.X₁ := h₁
    let _ : Module.Finite A S.X₃ := h₃
    exact Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom)
      (GradedModuleCat.exact_iff.mp hS.exact)
      ((GradedModuleCat.epi_iff_surjective S.g).1 hS.epi_g)

/-- Finite graded modules with projective underlying module are extension closed in the abelian
category of graded modules: a short exact sequence with projective quotient splits on the
underlying modules. -/
theorem isExtensionClosed_gradedFiniteProjectiveModules :
    (ExactStructure.abelian (GradedModuleCat.{uA} 𝒜)).IsExtensionClosed
      (gradedFiniteProjectiveModules 𝒜) where
  prop_X₂ {S} hS h₁ h₃ := by
    refine ⟨isExtensionClosed_gradedFiniteModules.prop_X₂ hS h₁.1 h₃.1, ?_⟩
    rw [ExactStructure.abelian_conflation] at hS
    have hex : Function.Exact S.f.hom S.g.hom := GradedModuleCat.exact_iff.mp hS.exact
    have hf : Function.Injective S.f.hom := (GradedModuleCat.mono_iff_injective S.f).1 hS.mono_f
    let _ : Module.Projective A S.X₁ := h₁.2
    let _ : Module.Projective A S.X₃ := h₃.2
    obtain ⟨l, hl⟩ := Module.projective_lifting_property S.g.hom LinearMap.id
      ((GradedModuleCat.epi_iff_surjective S.g).1 hS.epi_g)
    exact Module.Projective.of_equiv (hex.splitSurjectiveEquiv hf ⟨l, hl⟩).val.symm

/-- In a short exact sequence of graded modules whose middle term has a finitely generated
projective underlying `A`-module and whose quotient has a projective underlying `A`-module,
the kernel has a finitely generated projective underlying `A`-module. No decomposition of `𝒜`
is needed. See also `TauCeti.isExtensionClosed_gradedFiniteProjectiveModules` for extension
closure. -/
theorem gradedFiniteProjectiveModules_prop_X₁ {S : ShortComplex (GradedModuleCat.{uA} 𝒜)}
    (hS : S.ShortExact) (h₂ : gradedFiniteProjectiveModules 𝒜 S.X₂)
    (h₃ : Module.Projective A S.X₃) : gradedFiniteProjectiveModules 𝒜 S.X₁ := by
  obtain ⟨h₂fin, h₂proj⟩ := gradedFiniteProjectiveModules_iff.1 h₂
  let : Module.Finite A S.X₂ := h₂fin
  let : Module.Projective A S.X₂ := h₂proj
  let : Module.Projective A S.X₃ := h₃
  -- `GradedModuleCat.toModuleCat` is defined by `obj M := ModuleCat.of A M`, so each forgotten
  -- term `(S.map GradedModuleCat.toModuleCat).Xᵢ` is definitionally `ModuleCat.of A S.Xᵢ`.
  have : Projective (S.map GradedModuleCat.toModuleCat).X₃ :=
    inferInstanceAs (Projective (ModuleCat.of A S.X₃))
  let s := (hS.map_of_exact GradedModuleCat.toModuleCat).splittingOfProjective
  -- By the same definitional equality, the splitting is a retract between underlying modules.
  let r : Retract (ModuleCat.of A S.X₁) (ModuleCat.of A S.X₂) :=
    ⟨(S.map GradedModuleCat.toModuleCat).f, s.r, s.f_r⟩
  exact gradedFiniteProjectiveModules_iff.2 ⟨r.moduleFinite, r.moduleProjective⟩

instance : (gradedFiniteModules 𝒜).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_gradedFiniteModules (𝒜 := 𝒜)).isClosedUnderBinaryProducts

instance : (gradedFiniteProjectiveModules 𝒜).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_gradedFiniteProjectiveModules (𝒜 := 𝒜)).isClosedUnderBinaryProducts

/-- The canonical exact structure on graded modules, graded by the internal shift. It exists in
every module universe, like the abelian structure and the shift it is built from; the finite
subcategories below live in the universe `uA` of the ring. -/
noncomputable abbrev gradedModuleCanonicalExactStructure (𝒜 : ℤ → Submodule k A) :
    GradedExactStructure (GradedModuleCat.{v} 𝒜) :=
  GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)

/-- Finite graded modules are extension closed for the graded abelian exact structure of the
grading shift. -/
theorem isExtensionClosed_gradedFiniteModules_gradedAbelian :
    (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).toExactStructure.IsExtensionClosed
      (gradedFiniteModules 𝒜) := by
  rw [GradedExactStructure.abelian_toExactStructure]
  exact isExtensionClosed_gradedFiniteModules

/-- Finite graded modules with projective underlying module are extension closed for the graded
abelian exact structure of the grading shift. -/
theorem isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian :
    (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).toExactStructure.IsExtensionClosed
      (gradedFiniteProjectiveModules 𝒜) := by
  rw [GradedExactStructure.abelian_toExactStructure]
  exact isExtensionClosed_gradedFiniteProjectiveModules

/-- Finite graded modules are stable under the grading shift. -/
theorem gradedFiniteModules_shift :
    (gradedFiniteModules 𝒜).inverseImage (GradedModuleCat.shift 𝒜).functor =
      gradedFiniteModules 𝒜 := by
  ext M
  rfl

/-- Finite graded modules with projective underlying module are stable under the grading
shift. -/
theorem gradedFiniteProjectiveModules_shift :
    (gradedFiniteProjectiveModules 𝒜).inverseImage (GradedModuleCat.shift 𝒜).functor =
      gradedFiniteProjectiveModules 𝒜 := by
  ext M
  rfl

/-- Finite graded modules are stable under the shift of the graded abelian exact structure. -/
theorem gradedFiniteModules_gradedAbelian_shift :
    (gradedFiniteModules 𝒜).inverseImage
        (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).shift.functor =
      gradedFiniteModules 𝒜 := by
  rw [GradedExactStructure.abelian_shift]
  exact gradedFiniteModules_shift

/-- Finite graded modules with projective underlying module are stable under the shift of the
graded abelian exact structure. -/
theorem gradedFiniteProjectiveModules_gradedAbelian_shift :
    (gradedFiniteProjectiveModules 𝒜).inverseImage
        (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).shift.functor =
      gradedFiniteProjectiveModules 𝒜 := by
  rw [GradedExactStructure.abelian_shift]
  exact gradedFiniteProjectiveModules_shift

/-- The induced graded exact structure on finite graded modules: the full-subcategory exact
structure of the graded abelian exact structure for the grading shift. Its Laurent Grothendieck
group is the graded Grothendieck group of finite graded modules, which is the usual
`G₀^gr(mod A)` when `A` is noetherian. -/
@[expose] noncomputable def gradedFiniteModulesExactStructure (𝒜 : ℤ → Submodule k A) :
    GradedExactStructure (gradedFiniteModules 𝒜).FullSubcategory :=
  (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).fullSubcategory _
    isExtensionClosed_gradedFiniteModules_gradedAbelian
      gradedFiniteModules_gradedAbelian_shift

/-- The induced graded exact structure on finite graded modules with projective underlying
module. When `𝒜` is a decomposition of `A`, it is the split exact structure, by
`TauCeti.gradedFiniteProjectiveModulesExactStructure_eq_split`. -/
@[expose] noncomputable def gradedFiniteProjectiveModulesExactStructure (𝒜 : ℤ → Submodule k A) :
    GradedExactStructure (gradedFiniteProjectiveModules 𝒜).FullSubcategory :=
  (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).fullSubcategory _
    isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian
      gradedFiniteProjectiveModules_gradedAbelian_shift

/-- The shift of a full-subcategory graded exact structure induced from the graded abelian exact
structure of the grading shift agrees with the ambient grading shift after applying the
full-subcategory inclusion. This is the shared construction behind the three
`ExactStructureShiftFunctorCompιIso` definitions below. -/
private noncomputable def fullSubcategoryShiftFunctorCompιIsoAux
    (P : ObjectProperty (GradedModuleCat.{uA} 𝒜)) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    [P.IsClosedUnderBinaryProducts]
    (hext : (GradedExactStructure.abelian _
      (GradedModuleCat.shift 𝒜)).toExactStructure.IsExtensionClosed P)
    (hshift : P.inverseImage
      (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).shift.functor = P) :
    ((GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).fullSubcategory P hext
        hshift).shift.functor ⋙ P.ι ≅
      P.ι ⋙ (GradedModuleCat.shift 𝒜).functor := by
  rw [GradedExactStructure.fullSubcategory_shift]
  let e := (gradedModuleCanonicalExactStructure 𝒜).fullSubcategoryShiftFunctorCompιIso P hshift
  rw [GradedExactStructure.abelian_shift] at e
  exact e

/-- The shift on finite graded modules agrees with the ambient grading shift after applying the
full-subcategory inclusion. -/
noncomputable def gradedFiniteModulesExactStructureShiftFunctorCompιIso :
    (gradedFiniteModulesExactStructure 𝒜).shift.functor ⋙ (gradedFiniteModules 𝒜).ι ≅
      (gradedFiniteModules 𝒜).ι ⋙ (GradedModuleCat.shift 𝒜).functor :=
  fullSubcategoryShiftFunctorCompιIsoAux (gradedFiniteModules 𝒜) _
    gradedFiniteModules_gradedAbelian_shift

/-- The shift on finite graded projective modules agrees with the ambient grading shift after
applying the full-subcategory inclusion. -/
noncomputable def gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso :
    (gradedFiniteProjectiveModulesExactStructure 𝒜).shift.functor ⋙
        (gradedFiniteProjectiveModules 𝒜).ι ≅
      (gradedFiniteProjectiveModules 𝒜).ι ⋙ (GradedModuleCat.shift 𝒜).functor :=
  fullSubcategoryShiftFunctorCompιIsoAux (gradedFiniteProjectiveModules 𝒜) _
    gradedFiniteProjectiveModules_gradedAbelian_shift

/-- The underlying exact structure of finite graded modules is the full-subcategory exact
structure induced from all graded modules. -/
theorem gradedFiniteModulesExactStructure_toExactStructure :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure =
      (gradedModuleCanonicalExactStructure 𝒜).toExactStructure.fullSubcategory
        (gradedFiniteModules 𝒜) isExtensionClosed_gradedFiniteModules_gradedAbelian := by
  rw [gradedFiniteModulesExactStructure, GradedExactStructure.fullSubcategory_toExactStructure]

/-- The conflations of finite graded modules are the short exact sequences of graded modules
whose three terms are finitely generated. -/
@[simp]
theorem gradedFiniteModulesExactStructure_conflation_iff
    (S : ShortComplex (gradedFiniteModules 𝒜).FullSubcategory) :
    (gradedFiniteModulesExactStructure 𝒜).Conflation S ↔
      (S.map (gradedFiniteModules 𝒜).ι).ShortExact := by
  rw [gradedFiniteModulesExactStructure, GradedExactStructure.fullSubcategory_conflation_iff,
    GradedExactStructure.abelian_toExactStructure, ExactStructure.abelian_conflation]

/-- The objects with finite projective underlying module are extension closed inside the exact
category of finite graded modules, for arbitrary algebra grading data. -/
theorem isExtensionClosed_gradedFiniteProjectiveModules_in_finiteModules :
    (gradedFiniteModulesExactStructure 𝒜).toExactStructure.IsExtensionClosed
      ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι) :=
  isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian.inverseImage
    (GradedConflationExact.ι (gradedModuleCanonicalExactStructure 𝒜) (gradedFiniteModules 𝒜)
      isExtensionClosed_gradedFiniteModules_gradedAbelian
      gradedFiniteModules_gradedAbelian_shift).isConflationExact

/-- In the exact category of finite graded modules, the kernel of a conflation whose middle and
quotient terms have finite projective underlying module again has this property. -/
theorem gradedFiniteProjectiveModules_in_finiteModules_prop_X₁
    {S : ShortComplex (gradedFiniteModules 𝒜).FullSubcategory}
    (hS : (gradedFiniteModulesExactStructure 𝒜).Conflation S)
    (h₂ : (gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι S.X₂)
    (h₃ : (gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι S.X₃) :
    (gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι S.X₁ := by
  rw [ObjectProperty.prop_inverseImage_iff] at h₂ h₃ ⊢
  exact gradedFiniteProjectiveModules_prop_X₁ (S := S.map (gradedFiniteModules 𝒜).ι)
    ((gradedFiniteModulesExactStructure_conflation_iff _).1 hS) h₂
    (gradedFiniteProjectiveModules_iff.1 h₃).2

/-- The objects with finite projective underlying module are stable under the shift of the exact
category of finite graded modules. -/
theorem gradedFiniteProjectiveModules_in_finiteModules_shift (𝒜 : ℤ → Submodule k A) :
    ((gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι).inverseImage
        (gradedFiniteModulesExactStructure 𝒜).shift.functor =
      (gradedFiniteProjectiveModules 𝒜).inverseImage (gradedFiniteModules 𝒜).ι := by
  exact ((gradedFiniteProjectiveModules 𝒜).inverseImage_eq_of_iso
    gradedFiniteModulesExactStructureShiftFunctorCompιIso).trans
      (congrArg (fun P => P.inverseImage (gradedFiniteModules 𝒜).ι)
        (gradedFiniteProjectiveModules_shift (𝒜 := 𝒜)))

/-- The conflations of finite graded modules with projective underlying module are the short
exact sequences of graded modules whose three terms are of this kind. -/
@[simp]
theorem gradedFiniteProjectiveModulesExactStructure_conflation_iff
    (S : ShortComplex (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    (gradedFiniteProjectiveModulesExactStructure 𝒜).Conflation S ↔
      (S.map (gradedFiniteProjectiveModules 𝒜).ι).ShortExact := by
  rw [gradedFiniteProjectiveModulesExactStructure,
    GradedExactStructure.fullSubcategory_conflation_iff,
    GradedExactStructure.abelian_toExactStructure, ExactStructure.abelian_conflation]

/-! ### Classes of shifted modules -/

/-- An internal shift of a finite graded module is finite: it has the same underlying module. -/
theorem gradedFiniteModules_shiftObj {M : GradedModuleCat.{uA} 𝒜} (hM : gradedFiniteModules 𝒜 M)
    (d : ℤ) : gradedFiniteModules 𝒜 (M.shiftObj d) :=
  gradedFiniteModules_iff.2 (gradedFiniteModules_iff.1 hM)

/-- Any integer power of `GradedModuleCat.shift 𝒜` preserves `gradedFiniteModules 𝒜`. -/
theorem gradedFiniteModules_shiftPow {M : GradedModuleCat.{uA} 𝒜}
    (hM : gradedFiniteModules 𝒜 M) (j : ℤ) :
    gradedFiniteModules 𝒜 (((GradedModuleCat.shift 𝒜) ^ j).functor.obj M) :=
  (gradedFiniteModules 𝒜).prop_of_iso (((GradedModuleCat.shiftPowIso 𝒜 j).app M).symm)
    (gradedFiniteModules_shiftObj hM j)

/-- In a full subcategory stable under internal shifts, whose exact-structure shift agrees with
the ambient grading shift, the class of the explicit `d`-shift is `T d` times the original class. -/
private theorem laurentK0_of_shiftObj_aux {P : ObjectProperty (GradedModuleCat.{uA} 𝒜)}
    [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory]
    [ObjectProperty.EssentiallySmall.{uA} P]
    (E : GradedExactStructure P.FullSubcategory)
    (hP : ∀ {M}, P M → ∀ d : ℤ, P (M.shiftObj d))
    (hshift : E.shift.functor ⋙ P.ι ≅ P.ι ⋙ (GradedModuleCat.shift 𝒜).functor)
    (M : P.FullSubcategory) (d : ℤ) :
    LaurentK0.of.{uA} E ⟨M.obj.shiftObj d, hP M.property d⟩ =
      (LaurentPolynomial.T d : LaurentPolynomial ℤ) • LaurentK0.of.{uA} E M := by
  -- One application of the shift of the full subcategory is the explicit shift by one.
  have step : ∀ X : P.FullSubcategory,
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
          LaurentK0.of.{uA} E X =
        LaurentK0.of.{uA} E
          ⟨X.obj.shiftObj 1, hP X.property 1⟩ := fun X => by
    rw [LaurentK0.T_one_smul_of]
    exact LaurentK0.of_congr _
      (ObjectProperty.isoMk _ (hshift.app X))
  -- Shifting by `d` and then by one is shifting by `d + 1`.
  have hadd : ∀ d : ℤ,
      LaurentK0.of.{uA} E
          ⟨M.obj.shiftObj (d + 1), hP M.property _⟩ =
        (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
          LaurentK0.of.{uA} E
            ⟨M.obj.shiftObj d, hP M.property d⟩ := fun d => by
    rw [step]
    exact LaurentK0.of_congr _
      (ObjectProperty.isoMk _ ((GradedModuleCat.shiftFunctorAddIso 𝒜 d 1).app M.obj).symm)
  induction d using Int.induction_on with
  | zero =>
    rw [LaurentPolynomial.T_zero, one_smul]
    exact LaurentK0.of_congr _
      (ObjectProperty.isoMk _ ((GradedModuleCat.shiftFunctorZeroIso 𝒜).app M.obj))
  | succ d ih => rw [hadd, ih, smul_smul, ← LaurentPolynomial.T_add, add_comm]
  | pred d ih =>
    have h := hadd (-(d : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    calc _ = (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
            LaurentK0.of.{uA} E
              ⟨M.obj.shiftObj (-(d : ℤ) - 1), hP M.property _⟩ := by
          rw [smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
            one_smul]
      _ = _ := by rw [← h, smul_smul, ← LaurentPolynomial.T_add, neg_add_eq_sub]

/-- **`[M{d}] = qᵈ [M]`** in the graded Grothendieck group of finite graded modules, for the
explicit internal shift `M{d}` with `(M{d})ₚ = M_{p-d}`. -/
theorem laurentK0_of_shiftObj (M : (gradedFiniteModules 𝒜).FullSubcategory) (d : ℤ) :
    LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
        ⟨M.obj.shiftObj d, gradedFiniteModules_shiftObj M.property d⟩ =
      (LaurentPolynomial.T d : LaurentPolynomial ℤ) •
        LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) M :=
  laurentK0_of_shiftObj_aux (P := gradedFiniteModules 𝒜)
    (gradedFiniteModulesExactStructure 𝒜) (fun hM d => gradedFiniteModules_shiftObj hM d)
    gradedFiniteModulesExactStructureShiftFunctorCompιIso M d

/-- An internal shift of a finite graded projective has the same underlying finite projective
module. -/
theorem gradedFiniteProjectiveModules_shiftObj {M : GradedModuleCat.{uA} 𝒜}
    (hM : gradedFiniteProjectiveModules 𝒜 M) (d : ℤ) :
    gradedFiniteProjectiveModules 𝒜 (M.shiftObj d) :=
  gradedFiniteProjectiveModules_iff.2 (gradedFiniteProjectiveModules_iff.1 hM)

/-- **`[P{d}] = qᵈ [P]`** in the Laurent Grothendieck group of finite graded projectives, for the
explicit internal shift with `(P{d})ₚ = P_{p-d}`. -/
theorem laurentK0_projective_of_shiftObj
    (P : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) (d : ℤ) :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        ⟨P.obj.shiftObj d, gradedFiniteProjectiveModules_shiftObj P.property d⟩ =
      (LaurentPolynomial.T d : LaurentPolynomial ℤ) •
        LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) P :=
  laurentK0_of_shiftObj_aux (P := gradedFiniteProjectiveModules 𝒜)
    (gradedFiniteProjectiveModulesExactStructure 𝒜)
    (fun hM d => gradedFiniteProjectiveModules_shiftObj hM d)
    gradedFiniteProjectiveModulesExactStructureShiftFunctorCompιIso P d

/-! ### Classes of finite direct sums -/

section DirectSum

universe uJ

omit A in
/-- A finite degreewise direct sum of finite graded modules is a finite graded module. -/
theorem gradedFiniteModules_directSumObj
    {A : Type (max uJ v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {J : Type uJ} [Finite J] (M : J → GradedModuleCat.{max uJ v} 𝒜)
    (hM : ∀ j, gradedFiniteModules 𝒜 (M j)) :
    gradedFiniteModules 𝒜 (GradedModuleCat.directSumObj M) := by
  let _ (j : J) : Module.Finite A (M j) := gradedFiniteModules_iff.mp (hM j)
  exact gradedFiniteModules_iff.mpr inferInstance

omit A in
/-- A finite degreewise direct sum of finite graded projectives is a finite graded projective. -/
theorem gradedFiniteProjectiveModules_directSumObj
    {A : Type (max uJ v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {J : Type uJ} [Finite J] (M : J → GradedModuleCat.{max uJ v} 𝒜)
    (hM : ∀ j, gradedFiniteProjectiveModules 𝒜 (M j)) :
    gradedFiniteProjectiveModules 𝒜 (GradedModuleCat.directSumObj M) := by
  refine gradedFiniteProjectiveModules_iff.mpr
    ⟨gradedFiniteModules_iff.mp
      (gradedFiniteModules_directSumObj M fun j => (gradedFiniteProjectiveModules_iff.mp (hM j)).1),
      ?_⟩
  let _ (j : J) : Module.Projective A (M j) := (gradedFiniteProjectiveModules_iff.mp (hM j)).2
  infer_instance

omit A in
/-- In a full subcategory closed under extensions, internal shifts, and finite degreewise direct
sums, the class of a finite degreewise direct sum in graded `K₀` is the sum of the classes of its
summands. -/
private theorem laurentK0_of_directSumObj_aux
    {A : Type (max uJ v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {P : ObjectProperty (GradedModuleCat.{max uJ v} 𝒜)}
    [ObjectProperty.EssentiallySmall.{max uJ v} P]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    (hPext : (GradedExactStructure.abelian (GradedModuleCat.{max uJ v} 𝒜)
      (GradedModuleCat.shift 𝒜)).toExactStructure.IsExtensionClosed P)
    (hPshift : P.inverseImage (GradedExactStructure.abelian (GradedModuleCat.{max uJ v} 𝒜)
      (GradedModuleCat.shift 𝒜)).shift.functor = P)
    (hPsum : ∀ {J : Type uJ} [Finite J] (M : J → GradedModuleCat.{max uJ v} 𝒜),
      (∀ j, P (M j)) → P (GradedModuleCat.directSumObj M))
    {J : Type uJ} [Fintype J] (M : J → GradedModuleCat.{max uJ v} 𝒜)
    (hM : ∀ j, P (M j)) :
    LaurentK0.of.{max uJ v}
        ((GradedExactStructure.abelian (GradedModuleCat.{max uJ v} 𝒜)
          (GradedModuleCat.shift 𝒜)).fullSubcategory P hPext hPshift)
        ⟨GradedModuleCat.directSumObj M, hPsum M hM⟩ =
      ∑ j : J, LaurentK0.of.{max uJ v}
        ((GradedExactStructure.abelian (GradedModuleCat.{max uJ v} 𝒜)
          (GradedModuleCat.shift 𝒜)).fullSubcategory P hPext hPshift)
        ⟨M j, hM j⟩ := by
  let _ := HasBiproduct.of_hasCoproduct M
  let _ : P.IsClosedUnderIsomorphisms := ObjectProperty.isClosedUnderIsomorphisms_of_containsZero P
  have hsum : P (⨁ M) := P.prop_of_iso (GradedModuleCat.directSumObjIsoBiproduct M) (hPsum M hM)
  rw [LaurentK0.of_congr.{max uJ v} _
      (ObjectProperty.isoMk P (GradedModuleCat.directSumObjIsoBiproduct M) :
        (⟨GradedModuleCat.directSumObj M, hPsum M hM⟩ : P.FullSubcategory) ≅ ⟨⨁ M, hsum⟩)]
  exact LaurentK0.of_biproduct_fullSubcategory.{max uJ v} hPext hPshift M hM hsum

omit A in
/-- **`[⨁ Mⱼ] = ∑ [Mⱼ]`** in the graded Grothendieck group of finite graded modules, for any
finite degreewise direct sum. -/
theorem laurentK0_of_directSumObj
    {A : Type (max uJ v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {J : Type uJ} [Fintype J] (M : J → GradedModuleCat.{max uJ v} 𝒜)
    (hM : ∀ j, gradedFiniteModules 𝒜 (M j)) :
    LaurentK0.of.{max uJ v} (gradedFiniteModulesExactStructure 𝒜)
        ⟨GradedModuleCat.directSumObj M, gradedFiniteModules_directSumObj M hM⟩ =
      ∑ j : J, LaurentK0.of.{max uJ v} (gradedFiniteModulesExactStructure 𝒜) ⟨M j, hM j⟩ :=
  laurentK0_of_directSumObj_aux isExtensionClosed_gradedFiniteModules_gradedAbelian
    gradedFiniteModules_gradedAbelian_shift (fun M hM => gradedFiniteModules_directSumObj M hM) M
    hM

omit A in
/-- **`[⨁ Pⱼ] = ∑ [Pⱼ]`** in the Laurent Grothendieck group of finite graded projectives, for any
finite degreewise direct sum. -/
theorem laurentK0_projective_of_directSumObj
    {A : Type (max uJ v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {J : Type uJ} [Fintype J] (M : J → GradedModuleCat.{max uJ v} 𝒜)
    (hM : ∀ j, gradedFiniteProjectiveModules 𝒜 (M j)) :
    LaurentK0.of.{max uJ v} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        ⟨GradedModuleCat.directSumObj M, gradedFiniteProjectiveModules_directSumObj M hM⟩ =
      ∑ j : J, LaurentK0.of.{max uJ v} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        ⟨M j, hM j⟩ :=
  laurentK0_of_directSumObj_aux isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian
    gradedFiniteProjectiveModules_gradedAbelian_shift
    (fun M hM => gradedFiniteProjectiveModules_directSumObj M hM) M hM

end DirectSum

/-! ### The graded Cartan map -/

/-- **The graded Cartan map** `c_A^gr`, induced by inclusion of finite graded modules with
projective underlying module into all finite graded modules.

It is defined for arbitrary grading data. Its source is the Grothendieck group of the induced
exact structure on finite graded modules with projective underlying module; when `𝒜` is a
decomposition of `A`, these are projective objects of the graded module category and that
structure is split (`TauCeti.gradedFiniteProjectiveModulesExactStructure_eq_split`). -/
noncomputable def gradedCartanMap (𝒜 : ℤ → Submodule k A) :
    LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) →ₗ[LaurentPolynomial ℤ]
      LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜) := by
  let h : GradedConflationExact
      (gradedFiniteProjectiveModulesExactStructure 𝒜)
      (gradedFiniteModulesExactStructure 𝒜)
      (ObjectProperty.ιOfLE gradedFiniteProjectiveModules_le_finiteModules) := by
    rw [gradedFiniteProjectiveModulesExactStructure,
      gradedFiniteModulesExactStructure]
    exact GradedConflationExact.ιOfLE (gradedModuleCanonicalExactStructure 𝒜)
      (gradedFiniteProjectiveModules 𝒜)
      isExtensionClosed_gradedFiniteProjectiveModules_gradedAbelian
      isExtensionClosed_gradedFiniteModules_gradedAbelian
      gradedFiniteProjectiveModules_gradedAbelian_shift
      gradedFiniteModules_gradedAbelian_shift
      gradedFiniteProjectiveModules_le_finiteModules
  exact LaurentK0.map.{uA, uA} h

/-- The graded Cartan map sends the class of a finite graded projective to the class of the same
graded module in the finite-module category. -/
@[simp]
theorem gradedCartanMap_of {M : GradedModuleCat.{uA} 𝒜}
    (hM : gradedFiniteProjectiveModules 𝒜 M) :
    gradedCartanMap 𝒜
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) ⟨M, hM⟩) =
      LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
        ⟨M, gradedFiniteProjectiveModules_le_finiteModules M hM⟩ := by
  rw [gradedCartanMap, LaurentK0.map_of]
  congr 1

/-! ### Graded modules finite over the base ring -/

/-- The object property of having an underlying module that is finite over the base ring `k`:
the finite-dimensional graded modules when `k` is a field.

It is contained in `gradedFiniteModules 𝒜`, with equality when `A` is finite over `k`. When `A`
is not finite over `k` it is smaller: for `A = k[y]` over a field, the regular module is finitely
generated but not finite-dimensional. Over a field these are the graded modules whose graded
dimension is a Laurent polynomial. For a quiver Hecke algebra `R(ν)` this is the category
`R(ν)-fmod` of Khovanov and Lauda. -/
def gradedBaseFiniteModules (𝒜 : ℤ → Submodule k A) : ObjectProperty (GradedModuleCat.{uA} 𝒜) :=
  fun M => Module.Finite k M

@[simp]
theorem gradedBaseFiniteModules_iff {M : GradedModuleCat.{uA} 𝒜} :
    gradedBaseFiniteModules 𝒜 M ↔ Module.Finite k M :=
  Iff.rfl

/-- A graded module finite over the base ring is finitely generated over the algebra. -/
theorem gradedBaseFiniteModules_le_finiteModules :
    gradedBaseFiniteModules 𝒜 ≤ gradedFiniteModules 𝒜 := fun M hM => by
  let _ : Module.Finite k M := hM
  exact Module.Finite.of_restrictScalars_finite k A M

/-- Over an algebra finite as a module over its base ring, the graded modules finite over the
base ring are exactly the finitely generated graded modules. -/
theorem gradedBaseFiniteModules_eq_finiteModules [Module.Finite k A] :
    gradedBaseFiniteModules 𝒜 = gradedFiniteModules 𝒜 :=
  le_antisymm gradedBaseFiniteModules_le_finiteModules fun M hM => by
    let _ : Module.Finite A M := hM
    exact Module.Finite.trans A M

instance (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) : Module.Finite k M.obj :=
  M.property

instance (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) : Module.Finite A M.obj :=
  gradedBaseFiniteModules_le_finiteModules M.obj M.property

/-- A graded quotient of a graded module finite over the base ring is finite over the base
ring. -/
instance : (gradedBaseFiniteModules 𝒜).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    let _ : Module.Finite k M := hM
    exact Module.Finite.of_surjective (f.hom.restrictScalars k)
      ((GradedModuleCat.epi_iff_surjective f).1 inferInstance)

/-- Over a noetherian base ring, a graded submodule of a graded module finite over the base ring
is finite over the base ring. -/
instance [IsNoetherianRing k] : (gradedBaseFiniteModules 𝒜).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    let _ : Module.Finite k N := hN
    exact Module.Finite.of_injective (f.hom.restrictScalars k)
      ((GradedModuleCat.mono_iff_injective f).1 inferInstance)

/-- An extension of graded modules finite over the base ring is finite over the base ring. -/
instance : (gradedBaseFiniteModules 𝒜).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    let _ : Module.Finite k S.X₁ := h₁
    let _ : Module.Finite k S.X₃ := h₃
    exact Module.Finite.of_exact (f := S.f.hom.restrictScalars k)
      (g := S.g.hom.restrictScalars k) (GradedModuleCat.exact_iff.mp hS.exact)
      ((GradedModuleCat.epi_iff_surjective S.g).1 hS.epi_g)

instance : (gradedBaseFiniteModules 𝒜).ContainsZero where
  exists_zero := ⟨finiteZero, isZero_finiteZero, (inferInstance : Module.Finite k PUnit)⟩

/-- Over a noetherian base ring, in particular over a field, the graded modules finite over the
base ring form a Serre class: they are closed under graded submodules, quotients and
extensions. -/
instance [IsNoetherianRing k] : (gradedBaseFiniteModules 𝒜).IsSerreClass where

/-- Graded modules finite over the base ring are extension closed in the abelian category of
graded modules. -/
theorem isExtensionClosed_gradedBaseFiniteModules :
    (ExactStructure.abelian (GradedModuleCat.{uA} 𝒜)).IsExtensionClosed
      (gradedBaseFiniteModules 𝒜) :=
  (ExactStructure.isExtensionClosed_abelian_iff _).2 inferInstance

instance : (gradedBaseFiniteModules 𝒜).IsClosedUnderBinaryProducts :=
  (isExtensionClosed_gradedBaseFiniteModules (𝒜 := 𝒜)).isClosedUnderBinaryProducts

/-- Graded modules finite over the base ring form an essentially small category. -/
instance : ObjectProperty.EssentiallySmall.{uA} (gradedBaseFiniteModules 𝒜) :=
  ObjectProperty.EssentiallySmall.of_le gradedBaseFiniteModules_le_finiteModules

/-- Graded modules finite over the base ring are extension closed for the graded abelian exact
structure of the grading shift. -/
theorem isExtensionClosed_gradedBaseFiniteModules_gradedAbelian :
    (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).toExactStructure.IsExtensionClosed
      (gradedBaseFiniteModules 𝒜) := by
  rw [GradedExactStructure.abelian_toExactStructure]
  exact isExtensionClosed_gradedBaseFiniteModules

/-- Graded modules finite over the base ring are stable under the grading shift. -/
theorem gradedBaseFiniteModules_shift :
    (gradedBaseFiniteModules 𝒜).inverseImage (GradedModuleCat.shift 𝒜).functor =
      gradedBaseFiniteModules 𝒜 := by
  ext M
  -- The shift of `M` has the same underlying `k`-module as `M`.
  rfl

/-- Graded modules finite over the base ring are stable under the shift of the graded abelian
exact structure. -/
theorem gradedBaseFiniteModules_gradedAbelian_shift :
    (gradedBaseFiniteModules 𝒜).inverseImage
        (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).shift.functor =
      gradedBaseFiniteModules 𝒜 := by
  rw [GradedExactStructure.abelian_shift]
  exact gradedBaseFiniteModules_shift

/-- The induced graded exact structure on graded modules finite over the base ring: the
full-subcategory exact structure of the graded abelian exact structure for the grading shift.
Over a field its Laurent Grothendieck group is the graded Grothendieck group `G₀^gr(fdmod A)` of
finite-dimensional graded modules, a module over `ℤ[q, q⁻¹]` with `[M{d}] = qᵈ [M]`
(`TauCeti.laurentK0_baseFinite_of_shiftObj`). -/
noncomputable def gradedBaseFiniteModulesExactStructure (𝒜 : ℤ → Submodule k A) :
    GradedExactStructure (gradedBaseFiniteModules 𝒜).FullSubcategory :=
  (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).fullSubcategory _
    isExtensionClosed_gradedBaseFiniteModules_gradedAbelian
      gradedBaseFiniteModules_gradedAbelian_shift

/-- The graded exact structure on graded modules finite over the base ring is the one induced on
the full subcategory by the graded abelian exact structure of the grading shift. -/
theorem gradedBaseFiniteModulesExactStructure_def :
    gradedBaseFiniteModulesExactStructure 𝒜 =
      (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).fullSubcategory _
        isExtensionClosed_gradedBaseFiniteModules_gradedAbelian
        gradedBaseFiniteModules_gradedAbelian_shift :=
  (rfl)

/-- The shift on graded modules finite over the base ring agrees with the ambient grading shift
after applying the full-subcategory inclusion. -/
noncomputable def gradedBaseFiniteModulesExactStructureShiftFunctorCompιIso :
    (gradedBaseFiniteModulesExactStructure 𝒜).shift.functor ⋙ (gradedBaseFiniteModules 𝒜).ι ≅
      (gradedBaseFiniteModules 𝒜).ι ⋙ (GradedModuleCat.shift 𝒜).functor :=
  fullSubcategoryShiftFunctorCompιIsoAux (gradedBaseFiniteModules 𝒜) _
    gradedBaseFiniteModules_gradedAbelian_shift

/-- The conflations of graded modules finite over the base ring are the short exact sequences of
graded modules whose three terms are finite over the base ring. -/
@[simp]
theorem gradedBaseFiniteModulesExactStructure_conflation_iff
    (S : ShortComplex (gradedBaseFiniteModules 𝒜).FullSubcategory) :
    (gradedBaseFiniteModulesExactStructure 𝒜).Conflation S ↔
      (S.map (gradedBaseFiniteModules 𝒜).ι).ShortExact := by
  rw [gradedBaseFiniteModulesExactStructure_def,
    GradedExactStructure.fullSubcategory_conflation_iff,
    GradedExactStructure.abelian_toExactStructure, ExactStructure.abelian_conflation]

/-- An internal shift of a graded module finite over the base ring is finite over the base ring:
it has the same underlying module. -/
theorem gradedBaseFiniteModules_shiftObj {M : GradedModuleCat.{uA} 𝒜}
    (hM : gradedBaseFiniteModules 𝒜 M) (d : ℤ) : gradedBaseFiniteModules 𝒜 (M.shiftObj d) :=
  gradedBaseFiniteModules_iff.2 (gradedBaseFiniteModules_iff.1 hM)

/-- **`[M{d}] = qᵈ [M]`** in the graded Grothendieck group of graded modules finite over the base
ring, for the explicit internal shift `M{d}` with `(M{d})ₚ = M_{p-d}`. -/
theorem laurentK0_baseFinite_of_shiftObj (M : (gradedBaseFiniteModules 𝒜).FullSubcategory)
    (d : ℤ) :
    LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜)
        ⟨M.obj.shiftObj d, gradedBaseFiniteModules_shiftObj M.property d⟩ =
      (LaurentPolynomial.T d : LaurentPolynomial ℤ) •
        LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M :=
  laurentK0_of_shiftObj_aux (P := gradedBaseFiniteModules 𝒜)
    (gradedBaseFiniteModulesExactStructure 𝒜)
    (fun hM d => gradedBaseFiniteModules_shiftObj hM d)
    gradedBaseFiniteModulesExactStructureShiftFunctorCompιIso M d

section BaseFiniteEquiv

variable [Module.Finite k A]

/-- The identity equivalence of graded modules restricts to an identification of the
finitely generated graded modules with those finite over the base ring. -/
private theorem gradedBaseFiniteModules_inverseImage_refl :
    (gradedBaseFiniteModules 𝒜).inverseImage
        (GradedExactEquiv.refl
          (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜))).equiv.functor =
      gradedFiniteModules 𝒜 := by
  rw [GradedExactEquiv.refl_equiv]
  exact gradedBaseFiniteModules_eq_finiteModules

/-- **`G₀^gr(mod A) ≃ G₀^gr(fdmod A)` over an algebra finite over the base ring.** When `A` is
finite over `k`, the finitely generated graded modules are exactly those finite over `k`
(`TauCeti.gradedBaseFiniteModules_eq_finiteModules`), so the two graded Grothendieck groups are
identified, sending `[M]` to `[M]`. -/
noncomputable def gradedFiniteModulesLaurentK0EquivBaseFinite :
    LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜) ≃ₗ[LaurentPolynomial ℤ]
      LaurentK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) :=
  LaurentK0.mapEquiv <| (GradedExactEquiv.refl _).congrFullSubcategory
    isExtensionClosed_gradedFiniteModules_gradedAbelian
    isExtensionClosed_gradedBaseFiniteModules_gradedAbelian
    gradedFiniteModules_gradedAbelian_shift gradedBaseFiniteModules_gradedAbelian_shift
    gradedBaseFiniteModules_inverseImage_refl

/-- The identification `G₀^gr(mod A) ≃ G₀^gr(fdmod A)` sends `[M]` to `[M]`. -/
@[simp]
theorem gradedFiniteModulesLaurentK0EquivBaseFinite_of
    (M : (gradedFiniteModules 𝒜).FullSubcategory) :
    gradedFiniteModulesLaurentK0EquivBaseFinite
        (LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜) M) =
      LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜)
        ⟨M.obj, gradedBaseFiniteModules_eq_finiteModules.ge M.obj M.property⟩ := by
  exact (LaurentK0.mapEquiv_congrFullSubcategory_of.{uA, uA} _ _ _ _ _
    gradedBaseFiniteModules_inverseImage_refl M).trans
      (congrArg _ (ObjectProperty.FullSubcategory.ext (by simp)))

/-- The inverse identification `G₀^gr(fdmod A) ≃ G₀^gr(mod A)` sends `[M]` to `[M]`. -/
@[simp]
theorem gradedFiniteModulesLaurentK0EquivBaseFinite_symm_of
    (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) :
    gradedFiniteModulesLaurentK0EquivBaseFinite.symm
        (LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M) =
      LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
        ⟨M.obj, gradedBaseFiniteModules_le_finiteModules M.obj M.property⟩ := by
  exact (LaurentK0.mapEquiv_congrFullSubcategory_symm_of.{uA, uA} _ _ _ _ _
    gradedBaseFiniteModules_inverseImage_refl M).trans
      (congrArg _ (ObjectProperty.FullSubcategory.ext (by simp)))

end BaseFiniteEquiv

section DirectSum

universe uJ

omit A in
/-- A finite degreewise direct sum of graded modules finite over the base ring is finite over the
base ring. -/
theorem gradedBaseFiniteModules_directSumObj
    {A : Type (max uJ v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {J : Type uJ} [Finite J] (M : J → GradedModuleCat.{max uJ v} 𝒜)
    (hM : ∀ j, gradedBaseFiniteModules 𝒜 (M j)) :
    gradedBaseFiniteModules 𝒜 (GradedModuleCat.directSumObj M) := by
  let _ (j : J) : Module.Finite k (M j) := gradedBaseFiniteModules_iff.mp (hM j)
  exact gradedBaseFiniteModules_iff.mpr inferInstance

omit A in
/-- **`[⨁ Mⱼ] = ∑ [Mⱼ]`** in the graded Grothendieck group of graded modules finite over the base
ring, for any finite degreewise direct sum. -/
theorem laurentK0_baseFinite_of_directSumObj
    {A : Type (max uJ v)} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {J : Type uJ} [Fintype J] (M : J → GradedModuleCat.{max uJ v} 𝒜)
    (hM : ∀ j, gradedBaseFiniteModules 𝒜 (M j)) :
    LaurentK0.of.{max uJ v} (gradedBaseFiniteModulesExactStructure 𝒜)
        ⟨GradedModuleCat.directSumObj M, gradedBaseFiniteModules_directSumObj M hM⟩ =
      ∑ j : J, LaurentK0.of.{max uJ v} (gradedBaseFiniteModulesExactStructure 𝒜) ⟨M j, hM j⟩ :=
  laurentK0_of_directSumObj_aux isExtensionClosed_gradedBaseFiniteModules_gradedAbelian
    gradedBaseFiniteModules_gradedAbelian_shift
    (fun M hM => gradedBaseFiniteModules_directSumObj M hM) M hM

end DirectSum

/-! ### Splitting over a decomposition -/

variable [DirectSum.Decomposition 𝒜]

/-- A finite graded module with projective underlying module is relatively projective for the
canonical exact structure on graded modules. -/
theorem gradedFiniteProjectiveModules_le_isProjective :
    gradedFiniteProjectiveModules 𝒜 ≤
      (ExactStructure.abelian (GradedModuleCat.{uA} 𝒜)).isProjective := by
  intro M hM
  let _ : Module.Projective A M := hM.2
  exact (ExactStructure.abelian_isProjective_iff M).2 inferInstance

/-- A finite graded module with projective underlying module is relatively projective for the
graded abelian exact structure of the grading shift. -/
theorem gradedFiniteProjectiveModules_le_isProjective_gradedAbelian :
    gradedFiniteProjectiveModules 𝒜 ≤
      (GradedExactStructure.abelian _ (GradedModuleCat.shift 𝒜)).toExactStructure.isProjective := by
  rw [GradedExactStructure.abelian_toExactStructure]
  exact gradedFiniteProjectiveModules_le_isProjective

/-- The underlying exact structure on finite graded projectives is the split exact structure. -/
theorem gradedFiniteProjectiveModulesExactStructure_eq_split :
    (gradedFiniteProjectiveModulesExactStructure 𝒜).toExactStructure =
      ExactStructure.split (gradedFiniteProjectiveModules 𝒜).FullSubcategory := by
  rw [gradedFiniteProjectiveModulesExactStructure,
    GradedExactStructure.fullSubcategory_toExactStructure]
  exact ExactStructure.fullSubcategory_eq_split
    (gradedFiniteProjectiveModules_le_isProjective_gradedAbelian (𝒜 := 𝒜))

end TauCeti
