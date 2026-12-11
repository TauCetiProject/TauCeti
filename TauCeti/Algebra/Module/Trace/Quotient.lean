/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotients by traces of a family of modules

The quotient of a left module `M` by the sum of the traces of a family `P` is
functorial in `M`. Maps into a module receiving no maps from the family factor uniquely
through this quotient, without any projectivity assumption.

If a member of the family is projective, every map from it into the trace quotient is zero.
For a projective family this proves that the construction is the largest quotient receiving
no maps from that family. Standard quotients for stratified algebras use the family of
projectives at excluded labels. The universal Hom equivalence is additive over an arbitrary ring.
-/

public section

open CategoryTheory

namespace TauCeti.Module

universe u v w

variable {R : Type u} [Ring R] {ι : Type w}
  (P : ι → ModuleCat.{v} R) (M : ModuleCat.{v} R)

/-- A morphism kills a family trace exactly when it kills every morphism from that family. -/
theorem traceFamily_le_ker_iff_comp_eq_zero (N : ModuleCat.{v} R) (g : M ⟶ N) :
    traceFamily R (fun j ↦ ↥(P j)) M ≤ LinearMap.ker g.hom ↔
      ∀ j (f : P j ⟶ M), f ≫ g = 0 := by
  rw [traceFamily_le_ker_iff]
  exact ⟨fun h j f ↦ ModuleCat.hom_ext (h j f.hom),
    fun h j f ↦ congrArg ModuleCat.Hom.hom (h j (ModuleCat.ofHom f))⟩

/-- The family trace is zero exactly when every morphism from the family is zero. -/
theorem traceFamily_eq_bot_iff_hom_eq_zero :
    traceFamily R (fun j ↦ ↥(P j)) M = ⊥ ↔ ∀ j (f : P j ⟶ M), f = 0 := by
  rw [traceFamily_eq_bot_iff]
  exact ⟨fun h j f ↦ ModuleCat.hom_ext (h j f.hom),
    fun h j f ↦ congrArg ModuleCat.Hom.hom (h j (ModuleCat.ofHom f))⟩

/-- The quotient by the traces of a family, on the native module-category carrier. -/
noncomputable abbrev traceQuotient : ModuleCat.{v} R :=
  ModuleCat.of R (M ⧸ traceFamily R (fun j ↦ ↥(P j)) M)

/-- The canonical projection onto the quotient by a family trace. -/
noncomputable def traceQuotientπ : M ⟶ traceQuotient P M :=
  ModuleCat.ofHom (traceFamily R (fun j ↦ ↥(P j)) M).mkQ

/-- The underlying map of the trace-quotient projection is the native quotient map. -/
@[simp]
theorem traceQuotientπ_hom :
    (traceQuotientπ P M).hom = (traceFamily R (fun j ↦ ↥(P j)) M).mkQ := by
  rfl

/-- The kernel of the trace-quotient projection is the family trace. -/
theorem ker_traceQuotientπ :
    LinearMap.ker (traceQuotientπ P M).hom = traceFamily R (fun j ↦ ↥(P j)) M := by
  rw [traceQuotientπ_hom, Submodule.ker_mkQ]

/-- The trace-quotient projection is an epimorphism. -/
instance : Epi (traceQuotientπ P M) :=
  (ModuleCat.epi_iff_surjective _).2 (traceFamily R (fun j ↦ ↥(P j)) M).mkQ_surjective

variable {M} {N : ModuleCat.{v} R}

/-- The map of trace quotients induced by a module morphism. -/
noncomputable def traceQuotientMap (f : M ⟶ N) : traceQuotient P M ⟶ traceQuotient P N :=
  ModuleCat.ofHom ((traceFamily R (fun j ↦ ↥(P j)) M).mapQ
    (traceFamily R (fun j ↦ ↥(P j)) N) f.hom
    (traceFamily_le_comap R (fun j ↦ ↥(P j)) M f.hom))

/-- The underlying map on trace quotients is the native induced quotient map. -/
@[simp]
theorem traceQuotientMap_hom (f : M ⟶ N) :
    (traceQuotientMap P f).hom = (traceFamily R (fun j ↦ ↥(P j)) M).mapQ
      (traceFamily R (fun j ↦ ↥(P j)) N) f.hom
      (traceFamily_le_comap R (fun j ↦ ↥(P j)) M f.hom) := by
  rfl

/-- The induced map commutes with the trace-quotient projections. -/
@[reassoc (attr := simp)]
theorem traceQuotientπ_map (f : M ⟶ N) :
    traceQuotientπ P M ≫ traceQuotientMap P f = f ≫ traceQuotientπ P N :=
  ModuleCat.hom_ext (Submodule.mapQ_mkQ _ _ _
    (h := traceFamily_le_comap R (fun j ↦ ↥(P j)) M f.hom))

/-- The map on trace quotients preserves identity morphisms. -/
@[simp]
theorem traceQuotientMap_id : traceQuotientMap P (𝟙 M) = 𝟙 (traceQuotient P M) := by
  apply (cancel_epi (traceQuotientπ P M)).1
  simp

/-- The map on trace quotients preserves composition. -/
@[simp]
theorem traceQuotientMap_comp {N' : ModuleCat.{v} R} (f : M ⟶ N) (g : N ⟶ N') :
    traceQuotientMap P (f ≫ g) = traceQuotientMap P f ≫ traceQuotientMap P g := by
  apply (cancel_epi (traceQuotientπ P M)).1
  simp

-- Implicit reducibility identifies the endpoints of functor maps and projection components
-- with the native quotient objects during elaboration.
/-- Quotienting by the traces of a fixed family is an endofunctor of the module category. -/
@[expose, implicit_reducible]
noncomputable def traceQuotientFunctor : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj := traceQuotient P
  map := traceQuotientMap P
  map_id _ := traceQuotientMap_id P
  map_comp f g := traceQuotientMap_comp P f g

/-- The trace-quotient functor takes a module to its quotient by the family trace. -/
@[simp]
theorem traceQuotientFunctor_obj (X : ModuleCat.{v} R) :
    (traceQuotientFunctor P).obj X = traceQuotient P X := by
  rfl

/-- The trace-quotient functor takes a morphism to the induced map of quotients. -/
@[simp]
theorem traceQuotientFunctor_map (f : M ⟶ N) :
    (traceQuotientFunctor P).map f = traceQuotientMap P f := by
  rfl

/-- The trace-quotient functor is additive. -/
instance : (traceQuotientFunctor P).Additive where
  map_add {X Y} {f g} := by
    change traceQuotientMap P (f + g) = traceQuotientMap P f + traceQuotientMap P g
    apply (cancel_epi (traceQuotientπ P X)).1
    simp only [Preadditive.comp_add, traceQuotientπ_map, Preadditive.add_comp]

/-- Quotient projections form a natural transformation from the identity functor. -/
noncomputable def traceQuotientProjection : 𝟭 (ModuleCat.{v} R) ⟶ traceQuotientFunctor P where
  app := traceQuotientπ P
  naturality _ _ f := (traceQuotientπ_map P f).symm

/-- Each component of the projection is the canonical quotient map. -/
@[simp]
theorem traceQuotientProjection_app (X : ModuleCat.{v} R) :
    (traceQuotientProjection P).app X = traceQuotientπ P X := by
  rfl

variable (M N)

/-- The family trace lies in the kernel of every map into a module orthogonal to the family. -/
theorem traceFamily_le_ker_of_hom_eq_zero (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M ⟶ N) :
    traceFamily R (fun j ↦ ↥(P j)) M ≤ LinearMap.ker g.hom :=
  (traceFamily_le_ker_iff_comp_eq_zero P M N g).2 fun j f ↦ hN j (f ≫ g)

/-- Every map into a module receiving no maps from the family descends to the trace quotient. -/
noncomputable def traceQuotientLift (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M ⟶ N) :
    traceQuotient P M ⟶ N :=
  ModuleCat.ofHom ((traceFamily R (fun j ↦ ↥(P j)) M).liftQ g.hom
    (traceFamily_le_ker_of_hom_eq_zero P M N hN g))

/-- The underlying map of a trace-quotient lift is the native quotient lift. -/
@[simp]
theorem traceQuotientLift_hom (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M ⟶ N) :
    (traceQuotientLift P M N hN g).hom = (traceFamily R (fun j ↦ ↥(P j)) M).liftQ g.hom
      (traceFamily_le_ker_of_hom_eq_zero P M N hN g) := by
  rfl

/-- The descended map recovers the original map on precomposition with the projection. -/
@[reassoc (attr := simp)]
theorem traceQuotientπ_lift (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M ⟶ N) :
    traceQuotientπ P M ≫ traceQuotientLift P M N hN g = g :=
  ModuleCat.hom_ext (Submodule.liftQ_mkQ _ _ _)

/-- The universal additive Hom equivalence of a trace quotient. -/
noncomputable def traceQuotientHomEquiv (hN : ∀ j (f : P j ⟶ N), f = 0) :
    (traceQuotient P M ⟶ N) ≃+ (M ⟶ N) where
  toFun f := traceQuotientπ P M ≫ f
  invFun := traceQuotientLift P M N hN
  left_inv f := (cancel_epi (traceQuotientπ P M)).1 (by simp)
  right_inv g := traceQuotientπ_lift P M N hN g
  map_add' f g := by simp only [Preadditive.comp_add]

/-- The forward universal map is precomposition with the canonical projection. -/
@[simp]
theorem traceQuotientHomEquiv_apply (hN : ∀ j (f : P j ⟶ N), f = 0)
    (f : traceQuotient P M ⟶ N) :
    traceQuotientHomEquiv P M N hN f = traceQuotientπ P M ≫ f := by
  rfl

/-- The inverse universal map sends a morphism to its lift from the trace quotient. -/
@[simp]
theorem traceQuotientHomEquiv_symm_apply (hN : ∀ j (f : P j ⟶ N), f = 0)
    (g : M ⟶ N) :
    (traceQuotientHomEquiv P M N hN).symm g = traceQuotientLift P M N hN g := by
  rfl

/-- Maps into a module orthogonal to the source family have unique descended maps. -/
theorem existsUnique_traceQuotientπ_comp_eq (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M ⟶ N) :
    ∃! f : traceQuotient P M ⟶ N, traceQuotientπ P M ≫ f = g :=
  ⟨traceQuotientLift P M N hN g, traceQuotientπ_lift P M N hN g,
    fun f hf ↦ (cancel_epi (traceQuotientπ P M)).1 (by simpa using hf)⟩

/-- The universal Hom equivalence is natural in the source module. -/
theorem traceQuotientHomEquiv_naturality_left {M' : ModuleCat.{v} R}
    (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M' ⟶ M) (f : traceQuotient P M ⟶ N) :
    traceQuotientHomEquiv P M' N hN (traceQuotientMap P g ≫ f) =
      g ≫ traceQuotientHomEquiv P M N hN f := by
  simp

/-- The universal Hom equivalence is natural in a target orthogonal to the family. -/
theorem traceQuotientHomEquiv_naturality_right {N' : ModuleCat.{v} R}
    (hN : ∀ j (f : P j ⟶ N), f = 0) (hN' : ∀ j (f : P j ⟶ N'), f = 0)
    (f : traceQuotient P M ⟶ N) (g : N ⟶ N') :
    traceQuotientHomEquiv P M N' hN' (f ≫ g) =
      traceQuotientHomEquiv P M N hN f ≫ g := by
  simp

/-- A projective member of the source family has no nonzero maps into its trace quotient. -/
theorem hom_traceQuotient_eq_zero (j : ι) [Module.Projective R (P j)]
    (f : P j ⟶ traceQuotient P M) : f = 0 := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (traceQuotientπ P M).hom f.hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_zero, ← hg, ← LinearMap.range_le_ker_iff, ker_traceQuotientπ]
  exact range_le_traceFamily R (fun j ↦ ↥(P j)) M j g

/-- A module already receiving no maps from the family is unchanged by the quotient. -/
noncomputable def traceQuotientIso (hM : ∀ j (f : P j ⟶ M), f = 0) :
    traceQuotient P M ≅ M :=
  ((traceFamily R (fun j ↦ ↥(P j)) M).quotEquivOfEqBot
    ((traceFamily_eq_bot_iff_hom_eq_zero P M).2 hM)).toModuleIso

/-- The inverse comparison is the quotient projection. -/
@[simp]
theorem traceQuotientIso_inv (hM : ∀ j (f : P j ⟶ M), f = 0) :
    (traceQuotientIso P M hM).inv = traceQuotientπ P M := by
  apply ModuleCat.hom_ext
  rw [traceQuotientπ_hom]
  exact Submodule.coe_quotEquivOfEqBot_symm _ _

/-- In a module already orthogonal to the family the comparison cancels the projection. -/
@[reassoc (attr := simp)]
theorem traceQuotientπ_iso_hom (hM : ∀ j (f : P j ⟶ M), f = 0) :
    traceQuotientπ P M ≫ (traceQuotientIso P M hM).hom = 𝟙 M := by
  rw [← traceQuotientIso_inv P M hM, Iso.inv_hom_id]

end TauCeti.Module
