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

For a family `P` of left modules, `TauCeti.Module.traceFamily P M` is the sum of their
traces in `M`. The quotient is functorial in `M`. Maps into a module receiving no maps
from the family factor uniquely through this quotient, without any projectivity assumption.

If a member of the family is projective, it has no nonzero maps into the quotient: lift
such a map through the quotient projection and use the defining trace to kill the lift.
For a projective family this proves that the construction is the largest quotient receiving
no maps from that family. The standard quotients of StratifiedAlgebras S0.2 use the family
of excluded projectives. The universal Hom equivalence is additive over an arbitrary ring;
it does not assert linearity over a noncommutative coefficient ring.
-/

public section

open CategoryTheory

namespace TauCeti.Module

universe u v w

variable {R : Type u} [Ring R] {ι : Type w}
  (P : ι → ModuleCat.{v} R) (M : ModuleCat.{v} R)

/-- The sum of the traces in `M` of the members of a family. -/
noncomputable def traceFamily : Submodule R M :=
  ⨆ j, trace R (P j) M

/-- The range of a map from a member of the family lies in its family trace. -/
theorem range_le_traceFamily (j : ι) (f : P j →ₗ[R] M) :
    LinearMap.range f ≤ traceFamily P M :=
  (range_le_trace f).trans (le_iSup (fun j ↦ trace R (P j) M) j)

/-- A map kills a family trace exactly when it kills every map from that family. -/
theorem traceFamily_le_ker_iff (N : ModuleCat.{v} R) (g : M ⟶ N) :
    traceFamily P M ≤ LinearMap.ker g.hom ↔ ∀ j (f : P j ⟶ M), f ≫ g = 0 := by
  simp only [traceFamily, iSup_le_iff, trace_le_ker_iff]
  exact ⟨fun h j f ↦ ModuleCat.hom_ext (h j f.hom),
    fun h j f ↦ congrArg ModuleCat.Hom.hom (h j (ModuleCat.ofHom f))⟩

/-- The family trace is zero exactly when every morphism from the family is zero. -/
theorem traceFamily_eq_bot_iff :
    traceFamily P M = ⊥ ↔ ∀ j (f : P j ⟶ M), f = 0 := by
  simp only [traceFamily, iSup_eq_bot, trace_eq_bot_iff]
  exact ⟨fun h j f ↦ ModuleCat.hom_ext (h j f.hom),
    fun h j f ↦ congrArg ModuleCat.Hom.hom (h j (ModuleCat.ofHom f))⟩

variable {M} {N : ModuleCat.{v} R}

/-- Morphisms carry a family trace into the corresponding trace in the target. -/
theorem traceFamily_map_le (f : M ⟶ N) :
    (traceFamily P M).map f.hom ≤ traceFamily P N := by
  rw [traceFamily, Submodule.map_iSup]
  exact iSup_le fun j ↦ (map_trace_le f.hom).trans
    (le_iSup (fun j ↦ trace R (P j) N) j)

/-- An isomorphism of targets carries a family trace onto the corresponding family trace. -/
theorem map_traceFamily_iso (e : M ≅ N) :
    (traceFamily P M).map e.hom.hom = traceFamily P N := by
  simp only [traceFamily, Submodule.map_iSup]
  exact iSup_congr fun j ↦ map_trace_linearEquiv e.toLinearEquiv

variable (M)

/-- Isomorphic source families define the same trace in every target. -/
theorem traceFamily_congr {P' : ι → ModuleCat.{v} R} (e : ∀ j, P j ≅ P' j) :
    traceFamily P M = traceFamily P' M := by
  unfold traceFamily
  exact iSup_congr fun j ↦ trace_eq_of_linearEquiv (e j).toLinearEquiv

/-- A surjective reindexing, possibly repeating sources, does not change the family trace. -/
theorem traceFamily_comp_of_surjective {κ : Type*} (e : κ → ι) (he : Function.Surjective e) :
    traceFamily (P ∘ e) M = traceFamily P M := by
  exact he.iSup_comp (fun j ↦ trace R (P j) M)

/-- The quotient by the traces of a family, on the native module-category carrier. -/
noncomputable abbrev traceQuotient : ModuleCat.{v} R :=
  ModuleCat.of R (M ⧸ traceFamily P M)

/-- The canonical projection onto the quotient by a family trace. -/
noncomputable def traceQuotientπ : M ⟶ traceQuotient P M :=
  ModuleCat.ofHom (traceFamily P M).mkQ

/-- The underlying map of the trace-quotient projection is the native quotient map. -/
@[simp]
theorem traceQuotientπ_hom : (traceQuotientπ P M).hom = (traceFamily P M).mkQ := by
  rfl

/-- The trace-quotient projection is an epimorphism. -/
instance : Epi (traceQuotientπ P M) :=
  (ModuleCat.epi_iff_surjective _).2 (traceFamily P M).mkQ_surjective

variable {M}

/-- The map of trace quotients induced by a module morphism. -/
noncomputable def traceQuotientMap (f : M ⟶ N) : traceQuotient P M ⟶ traceQuotient P N :=
  ModuleCat.ofHom ((traceFamily P M).mapQ (traceFamily P N) f.hom
    ((Submodule.map_le_iff_le_comap).1 (traceFamily_map_le P f)))

/-- The induced map commutes with the trace-quotient projections. -/
@[reassoc (attr := simp)]
theorem traceQuotientπ_map (f : M ⟶ N) :
    traceQuotientπ P M ≫ traceQuotientMap P f = f ≫ traceQuotientπ P N :=
  ModuleCat.hom_ext (Submodule.mapQ_mkQ _ _ _
    (h := Submodule.map_le_iff_le_comap.1 (traceFamily_map_le P f)))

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

/-- Quotienting by the traces of a fixed family is an endofunctor of the module category. -/
noncomputable def traceQuotientFunctor : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj := traceQuotient P
  map := traceQuotientMap P
  map_id _ := traceQuotientMap_id P
  map_comp f g := traceQuotientMap_comp P f g

/-- The trace-quotient functor is additive. -/
instance : (traceQuotientFunctor P).Additive where
  map_add {X Y} {f g} := by
    change traceQuotientMap P (f + g) = traceQuotientMap P f + traceQuotientMap P g
    apply (cancel_epi (traceQuotientπ P _)).1
    simp only [Preadditive.comp_add, traceQuotientπ_map, Preadditive.add_comp]

/-- Quotient projections form a natural transformation from the identity functor. -/
noncomputable def traceQuotientProjection : 𝟭 (ModuleCat.{v} R) ⟶ traceQuotientFunctor P where
  app := traceQuotientπ P
  naturality _ _ f := (traceQuotientπ_map P f).symm

variable (M N)

/-- Every map into a module receiving no maps from the family descends to the trace quotient. -/
noncomputable def traceQuotientLift (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M ⟶ N) :
    traceQuotient P M ⟶ N :=
  ModuleCat.ofHom ((traceFamily P M).liftQ g.hom
    ((traceFamily_le_ker_iff P M N g).2 fun j f ↦ hN j (f ≫ g)))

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

/-- Maps into a module orthogonal to the source family have unique descended maps. -/
theorem existsUnique_traceQuotientLift (hN : ∀ j (f : P j ⟶ N), f = 0) (g : M ⟶ N) :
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
    (traceFamily P M).mkQ f.hom (traceFamily P M).mkQ_surjective
  apply ModuleCat.hom_ext
  change f.hom = 0
  rw [← hg, ← LinearMap.range_le_ker_iff, Submodule.ker_mkQ]
  exact range_le_traceFamily P M j g

/-- A module already receiving no maps from the family is unchanged by the quotient. -/
noncomputable def traceQuotientIso (hM : ∀ j (f : P j ⟶ M), f = 0) :
    traceQuotient P M ≅ M :=
  ((traceFamily P M).quotEquivOfEqBot ((traceFamily_eq_bot_iff P M).2 hM)).toModuleIso

/-- The isomorphism on an already orthogonal module is inverse to the quotient projection. -/
@[simp]
theorem traceQuotientπ_iso_hom (hM : ∀ j (f : P j ⟶ M), f = 0) :
    traceQuotientπ P M ≫ (traceQuotientIso P M hM).hom = 𝟙 M := by
  ext x
  rfl

end TauCeti.Module
