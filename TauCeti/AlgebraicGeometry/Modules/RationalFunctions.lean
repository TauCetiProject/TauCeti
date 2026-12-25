/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# The sheaf of rational functions on an integral scheme

Mathlib defines the function field `X.functionField` of an irreducible scheme as the stalk of
its structure sheaf at the generic point, but it does not organize the rational functions into a
sheaf on `X`. On an integral scheme the sheaf of total quotient rings is the constant sheaf with
value `K(X)`, and the constant sheaf with value the stalk at the generic point is the pushforward
of the structure sheaf along the canonical morphism `Spec K(X) ⟶ X`: that morphism hits exactly
the generic point, and on an irreducible space an open subset contains the generic point as soon
as it is nonempty. This file takes that pushforward as the definition, which makes the sheaf
condition and the `𝒪_X`-module structure automatic.

## Main declarations

* `TauCeti.AlgebraicGeometry.Scheme.germ_smul_functionField`, which says that a function on a
  nonempty open subset of an irreducible scheme acts on the function field through its germ at
  any of its points;
* `TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsRing`, the sheaf `𝒦_X` as a sheaf of
  commutative rings, `TauCeti.AlgebraicGeometry.Scheme.rationalFunctions`, its underlying
  `𝒪_X`-module sheaf, and `TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsSectionsEquiv`,
  the canonical identification of their sections;
* `TauCeti.AlgebraicGeometry.Scheme.toRationalFunctionsRing` and
  `TauCeti.AlgebraicGeometry.Scheme.toRationalFunctions`, the canonical morphisms from `𝒪_X`
  as ring and module sheaves, respectively;
* `TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsRingEquiv`, the identification of the
  ring of sections over a nonempty open subset with `K(X)`, compatible with restriction maps,
  together with the constant-sheaf statements it gives for the ring sheaf,
  `TauCeti.AlgebraicGeometry.Scheme.isIso_rationalFunctionsRing_map` and
  `TauCeti.AlgebraicGeometry.Scheme.subsingleton_rationalFunctionsRing`;
* `TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsEquiv`, the identification
  `Γ(𝒦_X, U) ≃ₗ[Γ(X, U)] K(X)` of its sections over a nonempty open subset with the function
  field, `TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsEquiv_map`, the compatibility of
  these identifications with the restriction maps, and the two statements which say that `𝒦_X`
  really is the constant sheaf: `TauCeti.AlgebraicGeometry.Scheme.isIso_rationalFunctions_map`,
  the restriction maps between nonempty open subsets are isomorphisms, and
  `TauCeti.AlgebraicGeometry.Scheme.subsingleton_rationalFunctions`, the sections over an empty
  open subset vanish; together these give
  `TauCeti.AlgebraicGeometry.Scheme.isFlasque_rationalFunctions`;
* `TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsHom`, the morphism extending compatible
  linear maps on nonempty opens, with its computation rule `rationalFunctionsHom_app` and
  injectivity criterion `rationalFunctionsHom_app_injective`;
* `TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsMul`, multiplication by a rational function
  as an endomorphism of `𝒦_X`, obtained by pushing forward multiplication by the corresponding
  global function on `Spec K(X)`; `rationalFunctionsEquiv_rationalFunctionsMul_app` identifies it
  with multiplication on sections, `rationalFunctionsMul_zero` says multiplication by `0` is zero,
  and `rationalFunctionsMul_mul` and `rationalFunctionsMul_one` make it multiplicative, so that
  multiplying by a unit is an automorphism of `𝒦_X` (`rationalFunctionsMul_comp_inv` and
  `rationalFunctionsMul_inv_comp`);
* the module morphism `TauCeti.AlgebraicGeometry.Scheme.toRationalFunctions` is
  `X.germToFunctionField` on sections
  (`TauCeti.AlgebraicGeometry.Scheme.rationalFunctionsEquiv_toRationalFunctions_app`), is
  injective on sections over every open subset of an integral scheme
  (`TauCeti.AlgebraicGeometry.Scheme.toRationalFunctions_app_injective`), and is therefore a
  monomorphism;
* `TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range`: a
  rational function lying in the local ring at every point of a nonempty open subset `U` is
  regular on `U`, and
  `TauCeti.AlgebraicGeometry.Scheme.isSMulRegular_iff_germToFunctionField_ne_zero`: a section on a
  nonempty open is a nonzerodivisor iff its image in the function field is nonzero.

The sheaf `𝒪_X(D)` attached to a Weil divisor is the submodule of `𝒦_X` cut out by an order
bound; it is built in `TauCeti/AlgebraicGeometry/WeilDivisor/Scheme/Sheaf.lean`, and the
multiplication endomorphisms above are what make it depend only on the divisor class of `D`.

Cartier divisors are the global sections of `𝒦_X^*/𝒪_X^*`, and the line bundle `𝒪_X(D)` attached
to a divisor is a subsheaf of `𝒦_X`; both need the sheaf `𝒦_X` and the inclusion `𝒪_X ⟶ 𝒦_X`
built here. On an integral scheme the sheaf of total quotient rings agrees
with this constant sheaf, so no generality is lost at that stage.

No formalization is vendored. The construction reuses Mathlib's `Scheme.functionField`,
`Scheme.germToFunctionField`, `Scheme.fromSpecStalk` with its computation of the closed point, of
the range and of the maps on sections, `Scheme.ΓSpecIso`, `Scheme.Modules.pushforward` and
`SheafOfModules.unitToPushforwardObjUnit`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite

open _root_.AlgebraicGeometry.Scheme (fromSpecFunctionField fromSpecFunctionField_preimage)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace Scheme

variable (X : Scheme.{u}) [IrreducibleSpace X]

variable {X}

/-- A function on a nonempty open subset `U` acts on the function field through its germ at any
point of `U`. -/
theorem germ_smul_functionField {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) (r : Γ(X, U))
    (f : X.functionField) : X.presheaf.germ U x hx r • f = r • f := by
  rw [Algebra.smul_def, Algebra.smul_def, Scheme.algebraMap_germ_eq_germToFunctionField,
    RingHom.algebraMap_toAlgebra]

instance instUniqueSpecFunctionField (X : Scheme.{u}) [IrreducibleSpace X] :
    Unique (Spec X.functionField) where
  default := IsLocalRing.closedPoint X.functionField
  uniq p := by
    -- The morphism `Spec 𝒪_{X, x} ⟶ X` is a preimmersion, hence injective on points, and its
    -- range consists of the points specializing to `x`. Only the generic point of an irreducible
    -- space specializes to the generic point, so the source has a single point.
    refine (X.fromSpecStalk (genericPoint X)).isEmbedding.injective ?_
    refine Eq.trans ?_ Scheme.fromSpecStalk_closedPoint.symm
    have hmem : X.fromSpecStalk (genericPoint X) p ∈
        Set.range (X.fromSpecStalk (genericPoint X)) := ⟨p, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem
    have hclosure : closure ({genericPoint X} : Set X) ⊆
        closure ({X.fromSpecStalk (genericPoint X) p} : Set X) :=
      specializes_iff_closure_subset.mp hmem
    rw [genericPoint_closure] at hclosure
    exact ((genericPoint_spec X).eq (Set.univ_subset_iff.mp hclosure)).symm

/-- The sheaf of commutative rings underlying the rational-function sheaf: the pushforward of
the structure sheaf of `Spec K(X)` along `fromSpecFunctionField`. -/
def rationalFunctionsRing (X : Scheme.{u}) [IrreducibleSpace X] :
    TopCat.Sheaf CommRingCat X :=
  (TopCat.Sheaf.pushforward CommRingCat (fromSpecFunctionField X).base).obj
    (Spec X.functionField).sheaf

/-- The canonical morphism of sheaves of rings `𝒪_X ⟶ 𝒦_X`. -/
def toRationalFunctionsRing (X : Scheme.{u}) [IrreducibleSpace X] :
    X.sheaf ⟶ rationalFunctionsRing X where
  hom := (fromSpecFunctionField X).c

/-- The sheaf `𝒦_X` of rational functions on an integral scheme `X`: the constant sheaf with
value the function field, realized as the pushforward of the structure sheaf of `Spec K(X)`
along `AlgebraicGeometry.Scheme.fromSpecFunctionField`. -/
def rationalFunctions (X : Scheme.{u}) [IrreducibleSpace X] : X.Modules :=
  (Scheme.Modules.pushforward (fromSpecFunctionField X)).obj (SheafOfModules.unit _)

/-- The module sheaf and ring sheaf constructions of `𝒦_X` have canonically identified
sections. Their underlying additive presheaves are definitionally equal because both constructions
use Mathlib's pushforward of the structure sheaf. -/
def rationalFunctionsSectionsEquiv (X : Scheme.{u}) [IrreducibleSpace X] (U : X.Opens) :
    (Γ(rationalFunctions X, U) : Type u) ≃+
      ((rationalFunctionsRing X).presheaf.obj (.op U) : Type u) :=
  AddEquiv.refl _

/-- The identification between module-sheaf and ring-sheaf sections commutes with restriction
maps. -/
@[simp]
theorem rationalFunctionsSectionsEquiv_map {U V : X.Opens} (i : U ⟶ V)
    (s : Γ(rationalFunctions X, V)) :
    rationalFunctionsSectionsEquiv X U ((rationalFunctions X).presheaf.map i.op s) =
      (rationalFunctionsRing X).presheaf.map i.op (rationalFunctionsSectionsEquiv X V s) :=
  by
    unfold rationalFunctionsSectionsEquiv rationalFunctions rationalFunctionsRing
    rfl

private def functionFieldSectionsIso (U : X.Opens) [Nonempty U] :
    Γ(Spec X.functionField, (fromSpecFunctionField X) ⁻¹ᵁ U) ≅ X.functionField :=
  ((Spec X.functionField).presheaf.mapIso
    (eqToIso (fromSpecFunctionField_preimage X U)).op).symm ≪≫ Scheme.ΓSpecIso X.functionField

/-- The sections of the ring sheaf `𝒦_X` over a nonempty open subset are the function field,
as commutative rings. -/
def rationalFunctionsRingEquiv (U : X.Opens) [Nonempty U] :
    ((rationalFunctionsRing X).presheaf.obj (.op U) : Type u) ≃+* X.functionField :=
  (functionFieldSectionsIso U).commRingCatIsoToRingEquiv

private theorem app_comp_functionFieldSectionsIso (U : X.Opens) [Nonempty U] :
    (fromSpecFunctionField X).app U ≫ (functionFieldSectionsIso U).hom =
      X.germToFunctionField U := by
  rw [_root_.AlgebraicGeometry.Scheme.fromSpecFunctionField_app, functionFieldSectionsIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [← Functor.map_comp_assoc,
    Subsingleton.elim ((homOfLE le_top).op ≫
      (eqToIso (fromSpecFunctionField_preimage X U)).op.inv) (𝟙 _)]
  simp

private theorem map_comp_functionFieldSectionsIso {U V : X.Opens} [Nonempty U] [Nonempty V]
    (i : U ⟶ V) :
    (Spec X.functionField).presheaf.map
        ((Opens.map (fromSpecFunctionField X).base).map i).op ≫
      (functionFieldSectionsIso U).hom = (functionFieldSectionsIso V).hom := by
  rw [functionFieldSectionsIso, functionFieldSectionsIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Functor.map_comp_assoc,
    Subsingleton.elim (((Opens.map (fromSpecFunctionField X).base).map i).op ≫
      (eqToIso (fromSpecFunctionField_preimage X U)).op.inv)
      (eqToIso (fromSpecFunctionField_preimage X V)).op.inv]

/-- The ring equivalences identifying sections of `𝒦_X` with the function field commute with
restriction maps. -/
@[simp]
theorem rationalFunctionsRingEquiv_map {U V : X.Opens} [Nonempty U] [Nonempty V] (i : U ⟶ V)
    (s : (rationalFunctionsRing X).presheaf.obj (.op V)) :
    rationalFunctionsRingEquiv U ((rationalFunctionsRing X).presheaf.map i.op s) =
      rationalFunctionsRingEquiv V s := by
  unfold rationalFunctionsRing at s ⊢
  -- The presheaf of a pushforward evaluates on `U` as the source presheaf evaluates on its
  -- preimage. This normalization exposes that documented pushforward computation so that
  -- `map_comp_functionFieldSectionsIso` applies.
  change (functionFieldSectionsIso U).hom
    ((Spec X.functionField).presheaf.map
      ((Opens.map (fromSpecFunctionField X).base).map i).op
        (id s : Γ(Spec X.functionField, (fromSpecFunctionField X) ⁻¹ᵁ V))) =
          (functionFieldSectionsIso V).hom s
  rw [← CategoryTheory.ConcreteCategory.comp_apply, map_comp_functionFieldSectionsIso]
  rfl

/-- The sections of `𝒦_X` over a nonempty open subset `U` are the function field, as a module
over the functions on `U`. -/
def rationalFunctionsEquiv (U : X.Opens) [Nonempty U] :
    Γ(rationalFunctions X, U) ≃ₗ[Γ(X, U)] X.functionField :=
  { rationalFunctionsRingEquiv U with
    map_smul' r s := by
      -- The action of `Γ(X, U)` on the pushforward is multiplication after applying the map on
      -- sections, so multiplicativity of the identification reduces this to
      -- `app_comp_functionFieldSectionsIso`.
      -- The module-sheaf section type is definitionally the carrier of the corresponding
      -- pushforward ring section, which is the form used by that comparison lemma.
      change (functionFieldSectionsIso U).hom (r • s) =
        r • (functionFieldSectionsIso U).hom s
      have h : (functionFieldSectionsIso U).hom (r • s) =
          (functionFieldSectionsIso U).hom ((fromSpecFunctionField X).app U r *
            (id s : Γ(Spec X.functionField, (fromSpecFunctionField X) ⁻¹ᵁ U))) := rfl
      rw [h, map_mul, ← CategoryTheory.ConcreteCategory.comp_apply,
        app_comp_functionFieldSectionsIso, Algebra.smul_def]
      rfl
  }

/-- The module-sheaf identification with the function field is the ring-sheaf identification
transported across `rationalFunctionsSectionsEquiv`. -/
theorem rationalFunctionsEquiv_apply (U : X.Opens) [Nonempty U]
    (s : Γ(rationalFunctions X, U)) :
    rationalFunctionsEquiv U s =
      rationalFunctionsRingEquiv U (rationalFunctionsSectionsEquiv X U s) :=
  by
    unfold rationalFunctionsEquiv rationalFunctionsSectionsEquiv
    rfl

/-- The identifications of the sections of `𝒦_X` with the function field are compatible with the
restriction maps: `𝒦_X` is the constant sheaf. -/
@[simp]
theorem rationalFunctionsEquiv_map {U V : X.Opens} [Nonempty U] [Nonempty V] (i : U ⟶ V)
    (s : Γ(rationalFunctions X, V)) :
    rationalFunctionsEquiv U ((rationalFunctions X).presheaf.map i.op s) =
      rationalFunctionsEquiv V s := by
  rw [rationalFunctionsEquiv_apply, rationalFunctionsSectionsEquiv_map,
    rationalFunctionsRingEquiv_map, rationalFunctionsEquiv_apply]

section Hom

variable (M : X.Modules)
  (app : ∀ (U : X.Opens) [Nonempty U],
    M.val.obj (op U) ⟶ (rationalFunctions X).val.obj (op U))
  (happ : ∀ {U V : X.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U) (s : Γ(M, U)),
    app V (M.presheaf.map i.op s) = (rationalFunctions X).presheaf.map i.op (app U s))

/-- Compatible linear maps to rational functions on nonempty opens extend to a morphism of
module sheaves. On the empty open the component is the unique map to the zero module. -/
def rationalFunctionsHom : M ⟶ rationalFunctions X := by
  classical
  refine
    { val :=
      { app := fun U ↦ if hU : Nonempty U.unop then
          letI := hU
          app U.unop
        else 0
        naturality := ?_ } }
  intro U V i
  by_cases hV : Nonempty V.unop
  · let := hV
    have hU : Nonempty U.unop := ⟨⟨(Classical.choice hV).val,
      i.unop.le (Classical.choice hV).property⟩⟩
    let := hU
    simp only [dite_eq_left hU, dite_eq_left hV]
    ext s
    exact happ i.unop s
  · ext s
    exact TopCat.Presheaf.section_ext
      ⟨(rationalFunctions X).presheaf, (rationalFunctions X).isSheaf⟩
      V.unop _ _ fun x hx ↦ (hV ⟨⟨x, hx⟩⟩).elim

/-- The extension agrees with the supplied linear map on every nonempty open. -/
@[simp]
theorem rationalFunctionsHom_app (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
    (rationalFunctionsHom M app happ).app U s = app U s := by
  simp only [rationalFunctionsHom, Scheme.Modules.Hom.app,
    dite_eq_left (inferInstance : Nonempty U)]
  rfl

/-- Injectivity on nonempty opens implies injectivity of the extended morphism on all opens. -/
theorem rationalFunctionsHom_app_injective
    (hinj : ∀ (U : X.Opens) [Nonempty U], Function.Injective (app U)) (U : X.Opens) :
    Function.Injective ((rationalFunctionsHom M app happ).app U) := by
  intro s s' h
  by_cases hU : Nonempty U
  · let := hU
    rw [rationalFunctionsHom_app, rationalFunctionsHom_app] at h
    exact hinj U h
  · exact TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩
      U s s' fun x hx ↦ (hU ⟨⟨x, hx⟩⟩).elim

end Hom

/-- The restriction maps of `𝒦_X` to a nonempty open subset are bijective. -/
theorem rationalFunctions_map_bijective {U V : X.Opens} [Nonempty U] (i : U ⟶ V) :
    Function.Bijective ((rationalFunctions X).presheaf.map i.op) := by
  have : Nonempty V :=
    ⟨⟨(Classical.arbitrary U : U).val, leOfHom i (Classical.arbitrary U : U).property⟩⟩
  constructor
  · intro a b hab
    refine (rationalFunctionsEquiv V).injective ?_
    rw [← rationalFunctionsEquiv_map i a, ← rationalFunctionsEquiv_map i b, hab]
  · intro t
    refine ⟨(rationalFunctionsEquiv V).symm (rationalFunctionsEquiv U t), ?_⟩
    refine (rationalFunctionsEquiv U).injective ?_
    rw [rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply]

/-- The restriction maps of `𝒦_X` to a nonempty open subset are isomorphisms. -/
instance isIso_rationalFunctions_map {U V : X.Opens} [Nonempty U] (i : U ⟶ V) :
    IsIso ((rationalFunctions X).presheaf.map i.op) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (rationalFunctions_map_bijective i)

/-- The restriction maps of the ring sheaf `𝒦_X` to a nonempty open subset are bijective. -/
theorem rationalFunctionsRing_map_bijective {U V : X.Opens} [Nonempty U] (i : U ⟶ V) :
    Function.Bijective ((rationalFunctionsRing X).presheaf.map i.op) := by
  have h : ⇑((rationalFunctionsRing X).presheaf.map i.op) =
      rationalFunctionsSectionsEquiv X U ∘ (rationalFunctions X).presheaf.map i.op ∘
        (rationalFunctionsSectionsEquiv X V).symm := by
    funext s
    rw [Function.comp_apply, Function.comp_apply, rationalFunctionsSectionsEquiv_map,
      AddEquiv.apply_symm_apply]
  rw [h]
  exact (rationalFunctionsSectionsEquiv X U).bijective.comp
    ((rationalFunctions_map_bijective i).comp (rationalFunctionsSectionsEquiv X V).symm.bijective)

/-- The restriction maps of the ring sheaf `𝒦_X` to a nonempty open subset are
isomorphisms. -/
instance isIso_rationalFunctionsRing_map {U V : X.Opens} [Nonempty U] (i : U ⟶ V) :
    IsIso ((rationalFunctionsRing X).presheaf.map i.op) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (rationalFunctionsRing_map_bijective i)

/-- The sheaf `𝒦_X` has no nonzero sections over an empty open subset. -/
theorem subsingleton_rationalFunctions (U : X.Opens) (hU : U = ⊥) :
    Subsingleton Γ(rationalFunctions X, U) := by
  subst hU
  have h : (fromSpecFunctionField X) ⁻¹ᵁ (⊥ : X.Opens) = ⊥ := by simp
  have : Subsingleton Γ(Spec X.functionField,
      (fromSpecFunctionField X) ⁻¹ᵁ (⊥ : X.Opens)) := by rw [h]; infer_instance
  exact this

/-- The ring sheaf `𝒦_X` has no nonzero sections over an empty open subset. -/
theorem subsingleton_rationalFunctionsRing (U : X.Opens) (hU : U = ⊥) :
    Subsingleton ((rationalFunctionsRing X).presheaf.obj (.op U)) :=
  haveI := subsingleton_rationalFunctions U hU
  (rationalFunctionsSectionsEquiv X U).symm.injective.subsingleton

/-- The sheaf `𝒦_X` of rational functions on an irreducible scheme is flasque: its restriction
maps between nonempty open subsets are bijective, and its sections over the empty open subset
vanish. -/
instance isFlasque_rationalFunctions : (rationalFunctions X).presheaf.IsFlasque where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    by_cases hV : V.unop = ⊥
    · have := subsingleton_rationalFunctions (X := X) V.unop hV
      exact fun t ↦ ⟨0, Subsingleton.elim _ _⟩
    · have hV := (Opens.ne_bot_iff_nonempty _).mp hV
      have : Nonempty V.unop := hV.to_subtype
      have : Nonempty U.unop := (hV.mono (leOfHom i.unop)).to_subtype
      exact (rationalFunctions_map_bijective (X := X) i.unop).surjective

/-- The canonical morphism `𝒪_X ⟶ 𝒦_X`; it is an inclusion when `X` is integral, by
`toRationalFunctions_app_injective`. -/
def toRationalFunctions (X : Scheme.{u}) [IrreducibleSpace X] :
    @Quiver.Hom X.Modules _ (SheafOfModules.unit X.ringCatSheaf) (rationalFunctions X) :=
  SheafOfModules.unitToPushforwardObjUnit (fromSpecFunctionField X).toRingCatSheafHom

/-- The morphisms of ring sheaves and module sheaves `𝒪_X ⟶ 𝒦_X` agree on sections. -/
@[simp]
theorem toRationalFunctionsRing_app (U : X.Opens) (r : Γ(X, U)) :
    rationalFunctionsSectionsEquiv X U (Scheme.Modules.Hom.app (toRationalFunctions X) U r) =
      (toRationalFunctionsRing X).hom.app (.op U) r := by
  exact SheafOfModules.unitToPushforwardObjUnit_val_app_apply
    (fromSpecFunctionField X).toRingCatSheafHom (X := .op U) r

/-- On a nonempty open subset, the inclusion `𝒪_X ⟶ 𝒦_X` is the germ map to the function
field. -/
@[simp]
theorem rationalFunctionsEquiv_toRationalFunctions_app (U : X.Opens) [Nonempty U]
    (r : Γ(X, U)) :
    rationalFunctionsEquiv U (Scheme.Modules.Hom.app (toRationalFunctions X) U r) =
      X.germToFunctionField U r := by
  exact ConcreteCategory.congr_hom (app_comp_functionFieldSectionsIso U) r

/-- The inclusion `𝒪_X ⟶ 𝒦_X` commutes with the restriction maps. -/
theorem toRationalFunctions_app_map {U V : X.Opens} (i : V ⟶ U) (r : Γ(X, U)) :
    Scheme.Modules.Hom.app (toRationalFunctions X) V (X.presheaf.map i.op r) =
      (rationalFunctions X).presheaf.map i.op
        (Scheme.Modules.Hom.app (toRationalFunctions X) U r) :=
  PresheafOfModules.naturality_apply (toRationalFunctions X).val i.op r

/-- A morphism `M ⟶ 𝒦_X` sends the multiple `r • s` of a section `s` over a nonempty open subset to
the product of the germ of `r` in the function field and the rational function given by `s`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.rationalFunctionsEquiv_app_smul
    {M : X.Modules} (φ : M ⟶ rationalFunctions X) {U : X.Opens} [Nonempty U] (r : Γ(X, U))
    (s : Γ(M, U)) :
    rationalFunctionsEquiv U (Scheme.Modules.Hom.app φ U (r • s)) =
      X.germToFunctionField U r * rationalFunctionsEquiv U (Scheme.Modules.Hom.app φ U s) := by
  rw [Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]

/-- A morphism from the structure sheaf to rational functions is multiplication by the
rational function obtained by evaluating the global section `1`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.Hom.rationalFunctionsEquiv_app_unit
    (φ : @Quiver.Hom X.Modules _ (SheafOfModules.unit X.ringCatSheaf) (rationalFunctions X))
    (U : X.Opens) [Nonempty U] (a : Γ(X, U)) :
    rationalFunctionsEquiv U (Scheme.Modules.Hom.app φ U a) =
      X.germToFunctionField U a *
        rationalFunctionsEquiv ⊤ (Scheme.Modules.Hom.app φ ⊤ (1 : Γ(X, ⊤))) := by
  have hnat := φ.mapPresheaf.naturality_apply (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(X, ⊤))
  -- The unit module's restrictions and scalar action are those of the structure sheaf.
  have hres : Scheme.Modules.Hom.app φ U (1 : Γ(X, U)) =
      (rationalFunctions X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Scheme.Modules.Hom.app φ ⊤ (1 : Γ(X, ⊤))) := by
    change Scheme.Modules.Hom.app φ U (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op 1) =
      (rationalFunctions X).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Scheme.Modules.Hom.app φ ⊤ (1 : Γ(X, ⊤))) at hnat
    simpa only [map_one] using hnat
  calc
    _ = rationalFunctionsEquiv U (a • Scheme.Modules.Hom.app φ U (1 : Γ(X, U))) := by
      have h := Scheme.Modules.Hom.app_smul φ a (1 : Γ(X, U))
      -- Scalar multiplication on the unit module is multiplication of regular functions.
      change Scheme.Modules.Hom.app φ U (a * (1 : Γ(X, U)) : Γ(X, U)) =
        a • Scheme.Modules.Hom.app φ U (1 : Γ(X, U)) at h
      rw [mul_one] at h
      exact congrArg (rationalFunctionsEquiv U) h
    _ = _ := by
      rw [map_smul, hres, rationalFunctionsEquiv_map, Algebra.smul_def,
        RingHom.algebraMap_toAlgebra]

section SectionsMul

/-- The action of a regular function on a section of `𝒦_X` is multiplication in the ring of
sections of `𝒦_X` by the image of that function. -/
theorem rationalFunctionsSectionsEquiv_smul (U : X.Opens) (r : Γ(X, U))
    (s : Γ(rationalFunctions X, U)) :
    rationalFunctionsSectionsEquiv X U (r • s) =
      (toRationalFunctionsRing X).hom.app (.op U) r * rationalFunctionsSectionsEquiv X U s :=
  (rfl)

variable (X) in
/-- Multiplication of two sections of `𝒦_X` over an open subset, as a bilinear map over the
regular functions there.

The product is computed in the ring of sections of the sheaf of rings underlying `𝒦_X`; over a
nonempty open subset it is multiplication in the function field, by
`rationalFunctionsEquiv_mulBilin`. -/
def rationalFunctionsMulBilin (U : X.Opens) :
    Γ(rationalFunctions X, U) →ₗ[Γ(X, U)] Γ(rationalFunctions X, U) →ₗ[Γ(X, U)]
      Γ(rationalFunctions X, U) :=
  LinearMap.mk₂ Γ(X, U)
    (fun s t ↦ (rationalFunctionsSectionsEquiv X U).symm
      (rationalFunctionsSectionsEquiv X U s * rationalFunctionsSectionsEquiv X U t))
    (fun s s' t ↦ (rationalFunctionsSectionsEquiv X U).injective (by simp [add_mul]))
    (fun r s t ↦ (rationalFunctionsSectionsEquiv X U).injective (by
      simp [rationalFunctionsSectionsEquiv_smul, mul_assoc]))
    (fun s t t' ↦ (rationalFunctionsSectionsEquiv X U).injective (by simp [mul_add]))
    (fun r s t ↦ (rationalFunctionsSectionsEquiv X U).injective (by
      simp [rationalFunctionsSectionsEquiv_smul, mul_left_comm]))

/-- The product of two sections of `𝒦_X` is their product in the ring of sections. -/
@[simp]
theorem rationalFunctionsSectionsEquiv_mulBilin (U : X.Opens)
    (s t : Γ(rationalFunctions X, U)) :
    rationalFunctionsSectionsEquiv X U (rationalFunctionsMulBilin X U s t) =
      rationalFunctionsSectionsEquiv X U s * rationalFunctionsSectionsEquiv X U t := by
  simp [rationalFunctionsMulBilin]

/-- Over a nonempty open subset, the product of two sections of `𝒦_X` is their product in the
function field. -/
@[simp]
theorem rationalFunctionsEquiv_mulBilin (U : X.Opens) [Nonempty U]
    (s t : Γ(rationalFunctions X, U)) :
    rationalFunctionsEquiv U (rationalFunctionsMulBilin X U s t) =
      rationalFunctionsEquiv U s * rationalFunctionsEquiv U t := by
  rw [rationalFunctionsEquiv_apply, rationalFunctionsSectionsEquiv_mulBilin, map_mul,
    rationalFunctionsEquiv_apply, rationalFunctionsEquiv_apply]

/-- Multiplying a section of `𝒦_X` by the image of a regular function is the action of that
function on the section. -/
@[simp]
theorem rationalFunctionsMulBilin_toRationalFunctions_app (U : X.Opens) (r : Γ(X, U))
    (s : Γ(rationalFunctions X, U)) :
    rationalFunctionsMulBilin X U
        (Scheme.Modules.Hom.app (toRationalFunctions X) U r) s = r • s := by
  apply (rationalFunctionsSectionsEquiv X U).injective
  rw [rationalFunctionsSectionsEquiv_mulBilin, toRationalFunctionsRing_app,
    rationalFunctionsSectionsEquiv_smul]

/-- Multiplication of sections of `𝒦_X` commutes with the restriction maps. -/
@[simp]
theorem rationalFunctionsMulBilin_map {U V : X.Opens} (i : V ⟶ U)
    (s t : Γ(rationalFunctions X, U)) :
    (rationalFunctions X).presheaf.map i.op (rationalFunctionsMulBilin X U s t) =
      rationalFunctionsMulBilin X V ((rationalFunctions X).presheaf.map i.op s)
        ((rationalFunctions X).presheaf.map i.op t) := by
  apply (rationalFunctionsSectionsEquiv X V).injective
  rw [rationalFunctionsSectionsEquiv_map, rationalFunctionsSectionsEquiv_mulBilin,
    rationalFunctionsSectionsEquiv_mulBilin, rationalFunctionsSectionsEquiv_map,
    rationalFunctionsSectionsEquiv_map, map_mul]

end SectionsMul

section Mul

variable (X)

/-- Multiplication by a rational function, as an endomorphism of `𝒦_X`.

It is the pushforward along `Spec K(X) ⟶ X` of multiplication by the corresponding global
function on `Spec K(X)`, so no sheaf-theoretic gluing is needed to build it. -/
def rationalFunctionsMul (f : X.functionField) :
    rationalFunctions X ⟶ rationalFunctions X :=
  (Scheme.Modules.pushforward (fromSpecFunctionField X)).map
    (Scheme.Modules.globalSectionsSmul (SheafOfModules.unit _)
      ((rationalFunctionsRingEquiv (X := X) ⊤).symm f))

variable {X}

/-- Multiplication by `f` really is multiplication by `f` on sections. -/
@[simp]
theorem rationalFunctionsEquiv_rationalFunctionsMul_app (f : X.functionField) (U : X.Opens)
    [Nonempty U] (s : Γ(rationalFunctions X, U)) :
    rationalFunctionsEquiv U (Scheme.Modules.Hom.app (rationalFunctionsMul X f) U s) =
      f * rationalFunctionsEquiv U s := by
  -- The pushforward of a scalar multiplication acts on sections over `U` as the scalar
  -- multiplication over the preimage of `U`, which is multiplication in the ring of sections.
  have hval : rationalFunctionsSectionsEquiv X U
      (Scheme.Modules.Hom.app (rationalFunctionsMul X f) U s) =
      (rationalFunctionsRing X).presheaf.map (homOfLE le_top).op
          (rationalFunctionsSectionsEquiv X ⊤ ((rationalFunctionsRingEquiv (X := X) ⊤).symm f)) *
        rationalFunctionsSectionsEquiv X U s :=
    congrArg (rationalFunctionsSectionsEquiv X U)
      (ConcreteCategory.congr_hom (Scheme.Modules.globalSectionsSmul_app
        (SheafOfModules.unit (Spec X.functionField).ringCatSheaf)
        ((rationalFunctionsRingEquiv (X := X) ⊤).symm f) (fromSpecFunctionField X ⁻¹ᵁ U)) s)
  rw [rationalFunctionsEquiv_apply, hval, map_mul, rationalFunctionsRingEquiv_map,
    ← rationalFunctionsEquiv_apply]
  congr 1
  exact (rationalFunctionsRingEquiv (X := X) ⊤).apply_symm_apply f

/-- Multiplication by a product is the composite of the two multiplications. -/
@[simp]
theorem rationalFunctionsMul_mul (f g : X.functionField) :
    rationalFunctionsMul X (f * g) = rationalFunctionsMul X g ≫ rationalFunctionsMul X f := by
  simp only [rationalFunctionsMul, map_mul]
  let M : (Spec X.functionField).Modules :=
    SheafOfModules.unit (Spec X.functionField).ringCatSheaf
  let F := Scheme.Modules.pushforward (fromSpecFunctionField X)
  let f' : Γ(Spec X.functionField, ⊤) := (rationalFunctionsRingEquiv (X := X) ⊤).symm f
  let g' : Γ(Spec X.functionField, ⊤) := (rationalFunctionsRingEquiv (X := X) ⊤).symm g
  -- Unfolding the local names here exposes the pushforward and scalar-multiplication wrappers;
  -- their laws can then be applied without reasoning sectionwise.
  change F.map (Scheme.Modules.globalSectionsSmul M (f' * g')) =
    F.map (Scheme.Modules.globalSectionsSmul M g') ≫
      F.map (Scheme.Modules.globalSectionsSmul M f')
  rw [Scheme.Modules.globalSectionsSmul_mul, Functor.map_comp]

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem rationalFunctionsMul_one : rationalFunctionsMul X 1 = 𝟙 _ := by
  simp only [rationalFunctionsMul, map_one]
  let M : (Spec X.functionField).Modules :=
    SheafOfModules.unit (Spec X.functionField).ringCatSheaf
  let F := Scheme.Modules.pushforward (fromSpecFunctionField X)
  -- As above, this definitional change only exposes the pushforward and scalar-multiplication
  -- wrappers so their identity laws apply directly.
  change F.map (Scheme.Modules.globalSectionsSmul M 1) = 𝟙 _
  rw [Scheme.Modules.globalSectionsSmul_one]
  exact F.map_id M

/-- Multiplication by `0` is the zero endomorphism. -/
@[simp]
theorem rationalFunctionsMul_zero : rationalFunctionsMul X 0 = 0 := by
  simp only [rationalFunctionsMul, map_zero]
  let M : (Spec X.functionField).Modules :=
    SheafOfModules.unit (Spec X.functionField).ringCatSheaf
  let F := Scheme.Modules.pushforward (fromSpecFunctionField X)
  -- As above, this definitional change only exposes the pushforward and scalar-multiplication
  -- wrappers so their zero laws apply directly.
  change F.map (Scheme.Modules.globalSectionsSmul M 0) = 0
  rw [Scheme.Modules.globalSectionsSmul_zero, Functor.map_zero]

/-- Multiplying by a unit `g` and then by `g⁻¹` is the identity on `𝒦_X`. -/
@[simp]
theorem rationalFunctionsMul_comp_inv (g : X.functionFieldˣ) :
    rationalFunctionsMul X (g : X.functionField) ≫
        rationalFunctionsMul X ((g⁻¹ : X.functionFieldˣ) : X.functionField) = 𝟙 _ := by
  rw [← rationalFunctionsMul_mul, g.inv_mul, rationalFunctionsMul_one]

/-- Multiplying by the inverse of a unit `g` and then by `g` is the identity on `𝒦_X`. -/
@[simp]
theorem rationalFunctionsMul_inv_comp (g : X.functionFieldˣ) :
    rationalFunctionsMul X ((g⁻¹ : X.functionFieldˣ) : X.functionField) ≫
        rationalFunctionsMul X (g : X.functionField) = 𝟙 _ := by
  rw [← rationalFunctionsMul_mul, g.mul_inv, rationalFunctionsMul_one]

/-- Multiplication by `g⁻¹` then `g` cancels on sections. -/
@[simp]
lemma rationalFunctionsMul_app_rationalFunctionsMul_inv_app (g : X.functionFieldˣ)
    (U : X.Opens) (s : Γ(rationalFunctions X, U)) :
    Scheme.Modules.Hom.app (rationalFunctionsMul X (g : X.functionField)) U
        (Scheme.Modules.Hom.app (rationalFunctionsMul X
          ((g⁻¹ : X.functionFieldˣ) : X.functionField)) U s) = s := by
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using
    ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) (rationalFunctionsMul_inv_comp g)) s

/-- Multiplication by `g` then `g⁻¹` cancels on sections. -/
@[simp]
lemma rationalFunctionsMul_inv_app_rationalFunctionsMul_app (g : X.functionFieldˣ)
    (U : X.Opens) (s : Γ(rationalFunctions X, U)) :
    Scheme.Modules.Hom.app (rationalFunctionsMul X
        ((g⁻¹ : X.functionFieldˣ) : X.functionField)) U
        (Scheme.Modules.Hom.app (rationalFunctionsMul X (g : X.functionField)) U s) = s := by
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using
    ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) (rationalFunctionsMul_comp_inv g)) s

end Mul

end Scheme

namespace Scheme

/-! On an integral scheme `IrreducibleSpace X` is automatic
(`AlgebraicGeometry.irreducibleSpace_of_isIntegral`), so the statements below assume only
integrality. -/

variable {X : Scheme.{u}} [IsIntegral X]

/-- The inclusion `𝒪_X ⟶ 𝒦_X` is injective on sections over every open subset: over a nonempty
one because the germ map to the function field of an integral scheme is injective, and over an
empty one because there are no nonzero functions there. -/
theorem toRationalFunctions_app_injective (U : X.Opens) :
    Function.Injective (Scheme.Modules.Hom.app (toRationalFunctions X) U) := by
  rcases U.carrier.eq_empty_or_nonempty with h | h
  · have hU : U = ⊥ := SetLike.ext' h
    have hsub : Subsingleton Γ(X, U) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hU)
    exact fun a b _ => Subsingleton.elim (id a : Γ(X, U)) (id b : Γ(X, U))
  · have : Nonempty U := by simpa using h
    intro a b hab
    have key : X.germToFunctionField U (id a : Γ(X, U)) =
        X.germToFunctionField U (id b : Γ(X, U)) := by
      rw [← rationalFunctionsEquiv_toRationalFunctions_app,
        ← rationalFunctionsEquiv_toRationalFunctions_app]
      exact congrArg _ hab
    exact X.germToFunctionField_injective U key

/-- A function `s` on `V` whose rational function is `g` does not vanish at a point `x` of `V`
exactly when `g⁻¹` is regular at `x`. -/
theorem mem_basicOpen_iff_inv_mem_range {X : Scheme.{u}} [IsIntegral X] {V : X.Opens}
    [Nonempty V] {s : Γ(X, V)} {g : X.functionFieldˣ} (hs : X.germToFunctionField V s = g)
    {x : X} (hx : x ∈ V) :
    x ∈ X.basicOpen s ↔ ((g⁻¹ : X.functionFieldˣ) : X.functionField) ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have hgx : algebraMap _ X.functionField (X.presheaf.germ V x hx s) = g := by
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, hs]
  rw [X.mem_basicOpen s x hx]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u⁻¹ : (X.presheaf.stalk x)ˣ), ?_⟩
    have h : algebraMap _ X.functionField ((u⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x) *
        algebraMap _ X.functionField (u : X.presheaf.stalk x) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hu, hgx, mul_eq_one_iff_eq_inv₀ g.ne_zero] at h
    rw [h, Units.val_inv_eq_inv_val]
  · rintro ⟨c, hc⟩
    refine IsUnit.of_mul_eq_one c (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
    rw [map_mul, hgx, hc, map_one, Units.mul_inv]

/-- **A locally regular rational function is regular.** On an integral scheme, a rational function
lying in the local ring `𝒪_{X,y}` at every point `y` of a nonempty open subset `U` is the germ of a
section of `𝒪_X` over `U`: inside the function field, `Γ(X, U)` is the intersection of the local
rings at the points of `U`. -/
theorem exists_germToFunctionField_eq_of_forall_mem_range {U : X.Opens} [Nonempty U]
    {f : X.functionField}
    (hf : ∀ y ∈ U, f ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range) :
    ∃ a : Γ(X, U), X.germToFunctionField U a = f := by
  -- The generic point lies in every nonempty open subset, so germs there see every overlap.
  have hgen : ∀ V : X.Opens, Nonempty V → genericPoint X ∈ V := fun V _ ↦ genericPoint_mem V
  -- Every point of `U` has a neighbourhood inside `U` on which `f` is regular.
  have key : ∀ y : U, ∃ V : X.Opens, ∃ _ : (y : X) ∈ V, ∃ _ : V ≤ U,
      ∃ s : Γ(X, V), X.presheaf.germ V (genericPoint X) (hgen V ⟨⟨(y : X), ‹_›⟩⟩) s = f := by
    intro y
    obtain ⟨g, hgf⟩ := hf y y.property
    obtain ⟨W, hyW, s, hs⟩ := X.presheaf.exists_germ_eq g
    have hmem : (y : X) ∈ (W ⊓ U : X.Opens) := ⟨hyW, y.property⟩
    have hWU : Nonempty (W ⊓ U : X.Opens) := ⟨⟨(y : X), hmem⟩⟩
    -- Only needed as an instance, so that `algebraMap_germ_eq_germToFunctionField` applies at `W`.
    have : Nonempty W := ⟨⟨(y : X), hyW⟩⟩
    refine ⟨W ⊓ U, hmem, inf_le_right, X.presheaf.map (homOfLE inf_le_left).op s, ?_⟩
    rw [X.presheaf.germ_res_apply (homOfLE (inf_le_left : W ⊓ U ≤ W)) (genericPoint X)
      (hgen _ hWU) s, ← hgf, ← hs]
    exact (_root_.AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField X hyW s).symm
  choose V hyV hVU s hs using key
  -- The chosen local regular functions agree on overlaps, since they all have germ `f`.
  have hne : ∀ y : U, Nonempty (V y) := fun y ↦ ⟨⟨(y : X), hyV y⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V s := by
    intro y z
    have hyz : Nonempty (V y ⊓ V z : X.Opens) :=
      ⟨⟨genericPoint X, hgen _ (hne y), hgen _ (hne z)⟩⟩
    refine X.germToFunctionField_injective (V y ⊓ V z) ?_
    rw [X.presheaf.germ_res_apply (Opens.infLELeft (V y) (V z)) (genericPoint X)
        (hgen _ hyz) (s y),
      X.presheaf.germ_res_apply (Opens.infLERight (V y) (V z)) (genericPoint X)
        (hgen _ hyz) (s z)]
    exact (hs y).trans (hs z).symm
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U (fun y ↦ homOfLE (hVU y))
    (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩) s hcompat
  obtain ⟨y⟩ := ‹Nonempty U›
  refine ⟨a, ?_⟩
  -- `ha` is phrased through `X.sheaf`, whose underlying presheaf is `X.presheaf`; naming the
  -- restriction identity with its `X.presheaf` type keeps the rewrites below type-correct.
  have hres : X.presheaf.map (homOfLE (hVU y)).op a = s y := ha y
  rw [← hs y, ← hres,
    X.presheaf.germ_res_apply (homOfLE (hVU y)) (genericPoint X) (hgen _ (hne y)) a]

/-- On a nonempty open subset of an integral scheme, a section is a nonzerodivisor if and only if
its image in the function field is nonzero. -/
theorem isSMulRegular_iff_germToFunctionField_ne_zero {U : X.Opens} [Nonempty U] {a : Γ(X, U)} :
    IsSMulRegular Γ(X, U) a ↔ X.germToFunctionField U a ≠ 0 := by
  refine ⟨fun ha h0 ↦ ?_, fun ha _ _ hrt ↦ X.germToFunctionField_injective U <|
    mul_left_cancel₀ ha (by
      simpa only [smul_eq_mul, map_mul] using congrArg (X.germToFunctionField U) hrt)⟩
  have : Nontrivial Γ(X, U) := (X.germToFunctionField U).hom.domain_nontrivial
  have ha0 : a = 0 := X.germToFunctionField_injective U (h0.trans (map_zero _).symm)
  exact one_ne_zero (α := Γ(X, U)) (ha (by simp [ha0]))

/-- The morphism `𝒪_X ⟶ 𝒦_X` of ring sheaves is injective on sections over every open
subset of an integral scheme. -/
theorem toRationalFunctionsRing_app_injective (U : X.Opens) :
    Function.Injective ((toRationalFunctionsRing X).hom.app (.op U)) := by
  intro r s hrs
  apply toRationalFunctions_app_injective U
  apply (rationalFunctionsSectionsEquiv X U).injective
  exact (toRationalFunctionsRing_app U r).trans
    (hrs.trans (toRationalFunctionsRing_app U s).symm)

instance : Mono (toRationalFunctionsRing X).hom := by
  have hU : ∀ U : (Opens X)ᵒᵖ, Mono ((toRationalFunctionsRing X).hom.app U) := fun U =>
    ConcreteCategory.mono_of_injective _ (toRationalFunctionsRing_app_injective U.unop)
  exact NatTrans.mono_of_mono_app _

instance : Mono (toRationalFunctions X) := by
  have hU : ∀ U : (Opens X)ᵒᵖ,
      Mono (((Scheme.Modules.toPresheaf X).map (toRationalFunctions X)).app U) := fun U =>
    ConcreteCategory.mono_of_injective _ (toRationalFunctions_app_injective U.unop)
  exact (Scheme.Modules.toPresheaf X).mono_of_mono_map (NatTrans.mono_of_mono_app _)

end Scheme

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme

universe u

section Integral

variable (X : Scheme.{u}) [IsIntegral X]

/-- Inside the function field of an integral scheme, the ring of sections over a nonempty open
subset `W` equals the intersection of the section rings over any nonempty open cover of `W`. -/
theorem iInf_range_germToFunctionField_eq_range {ι : Type*} (U : ι → X.Opens)
    [∀ t, Nonempty (U t)] {W : X.Opens} [Nonempty W] (hW : ⨆ t, U t = W) :
    ⨅ t, (X.germToFunctionField (U t)).hom.range = (X.germToFunctionField W).hom.range := by
  refine le_antisymm ?_ (le_iInf fun t f hf ↦ ?_)
  · intro f hf
    refine TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
      fun y hy ↦ ?_
    rw [← hW, Opens.mem_iSup] at hy
    obtain ⟨t, hyt⟩ := hy
    obtain ⟨a, ha⟩ := (Subring.mem_iInf.mp hf t)
    refine ⟨X.presheaf.germ (U t) y hyt a, ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField X hyt a, ha]
  · obtain ⟨a, rfl⟩ := hf
    have hUtW : U t ≤ W := hW ▸ le_iSup U t
    refine ⟨X.presheaf.map (homOfLE hUtW).op a, ?_⟩
    exact X.presheaf.germ_res_apply (homOfLE hUtW) (genericPoint X) _ a

/-- The image of `Γ(X, U)` inside `K(X)` as a `C`-subalgebra, for any coefficient semiring `C`
mapping into `Γ(X, 𝒪_X)`. -/
noncomputable def sectionsRangeSubalgebra (C : Type*) [CommSemiring C] [Algebra C Γ(X, ⊤)]
    [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField]
    (U : X.Opens) [Nonempty U] : Subalgebra C X.functionField where
  toSubsemiring := (X.germToFunctionField U).hom.range.toSubsemiring
  algebraMap_mem' c := by
    refine ⟨X.presheaf.map (homOfLE le_top).op (algebraMap C Γ(X, ⊤) c), ?_⟩
    rw [IsScalarTower.algebraMap_apply C Γ(X, ⊤) X.functionField]
    exact X.presheaf.germ_res_apply (homOfLE le_top) (genericPoint X) _ _

/-- Membership in `sectionsRangeSubalgebra` is membership in the range of `germToFunctionField`. -/
@[simp]
theorem mem_sectionsRangeSubalgebra {C : Type*} [CommSemiring C] [Algebra C Γ(X, ⊤)]
    [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField]
    {U : X.Opens} [Nonempty U] {f : X.functionField} :
    f ∈ X.sectionsRangeSubalgebra C U ↔ f ∈ (X.germToFunctionField U).hom.range :=
  Iff.rfl

/-- Over `⊤`, `sectionsRangeSubalgebra` is the range of the global-functions map into `K(X)`. -/
@[simp]
theorem sectionsRangeSubalgebra_top (C : Type*) [CommSemiring C] [Algebra C Γ(X, ⊤)]
    [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField] :
    X.sectionsRangeSubalgebra C ⊤ = (IsScalarTower.toAlgHom C Γ(X, ⊤) X.functionField).range := by
  ext f
  -- The function-field algebra over global sections is defined by the germ at the generic point.
  simp only [mem_sectionsRangeSubalgebra, RingHom.mem_range, AlgHom.mem_range,
    IsScalarTower.coe_toAlgHom']
  rw [← RingHom.algebraMap_toAlgebra (X.germToFunctionField ⊤).hom]

/-- The Laurent subalgebra `C[x_i^{±1}]` inside `K(X)` for a finite family of nonzero global
functions `x_i` is contained in the section ring over the basic open `D(∏_i x_i)`. -/
theorem adjoin_range_union_range_inv_le_sectionsRangeSubalgebra {C : Type*} [CommSemiring C]
    [Algebra C Γ(X, ⊤)] [Algebra C X.functionField] [IsScalarTower C Γ(X, ⊤) X.functionField]
    {κ : Type*} [Fintype κ] (x : κ → Γ(X, ⊤)) (hx : ∀ i, x i ≠ 0) :
    letI : Nonempty (X.basicOpen (∏ i, x i)) :=
      ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem_basicOpen
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)⟩⟩
    Algebra.adjoin C
      (Set.range (fun i ↦ algebraMap Γ(X, ⊤) X.functionField (x i)) ∪
        Set.range (fun i ↦ (algebraMap Γ(X, ⊤) X.functionField (x i))⁻¹)) ≤
      X.sectionsRangeSubalgebra C (X.basicOpen (∏ i, x i)) := by
  set a := ∏ i, x i
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
  have : Nonempty (X.basicOpen a) :=
    ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem_basicOpen ha⟩⟩
  have hu : ∀ i, IsUnit (X.presheaf.map (X.basicOpen_le a).hom.op (x i)) := by
    classical
    have hprod : IsUnit (∏ i, X.presheaf.map (X.basicOpen_le a).hom.op (x i)) := by
      rw [← map_prod]
      exact X.toRingedSpace.isUnit_res_basicOpen a
    intro i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hprod
    exact isUnit_of_mul_isUnit_left hprod
  refine Algebra.adjoin_le ?_
  rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · refine ⟨X.presheaf.map (X.basicOpen_le a).hom.op (x i), ?_⟩
    exact X.presheaf.germ_res_apply (X.basicOpen_le a).hom (genericPoint X) _ (x i)
  · obtain ⟨u, hu_eq⟩ := hu i
    refine ⟨(u⁻¹ : Γ(X, X.basicOpen a)ˣ), ?_⟩
    have hmul : X.germToFunctionField (X.basicOpen a) (u : Γ(X, X.basicOpen a)) =
        algebraMap Γ(X, ⊤) X.functionField (x i) := by
      rw [hu_eq]
      exact X.presheaf.germ_res_apply (X.basicOpen_le a).hom (genericPoint X) _ (x i)
    rw [map_units_inv, hmul]

end Integral

/-- The germ in the function field of `Spec R` of a restricted scalar is that scalar. -/
theorem germToFunctionField_Spec_algebraMap (R : CommRingCat.{u}) [IsDomain R]
    (U : (Spec R).Opens) [Nonempty U] (r : R) :
    (Spec R).germToFunctionField U (algebraMap R Γ(Spec R, U) r) =
      algebraMap R (Spec R).functionField r := by
  -- The scalar maps on sections and on the function field are those of the structure sheaf
  -- and its stalk at the generic point, respectively.
  exact StructureSheaf.algebraMap_germ_apply (R := R) U (genericPoint (Spec R))
    (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U) r

/-- The sections over `D(a)` in the function field of `Spec R` form `R[a⁻¹]`. -/
theorem range_germToFunctionField_Spec_basicOpen (R : CommRingCat.{u}) [IsDomain R]
    {a : R} (ha : a ≠ 0) :
    let U : (Spec R).Opens := PrimeSpectrum.basicOpen a
    letI : Nonempty U :=
      ⟨⟨(⊥ : PrimeSpectrum R), (PrimeSpectrum.mem_basicOpen a ⊥).mpr (by simpa using ha)⟩⟩
    ((Spec R).germToFunctionField U).hom.range =
      (Algebra.adjoin R {(algebraMap R (Spec R).functionField a)⁻¹}).toSubring := by
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen a
  have : Nonempty U :=
    ⟨⟨(⊥ : PrimeSpectrum R), (PrimeSpectrum.mem_basicOpen a ⊥).mpr (by simpa using ha)⟩⟩
  have : IsLocalization.Away a Γ(Spec R, U) :=
    StructureSheaf.IsLocalization.to_basicOpen R a
  let g : Γ(Spec R, U) →ₐ[R] (Spec R).functionField :=
    { ((Spec R).germToFunctionField U).hom with
      commutes' := germToFunctionField_Spec_algebraMap R U }
  have hinv : g (IsLocalization.Away.invSelf (S := Γ(Spec R, U)) a) =
      (algebraMap R (Spec R).functionField a)⁻¹ := by
    have ha0 : algebraMap R (Spec R).functionField a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (Spec R).functionField)).mpr ha
    apply ((mul_eq_one_iff_inv_eq₀ ha0).mp ?_).symm
    rw [← g.commutes, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hg := congrArg (fun A : Subalgebra R Γ(Spec R, U) ↦ A.map g)
    (TauCeti.Localization.adjoin_invSelf_eq_top a (S := Γ(Spec R, U)))
  simp only [AlgHom.map_adjoin_singleton, hinv, Algebra.map_top] at hg
  exact (congrArg Subalgebra.toSubring hg).symm

/-- The global sections of `Spec R` in its function field form the image of `R`. -/
theorem range_germToFunctionField_Spec_top (R : CommRingCat.{u}) [IsDomain R] :
    ((Spec R).germToFunctionField ⊤).hom.range =
      (Algebra.ofId R (Spec R).functionField).range.toSubring := by
  ext f
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · refine ⟨(Scheme.ΓSpecIso R).hom s, ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.ofId_apply,
      ← germToFunctionField_Spec_algebraMap R ⊤]
    have hs' : algebraMap R Γ(Spec R, ⊤) ((Scheme.ΓSpecIso R).hom s) = s := by
      rw [IsAffineOpen.algebraMap_Spec_obj]
      simp
    simpa only [hs'] using hs
  · refine ⟨algebraMap R Γ(Spec R, ⊤) r, ?_⟩
    rw [germToFunctionField_Spec_algebraMap]
    exact hr

end AlgebraicGeometry.Scheme
