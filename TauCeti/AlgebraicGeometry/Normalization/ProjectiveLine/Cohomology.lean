/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.Trivial
public import TauCeti.AlgebraicGeometry.Modules.Unit
import Mathlib.Topology.Sheaves.CommRingCat

/-!
# Cohomology of the normalized projective line from its integral-closure charts

Let `R` be a commutative ring, `B` a commutative `R`-algebra, `u` a unit of `B`, and
`X = projectiveLineNormalization R u` the normalization of `ℙ¹_R` in `B` along `t ↦ u`, glued from
the spectra of

* `A₀`, the integral closure of `R[u]` in `B`,
* `A∞`, the integral closure of `R[u⁻¹]` in `B`,

along the spectrum of `A₀∞`, the integral closure of `R[u, u⁻¹]` in `B`. This file computes the
cohomology of the structure sheaf of `X` from these three rings, inside `B`:

* `H⁰(X, 𝒪_X) = A₀ ∩ A∞`: a global function is a pair of chart functions agreeing on the overlap,
  and the chart functions are elements of `B`;
* `H¹(X, 𝒪_X) = A₀∞ / (A₀ + A∞)`: both charts and their intersection are affine, so `H¹` is the
  cokernel of the difference of restrictions to the overlap.

Here `A₀ ∩ A∞` is an intersection of `R`-subalgebras of `B`, and `A₀ + A∞` is a sum of
`R`-submodules of `A₀∞`, not a sum of ideals. The identification of `H¹` is induced by the
Mayer–Vietoris connecting map, with the order (finite chart, chart at infinity) of the two charts.
Both identifications are `R`-linear.

When `R` is a domain with fraction field `K`, `B = F` is a function field over `K` and `u = t` is
transcendental, `X` is the normalized model `X_{F,t}` of `F` over `Spec R`, and these descriptions
compute its cohomology from the integral closures of `R[t]`, `R[t⁻¹]` and `R[t, t⁻¹]` in `F`. No
hypothesis on `R`, `B` or `u` is needed here: affineness of the charts and of their intersection is
all that the computation uses.

## Main definitions

* `projectiveLineNormalization.globalFunctions R u`: the `R`-subalgebra `A₀ ∩ A∞` of `B`.
* `projectiveLineNormalization.globalSectionsEquiv`: `Γ(X, ⊤) ≃+* A₀ ∩ A∞`, reading a global
  function on either chart.
* `projectiveLineNormalization.cohomologyZeroLinearEquiv`: `H⁰(X, 𝒪_X) ≃ₗ[R] A₀ ∩ A∞`.
* `projectiveLineNormalization.overlapChartBoundary`: the connecting map `A₀∞ →ₗ[R] H¹(X, 𝒪_X)`.
* `projectiveLineNormalization.cohomologyOneLinearEquiv`:
  `A₀∞ ⧸ (A₀ + A∞) ≃ₗ[R] H¹(X, 𝒪_X)`.

## Main results

* `projectiveLineNormalization.overlapChartBoundary_surjective` and
  `projectiveLineNormalization.ker_overlapChartBoundary`: the connecting map is onto, with kernel
  `A₀ + A∞`.
* `projectiveLineNormalization.functionFieldEquiv_germToFunctionField_top`: when `B` is the
  function field, the germ of a global function is its image in `A₀ ∩ A∞ ⊆ B`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section III.4 (Čech cohomology of
  an affine cover).
* The Stacks Project, Lemma 30.2.6 (Tag 01XD): Čech cohomology of an affine open cover of a
  separated scheme computes quasi-coherent cohomology.
-/

public section

open CategoryTheory Opposite _root_.AlgebraicGeometry Algebra

namespace TauCeti.AlgebraicGeometry.projectiveLineNormalization

open Scheme.Modules

universe u

variable (R : Type u) {B : Type u} [CommRing R] [CommRing B] [Algebra R B] (u : Bˣ)

/-! ### Global functions -/

/-- The `R`-subalgebra `A₀ ∩ A∞` of `B` of elements integral both over `R[u]` and over
`R[u⁻¹]`; it is the ring of global functions of `projectiveLineNormalization R u`
(`TauCeti.AlgebraicGeometry.projectiveLineNormalization.globalSectionsEquiv`). -/
def globalFunctions : Subalgebra R B :=
  (integralClosure (adjoin R {(u : B)}) B).restrictScalars R ⊓
    (integralClosure (adjoin R {((u⁻¹ : Bˣ) : B)}) B).restrictScalars R

/-- The elements of `A₀ ∩ A∞` are those integral both over `R[u]` and over `R[u⁻¹]`. -/
@[simp]
theorem mem_globalFunctions {b : B} :
    b ∈ globalFunctions R u ↔
      IsIntegral (adjoin R {(u : B)}) b ∧ IsIntegral (adjoin R {((u⁻¹ : Bˣ) : B)}) b :=
  Iff.rfl

/-- On the finite chart, the base ring acts through its image in `A₀`. -/
theorem finiteChartSectionsEquiv_baseRingToStructurePresheaf (r : R) :
    finiteChartSectionsEquiv R u
        (((projectiveLineNormalization R u).baseRingToStructurePresheaf R).app
          (op (ιFinite R u ''ᵁ ⊤)) r) =
      algebraMap R _ r := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply,
    finiteChartSectionsEquiv_appLE, Iso.inv_hom_id_apply]

/-- On the chart at infinity, the base ring acts through its image in `A∞`. -/
theorem infinityChartSectionsEquiv_baseRingToStructurePresheaf (r : R) :
    infinityChartSectionsEquiv R u
        (((projectiveLineNormalization R u).baseRingToStructurePresheaf R).app
          (op (ιInfinity R u ''ᵁ ⊤)) r) =
      algebraMap R _ r := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply,
    infinityChartSectionsEquiv_appLE, Iso.inv_hom_id_apply]

/-- On the intersection of the charts, the base ring acts through its image in `A₀∞`. -/
theorem overlapChartSectionsEquiv_baseRingToStructurePresheaf (r : R) :
    overlapChartSectionsEquiv R u
        (((projectiveLineNormalization R u).baseRingToStructurePresheaf R).app
          (op (ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤)) r) =
      algebraMap R _ r := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply,
    overlapChartSectionsEquiv_appLE, Iso.inv_hom_id_apply]

/-- A global function read on the finite chart and on the chart at infinity gives the same element
of `B`: both readings agree with its reading on the intersection of the charts. -/
private theorem coe_finiteChartSectionsEquiv_map_eq (a : Γ(projectiveLineNormalization R u, ⊤)) :
    (finiteChartSectionsEquiv R u
        ((projectiveLineNormalization R u).presheaf.map (ιFinite R u ''ᵁ ⊤).leTop.op a) : B) =
      infinityChartSectionsEquiv R u
        ((projectiveLineNormalization R u).presheaf.map (ιInfinity R u ''ᵁ ⊤).leTop.op a) := by
  rw [← coe_finiteChartRestriction, ← coe_infinityChartRestriction,
    finiteChartRestriction_finiteChartSectionsEquiv,
    infinityChartRestriction_infinityChartSectionsEquiv, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  -- Both sides restrict `a` from `⊤` to the intersection of the charts, along two composites of
  -- inclusions of opens, which are equal as morphisms of a partial order.
  rfl

/-- Reading a global function on the finite chart, as an element of `A₀ ∩ A∞`. -/
private noncomputable def toGlobalFunctions :
    Γ(projectiveLineNormalization R u, ⊤) →+* globalFunctions R u :=
  RingHom.codRestrict
    ((integralClosure (adjoin R {(u : B)}) B).val.toRingHom.comp
      ((finiteChartSectionsEquiv R u).toRingHom.comp
        ((projectiveLineNormalization R u).presheaf.map (ιFinite R u ''ᵁ ⊤).leTop.op).hom))
    (globalFunctions R u) fun a ↦ by
      have hinf := (infinityChartSectionsEquiv R u
        ((projectiveLineNormalization R u).presheaf.map (ιInfinity R u ''ᵁ ⊤).leTop.op a)).property
      rw [← coe_finiteChartSectionsEquiv_map_eq] at hinf
      exact ⟨(finiteChartSectionsEquiv R u _).property, hinf⟩

private theorem coe_toGlobalFunctions (a : Γ(projectiveLineNormalization R u, ⊤)) :
    (toGlobalFunctions R u a : B) = finiteChartSectionsEquiv R u
      ((projectiveLineNormalization R u).presheaf.map (ιFinite R u ''ᵁ ⊤).leTop.op a) :=
  (rfl)

private theorem bijective_toGlobalFunctions : Function.Bijective (toGlobalFunctions R u) := by
  let X := projectiveLineNormalization R u
  have hcover := image_ιFinite_top_sup_image_ιInfinity_top R u
  constructor
  · -- A global function is determined by its readings on the two charts.
    intro a b h
    have hfin := congrArg Subtype.val h
    have hinf := hfin
    rw [coe_toGlobalFunctions, coe_toGlobalFunctions] at hfin hinf
    rw [coe_finiteChartSectionsEquiv_map_eq, coe_finiteChartSectionsEquiv_map_eq] at hinf
    exact X.sheaf.eq_of_locally_eq₂ (ιFinite R u ''ᵁ ⊤).leTop (ιInfinity R u ''ᵁ ⊤).leTop
      hcover.ge a b ((finiteChartSectionsEquiv R u).injective (Subtype.ext hfin))
      ((infinityChartSectionsEquiv R u).injective (Subtype.ext hinf))
  · -- An element of `A₀ ∩ A∞` gives chart functions agreeing on the overlap, which glue.
    rintro ⟨b, hfin, hinf⟩
    let sfin := (finiteChartSectionsEquiv R u).symm ⟨b, hfin⟩
    let sinf := (infinityChartSectionsEquiv R u).symm ⟨b, hinf⟩
    have hs : X.presheaf.map (homOfLE inf_le_left).op sfin =
        X.presheaf.map (homOfLE inf_le_right).op sinf := by
      apply (overlapChartSectionsEquiv R u).injective
      rw [← finiteChartRestriction_finiteChartSectionsEquiv,
        ← infinityChartRestriction_infinityChartSectionsEquiv]
      exact Subtype.ext (by simp [sfin, sinf])
    let g := (X.sheaf.objSupIsoProdEqLocus _ _).inv ⟨(sfin, sinf), hs⟩
    have hg : X.presheaf.map (ιFinite R u ''ᵁ ⊤).leTop.op
        (X.presheaf.map (homOfLE hcover.ge).op g) = sfin := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact X.sheaf.objSupIsoProdEqLocus_inv_fst _ _ _
    refine ⟨X.presheaf.map (homOfLE hcover.ge).op g, Subtype.ext ?_⟩
    rw [coe_toGlobalFunctions, hg, RingEquiv.apply_symm_apply]

/-- **The global functions on `projectiveLineNormalization R u` are `A₀ ∩ A∞`.** A global
function is read as an element of `B` on the finite chart, or equivalently on the chart at
infinity (`coe_globalSectionsEquiv`, `coe_globalSectionsEquiv_eq_infinity`). -/
noncomputable def globalSectionsEquiv :
    Γ(projectiveLineNormalization R u, ⊤) ≃+* globalFunctions R u :=
  RingEquiv.ofBijective (toGlobalFunctions R u) (bijective_toGlobalFunctions R u)

/-- `globalSectionsEquiv` reads a global function on the finite chart. -/
theorem coe_globalSectionsEquiv (a : Γ(projectiveLineNormalization R u, ⊤)) :
    (globalSectionsEquiv R u a : B) = finiteChartSectionsEquiv R u
      ((projectiveLineNormalization R u).presheaf.map (ιFinite R u ''ᵁ ⊤).leTop.op a) :=
  (rfl)

/-- `globalSectionsEquiv` reads a global function on the chart at infinity. -/
theorem coe_globalSectionsEquiv_eq_infinity (a : Γ(projectiveLineNormalization R u, ⊤)) :
    (globalSectionsEquiv R u a : B) = infinityChartSectionsEquiv R u
      ((projectiveLineNormalization R u).presheaf.map (ιInfinity R u ''ᵁ ⊤).leTop.op a) :=
  coe_finiteChartSectionsEquiv_map_eq R u a

/-- `globalSectionsEquiv` sends the pullback of `r : R` to `r`. -/
theorem globalSectionsEquiv_baseRingToGlobalSections (r : R) :
    globalSectionsEquiv R u (baseRingToGlobalSections R (projectiveLineNormalization R u) r) =
      algebraMap R _ r := by
  have h := congrArg Subtype.val (finiteChartSectionsEquiv_baseRingToStructurePresheaf R u r)
  rw [Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply,
    CommRingCat.ofHom_apply] at h
  apply Subtype.ext
  rw [coe_globalSectionsEquiv, h]
  simp only [Subalgebra.coe_algebraMap, SubalgebraClass.coe_algebraMap]

/-- `globalSectionsEquiv` is `R`-linear for the action of `R` on the global sections of the
structure sheaf through the pullback of functions. -/
private noncomputable def unitGlobalSectionsLinearEquiv :
    Γ(Scheme.Modules.unit (projectiveLineNormalization R u), ⊤) ≃ₗ[R] globalFunctions R u :=
  let e : Γ(Scheme.Modules.unit (projectiveLineNormalization R u), ⊤) ≃+ globalFunctions R u :=
    (globalSectionsEquiv R u).toAddEquiv
  e.toLinearEquiv fun r a ↦ by
    rw [base_smul_globalSections, unit_smul_eq_mul, Algebra.smul_def,
      ← globalSectionsEquiv_baseRingToGlobalSections]
    exact map_mul (globalSectionsEquiv R u) _ _

/-- **`H⁰(X, 𝒪_X) = A₀ ∩ A∞`** for `X = projectiveLineNormalization R u`, as `R`-modules. -/
noncomputable def cohomologyZeroLinearEquiv :
    Cohomology (InvertibleSheaf.trivial (projectiveLineNormalization R u)).obj 0 ≃ₗ[R]
      globalFunctions R u :=
  ((trivialCohomologyBaseLinearEquiv R _ 0).trans
    (cohomologyZeroBaseLinearEquiv R _ (Scheme.Modules.unit _))).trans
    (unitGlobalSectionsLinearEquiv R u)

/-- `cohomologyZeroLinearEquiv` is `globalSectionsEquiv` on the global section underlying a
degree-zero class. -/
theorem cohomologyZeroLinearEquiv_apply
    (x : Cohomology (InvertibleSheaf.trivial (projectiveLineNormalization R u)).obj 0) :
    cohomologyZeroLinearEquiv R u x = globalSectionsEquiv R u
      (cohomologyZeroBaseLinearEquiv R _ (Scheme.Modules.unit _)
        (trivialCohomologyBaseLinearEquiv R _ 0 x)) :=
  (rfl)

section FunctionField

variable [IsDomain B] [IsFractionRing (finiteChart R u) B]

/-- When `B` is the function field, the germ of a global function is its image in
`A₀ ∩ A∞ ⊆ B`. -/
@[simp]
theorem functionFieldEquiv_germToFunctionField_top (a : Γ(projectiveLineNormalization R u, ⊤)) :
    functionFieldEquiv R u ((projectiveLineNormalization R u).germToFunctionField ⊤ a) =
      globalSectionsEquiv R u a := by
  rw [coe_globalSectionsEquiv, ← functionFieldEquiv_germToFunctionField,
    TopCat.Presheaf.germ_res_apply]

end FunctionField

/-! ### First cohomology -/

private theorem subsingleton_cohomologyOn_one_finite :
    Subsingleton (cohomologyOn (Scheme.Modules.unit (projectiveLineNormalization R u)) 1
      (ιFinite R u ''ᵁ ⊤)) :=
  subsingleton_cohomologyOn_succ_of_isAffineOpen _ (isAffineOpen_image_ιFinite_top R u) 0

private theorem subsingleton_cohomologyOn_one_infinity :
    Subsingleton (cohomologyOn (Scheme.Modules.unit (projectiveLineNormalization R u)) 1
      (ιInfinity R u ''ᵁ ⊤)) :=
  subsingleton_cohomologyOn_succ_of_isAffineOpen _ (isAffineOpen_image_ιInfinity_top R u) 0

/-! The sections of the structure sheaf viewed as a module are, by definition, the functions on
the scheme, with the same addition. The following three equivalences read them in `A₀`, `A∞` and
`A₀∞` with the additive structure of the module, which is the one the Mayer–Vietoris maps use. -/

/-- The sections of the structure sheaf as a module over the finite chart, read in `A₀`. -/
private noncomputable def finiteChartUnitSectionsEquiv :
    Γ(Scheme.Modules.unit (projectiveLineNormalization R u), ιFinite R u ''ᵁ ⊤) ≃+
      finiteChart R u :=
  (finiteChartSectionsEquiv R u).toAddEquiv

/-- The sections of the structure sheaf as a module over the chart at infinity, read in `A∞`. -/
private noncomputable def infinityChartUnitSectionsEquiv :
    Γ(Scheme.Modules.unit (projectiveLineNormalization R u), ιInfinity R u ''ᵁ ⊤) ≃+
      infinityChart R u :=
  (infinityChartSectionsEquiv R u).toAddEquiv

/-- The sections of the structure sheaf as a module over the intersection of the charts, read in
`A₀∞`. -/
private noncomputable def overlapChartUnitSectionsEquiv :
    Γ(Scheme.Modules.unit (projectiveLineNormalization R u),
      ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤) ≃+ overlapChart R u :=
  (overlapChartSectionsEquiv R u).toAddEquiv

/-- Multiplying a function on the intersection of the charts by the pullback of `r : R`
multiplies its reading in `A₀∞` by `r`. -/
private theorem overlapChartUnitSectionsEquiv_smul (r : R)
    (s : Γ(Scheme.Modules.unit (projectiveLineNormalization R u),
      ιFinite R u ''ᵁ ⊤ ⊓ ιInfinity R u ''ᵁ ⊤)) :
    overlapChartUnitSectionsEquiv R u
        (baseRingToGlobalSections R (projectiveLineNormalization R u) r • s) =
      r • overlapChartUnitSectionsEquiv R u s := by
  rw [sectionsGlobal_smul, unit_smul_eq_mul, Algebra.smul_def,
    ← overlapChartSectionsEquiv_baseRingToStructurePresheaf R u r,
    Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply, CommRingCat.ofHom_apply]
  exact map_mul (overlapChartSectionsEquiv R u) _ _

/-- A difference of restrictions of chart functions, read in `A₀∞`, is the difference of their
readings in `A₀` and `A∞`. -/
private theorem overlapChartUnitSectionsEquiv_mayerVietorisSectionsDifference
    (s : Γ(Scheme.Modules.unit (projectiveLineNormalization R u), ιFinite R u ''ᵁ ⊤))
    (t : Γ(Scheme.Modules.unit (projectiveLineNormalization R u), ιInfinity R u ''ᵁ ⊤)) :
    overlapChartUnitSectionsEquiv R u
        (mayerVietorisSectionsDifference (Scheme.Modules.unit _) _ _ (s, t)) =
      finiteChartRestriction R u (finiteChartUnitSectionsEquiv R u s) -
        infinityChartRestriction R u (infinityChartUnitSectionsEquiv R u t) := by
  refine (congrArg (overlapChartUnitSectionsEquiv R u)
    (mayerVietorisSectionsDifference_apply (Scheme.Modules.unit _) _ _ s t)).trans
      ((map_sub (overlapChartUnitSectionsEquiv R u) _ _).trans ?_)
  -- The restriction maps of the structure sheaf as a module are those of the structure sheaf
  -- (`presheaf_unit_map_apply`). The restrictions above are stated through the module category,
  -- where `rw` and `simp` cannot use that lemma, so it is applied as a term.
  exact congrArg₂ (· - ·)
    ((congrArg (overlapChartSectionsEquiv R u) (presheaf_unit_map_apply _ s)).trans
      (finiteChartRestriction_finiteChartSectionsEquiv R u s).symm)
    ((congrArg (overlapChartSectionsEquiv R u) (presheaf_unit_map_apply _ t)).trans
      (infinityChartRestriction_infinityChartSectionsEquiv R u t).symm)

/-- **The connecting map `A₀∞ → H¹(X, 𝒪_X)`** of `X = projectiveLineNormalization R u`: an element
of `A₀∞` is a function on the intersection of the two charts, and is sent to its Mayer–Vietoris
connecting class for the cover by the finite chart and the chart at infinity. -/
noncomputable def overlapChartBoundary :
    overlapChart R u →ₗ[R]
      Cohomology (InvertibleSheaf.trivial (projectiveLineNormalization R u)).obj 1 where
  toFun a := (trivialCohomologyBaseLinearEquiv R _ 1).symm
    (mayerVietorisBoundaryLinear (Scheme.Modules.unit _) _ _
      (image_ιFinite_top_sup_image_ιInfinity_top R u) ((overlapChartUnitSectionsEquiv R u).symm a))
  map_add' a b := by simp only [map_add]
  map_smul' r a := by
    rw [RingHom.id_apply, ← LinearEquiv.map_smul, base_smul_cohomology, ← LinearMap.map_smul]
    congr 2
    apply (overlapChartUnitSectionsEquiv R u).injective
    rw [overlapChartUnitSectionsEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- `overlapChartBoundary` is the Mayer–Vietoris connecting class of the function on the
intersection of the charts with reading `a`. -/
theorem overlapChartBoundary_apply (a : overlapChart R u) :
    overlapChartBoundary R u a = (trivialCohomologyBaseLinearEquiv R _ 1).symm
      (mayerVietorisBoundaryLinear (Scheme.Modules.unit _) _ _
        (image_ιFinite_top_sup_image_ιInfinity_top R u)
        ((overlapChartSectionsEquiv R u).symm a)) :=
  -- The definition reads `a` back through a private retyping of `overlapChartSectionsEquiv` as an
  -- additive equivalence onto the sections of the structure sheaf viewed as a module; this
  -- statement uses the public equivalence, whose inverse has the same underlying function.
  (rfl)

/-- **The connecting map `A₀∞ → H¹(X, 𝒪_X)` is surjective**: both charts are affine, so they have
no first cohomology. -/
theorem overlapChartBoundary_surjective : Function.Surjective (overlapChartBoundary R u) :=
  (trivialCohomologyBaseLinearEquiv R _ 1).symm.surjective.comp <|
    (mayerVietorisBoundaryLinear_surjective (Scheme.Modules.unit _) _ _
      (image_ιFinite_top_sup_image_ιInfinity_top R u)
      (subsingleton_cohomologyOn_one_finite R u)
      (subsingleton_cohomologyOn_one_infinity R u)).comp
      (overlapChartUnitSectionsEquiv R u).symm.surjective

/-- **The kernel of the connecting map `A₀∞ → H¹(X, 𝒪_X)` is `A₀ + A∞`**, the sum of the images
of the two chart rings. -/
theorem ker_overlapChartBoundary :
    LinearMap.ker (overlapChartBoundary R u) =
      LinearMap.range (finiteChartRestriction R u).toLinearMap ⊔
        LinearMap.range (infinityChartRestriction R u).toLinearMap := by
  ext a
  -- `overlapChartBoundary R u a` is the connecting class of the section with reading `a`,
  -- transported along `trivialCohomologyBaseLinearEquiv`.
  have hzero : overlapChartBoundary R u a = 0 ↔
      mayerVietorisBoundaryLinear (Scheme.Modules.unit _) _ _
        (image_ιFinite_top_sup_image_ιInfinity_top R u)
        ((overlapChartUnitSectionsEquiv R u).symm a) = 0 :=
    (trivialCohomologyBaseLinearEquiv R _ 1).symm.map_eq_zero_iff
  rw [LinearMap.mem_ker, Submodule.mem_sup, hzero, ← LinearMap.mem_ker,
    ker_mayerVietorisBoundaryLinear, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨s, t⟩, h⟩
    -- Read the difference of restrictions of `s` and `t` in `A₀∞`.
    have hst : overlapChartUnitSectionsEquiv R u
        (mayerVietorisSectionsDifference (Scheme.Modules.unit _) _ _ (s, t)) = a :=
      (congrArg (overlapChartUnitSectionsEquiv R u)
        ((mayerVietorisSectionsDifferenceLinear_apply _ _ _ s t).symm.trans h)).trans
          ((overlapChartUnitSectionsEquiv R u).apply_symm_apply a)
    rw [overlapChartUnitSectionsEquiv_mayerVietorisSectionsDifference] at hst
    refine ⟨_, ⟨finiteChartUnitSectionsEquiv R u s, rfl⟩, _,
      ⟨-infinityChartUnitSectionsEquiv R u t, rfl⟩, ?_⟩
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_neg, ← sub_eq_add_neg, hst]
  · rintro ⟨_, ⟨afin, rfl⟩, _, ⟨ainf, rfl⟩, rfl⟩
    refine ⟨((finiteChartUnitSectionsEquiv R u).symm afin,
      -(infinityChartUnitSectionsEquiv R u).symm ainf), ?_⟩
    rw [mayerVietorisSectionsDifferenceLinear_apply]
    apply (overlapChartUnitSectionsEquiv R u).injective
    simp only [overlapChartUnitSectionsEquiv_mayerVietorisSectionsDifference, map_neg,
      AddEquiv.apply_symm_apply, sub_neg_eq_add, AlgHom.toLinearMap_apply]

/-- **`H¹(X, 𝒪_X) = A₀∞ / (A₀ + A∞)`** for `X = projectiveLineNormalization R u`, as `R`-modules.
It is induced by the Mayer–Vietoris connecting map for the cover by the finite chart and the chart
at infinity (`cohomologyOneLinearEquiv_mk`). -/
noncomputable def cohomologyOneLinearEquiv :
    (overlapChart R u ⧸ (LinearMap.range (finiteChartRestriction R u).toLinearMap ⊔
        LinearMap.range (infinityChartRestriction R u).toLinearMap)) ≃ₗ[R]
      Cohomology (InvertibleSheaf.trivial (projectiveLineNormalization R u)).obj 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_overlapChartBoundary R u).symm).trans
    ((overlapChartBoundary R u).quotKerEquivOfSurjective (overlapChartBoundary_surjective R u))

/-- `cohomologyOneLinearEquiv` sends the class of an element of `A₀∞` to its connecting class. -/
@[simp]
theorem cohomologyOneLinearEquiv_mk (a : overlapChart R u) :
    cohomologyOneLinearEquiv R u (Submodule.Quotient.mk a) = overlapChartBoundary R u a :=
  (rfl)

end TauCeti.AlgebraicGeometry.projectiveLineNormalization
