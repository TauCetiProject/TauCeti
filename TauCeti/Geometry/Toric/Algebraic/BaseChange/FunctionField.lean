/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.Geometry.Toric.Algebraic.Normal

/-!
# Rational characters of toric schemes

Let `Φ` be a nonempty finite fan in a lattice `N` and `R` a domain. The zero-cone chart of the
toric scheme `X = X_{Φ,R}` is the split torus `T = Spec R[M]`, `M = Hom(N, ℤ)`, and it is a dense
open subscheme, so pullback identifies the function field of `X` with that of `T`. A character
`m ∈ M` therefore defines a nonzero rational function `χ^m` on `X`, the monomial of `m` on the
torus, and `m ↦ χ^m` is an injective homomorphism `M → K(X)ˣ`. On the chart of a cone `σ`, the
character of `m ∈ σ^∨ ∩ M` is the monomial of `m` in the coordinate ring `R[σ^∨ ∩ M]`.

A character is a unit on the torus, so it has order zero at every point of `T`; its divisor is
supported on the toric boundary. Conversely, when `R` is a Noetherian integrally closed domain, a
nonzero rational function without zeros or poles on the torus is a unit of `R` times a character.
Indeed such a function is a unit of the normal domain `R[M]`, and the units of a group algebra of
the torsion-free group `M` over a domain are the products `c χ^m` with `c ∈ Rˣ`. This is the step
showing that an invariant divisor is principal only when its coefficient vector comes from a
character, which the presentation `M → ℤ^{Σ(1)} → Cl(X) → 0` of the class group needs.

## Main declarations

* `TauCeti.Toric.Fan.functionFieldCharacter`: the rational character `χ^m` on `X_{Φ,R}`.
* `TauCeti.Toric.Fan.functionFieldMap_affineChartι_functionFieldCharacter`: on the chart of a
  cone, `χ^m` is the monomial of `m`.
* `TauCeti.Toric.Fan.functionFieldCharacter_injective`: distinct characters give distinct
  rational functions.
* `TauCeti.Toric.Fan.ord_algebraMap_mul_functionFieldCharacter`: `c χ^m` has order zero at every
  point of the torus.
* `TauCeti.Toric.Fan.exists_eq_algebraMap_mul_functionFieldCharacter`: a rational function with
  order zero at every codimension-one point of the torus is `c χ^m`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§3.3–3.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §4.1, the proof of Theorem 4.1.3.

This file adapts `QPainleve/Geometry/Toric/BaseChange/FunctionField.lean` from QPainleve
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme (ord_functionFieldMap
  exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed)

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-- The inclusions of the affine charts of a fan into its toric scheme are morphisms over
`Spec R`. -/
instance isOver_affineChartι (σ : Φ.cones) : (Φ.affineChartι R σ).IsOver (Spec (.of R)) where
  comp_over := Φ.affineChartι_finiteFanSchemeToSpec R σ

/-- A monomial with coefficient one on the torus is a unit. -/
private theorem isUnit_single_denseTorusDualEquiv_symm (m : N →+ ℤ) :
    IsUnit (AddMonoidAlgebra.single ((denseTorusDualEquiv Φ.lattice).symm m) (1 : R)) := by
  refine IsUnit.of_mul_eq_one
    (AddMonoidAlgebra.single ((denseTorusDualEquiv Φ.lattice).symm (-m)) (1 : R)) ?_
  rw [AddMonoidAlgebra.single_mul_single, ← map_add, add_neg_cancel, map_zero, mul_one,
    AddMonoidAlgebra.one_def]

variable [IsDomain R] [Nonempty Φ.cones]

/-- The **rational character** `χ^m` of a character `m : N →+ ℤ` on the toric scheme of a
nonempty fan over a domain: the rational function whose pullback to the zero-cone chart, the split
torus, is the monomial of `m`. -/
noncomputable def functionFieldCharacter :
    Multiplicative (N →+ ℤ) →* (Φ.finiteFanScheme R).functionFieldˣ :=
  let h₀ := Φ.bot_mem (Classical.arbitrary Φ.cones).property
  MonoidHom.toHomUnits <|
    (Φ.affineChartι R ⟨⊥, h₀⟩).functionFieldEquiv.symm.toMonoidHom.comp <|
      (algebraMap (affineChartRing R Φ.lattice ⊥)
        (affineChart R Φ.lattice ⊥).functionField).toMonoidHom.comp <|
        (AddMonoidAlgebra.of R _).comp (denseTorusDualEquiv Φ.lattice).symm.toMultiplicative

/-- On the zero-cone chart, the rational character of `m` is the monomial of `m`. -/
@[simp]
theorem functionFieldMap_affineChartι_bot_functionFieldCharacter
    (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) (m : N →+ ℤ) :
    (Φ.affineChartι R ⟨⊥, h₀⟩).functionFieldMap (Φ.functionFieldCharacter R (ofAdd m)) =
      algebraMap (affineChartRing R Φ.lattice ⊥) (affineChart R Φ.lattice ⊥).functionField
        (AddMonoidAlgebra.single ((denseTorusDualEquiv Φ.lattice).symm m) 1) := by
  rw [← Scheme.Hom.functionFieldEquiv_apply]
  simp [functionFieldCharacter]

/-- On the chart of a cone `σ`, the rational character of `m ∈ σ^∨ ∩ M` is the monomial of `m` in
the coordinate ring `R[σ^∨ ∩ M]`. -/
theorem functionFieldMap_affineChartι_functionFieldCharacter (σ : Φ.cones)
    (m : dualSemigroup Φ.lattice σ.val) :
    (Φ.affineChartι R σ).functionFieldMap (Φ.functionFieldCharacter R (ofAdd m.val)) =
      algebraMap (affineChartRing R Φ.lattice σ.val) (affineChart R Φ.lattice σ.val).functionField
        (AddMonoidAlgebra.single m 1) := by
  have hface := (Φ.isToricCone σ.property).salient.bot_isFaceOf
  have h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem σ.property
  let φ := (faceAffineChartRingMap R Φ.lattice hface).toRingHom
  have : IsDominant (Spec.map (CommRingCat.ofHom φ)) :=
    faceAffineChartMap_def R Φ.lattice hface ▸ ⟨denseRange_faceAffineChartMap R Φ.lattice hface⟩
  -- The zero-cone chart factors through the chart of `σ` by the face map of `⊥ ≼ σ`.
  have hcomp : (Spec.map (CommRingCat.ofHom φ) ≫ Φ.affineChartι R σ).functionFieldMap =
      (Φ.affineChartι R ⟨⊥, h₀⟩).functionFieldMap := by
    congr 1
    rw [← faceAffineChartMap_def]
    exact Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨⊥, h₀⟩) hface
  apply (Spec.map (CommRingCat.ofHom φ)).functionFieldMap.hom.injective
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp, hcomp,
    functionFieldMap_affineChartι_bot_functionFieldCharacter, functionFieldMap_specMap_algebraMap]
  simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, faceAffineChartRingMap_single,
    denseTorusDualEquiv_symm_apply]
  congr 2

/-- Distinct characters give distinct rational characters. -/
theorem functionFieldCharacter_injective : Function.Injective (Φ.functionFieldCharacter R) := by
  have h₀ := Φ.bot_mem (Classical.arbitrary Φ.cones).property
  intro m m' h
  have h' := congrArg (fun f : (Φ.finiteFanScheme R).functionFieldˣ ↦
    (Φ.affineChartι R ⟨⊥, h₀⟩).functionFieldMap (f : (Φ.finiteFanScheme R).functionField)) h
  rw [← ofAdd_toAdd m, ← ofAdd_toAdd m'] at h'
  rw [functionFieldMap_affineChartι_bot_functionFieldCharacter,
    functionFieldMap_affineChartι_bot_functionFieldCharacter] at h'
  have h'' := AddMonoidAlgebra.single_left_injective one_ne_zero
    (IsFractionRing.injective (affineChartRing R Φ.lattice ⊥)
      (affineChart R Φ.lattice ⊥).functionField h')
  exact toAdd.injective ((denseTorusDualEquiv Φ.lattice).symm.injective h'')

variable [IsNoetherianRing R]

/-- A rational function whose pullback to the torus is a unit of its coordinate ring has order
zero at every point of the torus. -/
private theorem ord_eq_zero_of_functionFieldMap_eq_algebraMap
    (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) {f : (Φ.finiteFanScheme R).functionField}
    {u : affineChartRing R Φ.lattice ⊥} (hu : IsUnit u)
    (hf : (Φ.affineChartι R ⟨⊥, h₀⟩).functionFieldMap f =
      algebraMap (affineChartRing R Φ.lattice ⊥) (affineChart R Φ.lattice ⊥).functionField u)
    {x : Φ.finiteFanScheme R} (hx : x ∈ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩)) :
    (Φ.finiteFanScheme R).ord f x = 0 := by
  have := isLocallyNoetherian_of_isOpenImmersion (Φ.affineChartι R ⟨⊥, h₀⟩)
  obtain ⟨y, rfl⟩ := hx
  rw [← ord_functionFieldMap, hf,
    ← germToFunctionField_ΓSpecIso_inv]
  exact Scheme.ord_of_isUnit
    (hu.map (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice ⊥))).inv.hom) (x := y) trivial

/-- A unit of `R` times a rational character has order zero at every point of the torus. -/
theorem ord_algebraMap_mul_functionFieldCharacter (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones)
    (c : Rˣ) (m : N →+ ℤ) {x : Φ.finiteFanScheme R}
    (hx : x ∈ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩)) :
    (Φ.finiteFanScheme R).ord
      (algebraMap R _ (c : R) * Φ.functionFieldCharacter R (ofAdd m)) x = 0 := by
  refine Φ.ord_eq_zero_of_functionFieldMap_eq_algebraMap R h₀
    ((c.isUnit.map (algebraMap R _)).mul (isUnit_single_denseTorusDualEquiv_symm R Φ m)) ?_ hx
  rw [map_mul, Scheme.Hom.functionFieldMap_algebraMap,
    functionFieldMap_affineChartι_bot_functionFieldCharacter, map_mul,
    ← IsScalarTower.algebraMap_apply]

/-- A rational character has order zero at every point of the torus: its divisor is supported
on the toric boundary. -/
theorem ord_functionFieldCharacter (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) (m : N →+ ℤ)
    {x : Φ.finiteFanScheme R} (hx : x ∈ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩)) :
    (Φ.finiteFanScheme R).ord (Φ.functionFieldCharacter R (ofAdd m)) x = 0 := by
  simpa using Φ.ord_algebraMap_mul_functionFieldCharacter R h₀ 1 m hx

/-- **Rational functions without zeros or poles on the torus.** Over a Noetherian integrally
closed domain `R`, a nonzero rational function on the toric scheme with order zero at every
codimension-one point of the torus is a unit of `R` times a rational character. -/
theorem exists_eq_algebraMap_mul_functionFieldCharacter [IsIntegrallyClosed R]
    (h₀ : (⊥ : PointedCone ℝ V) ∈ Φ.cones) (f : (Φ.finiteFanScheme R).functionFieldˣ)
    (hf : ∀ x : CodimensionOnePoint (Φ.finiteFanScheme R),
      (x : Φ.finiteFanScheme R) ∈ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩) →
        (Φ.finiteFanScheme R).ord (f : (Φ.finiteFanScheme R).functionField) x = 0) :
    ∃ (c : Rˣ) (m : N →+ ℤ), (f : (Φ.finiteFanScheme R).functionField) =
      algebraMap R _ (c : R) * Φ.functionFieldCharacter R (ofAdd m) := by
  let j := Φ.affineChartι R ⟨⊥, h₀⟩
  have : IsLocallyNoetherian (affineChart R Φ.lattice ⊥) :=
    isLocallyNoetherian_of_isOpenImmersion j
  -- On the normal torus, `f` is the germ of a unit `u` of the coordinate ring `R[M]`.
  obtain ⟨u, hu⟩ := exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed
      (X := affineChart R Φ.lattice ⊥) (U := ⊤)
      (f := Units.map j.functionFieldMap.hom.toMonoidHom f) (fun y _ ↦ inferInstance) (fun y _ ↦ by
        rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          ord_functionFieldMap]
        have hy := hf (CodimensionOnePoint.mapOfIsOpenImmersion j y)
          ⟨y, (CodimensionOnePoint.coe_mapOfIsOpenImmersion j y).symm⟩
        rwa [CodimensionOnePoint.coe_mapOfIsOpenImmersion] at hy)
  -- A unit of the group algebra `R[M]` is a monomial `c χ^m` with `c ∈ Rˣ`.
  obtain ⟨v, hvu⟩ :=
    u.isUnit.map (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice ⊥))).hom.hom
  obtain ⟨⟨c, a⟩, hca⟩ : ∃ p, AddMonoidAlgebra.unitsEquiv v = p := ⟨_, rfl⟩
  have hv := AddMonoidAlgebra.val_eq_single_unitsEquiv v
  rw [hca] at hv
  refine ⟨c, (a.toAdd : dualSemigroup Φ.lattice ⊥).val, j.functionFieldMap.hom.injective ?_⟩
  have hu' : j.functionFieldMap (f : (Φ.finiteFanScheme R).functionField) =
      algebraMap (affineChartRing R Φ.lattice ⊥) (affineChart R Φ.lattice ⊥).functionField v := by
    rw [← germToFunctionField_ΓSpecIso_inv, hvu, Iso.hom_inv_id_apply, hu]
    simp
  rw [hu', hv, map_mul, Scheme.Hom.functionFieldMap_algebraMap,
    functionFieldMap_affineChartι_bot_functionFieldCharacter,
    IsScalarTower.algebraMap_apply R (affineChartRing R Φ.lattice ⊥), ← map_mul,
    denseTorusDualEquiv_symm_apply]
  congr 1
  simp [AddMonoidAlgebra.single_mul_single]

end TauCeti.Toric.Fan
