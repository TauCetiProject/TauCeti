/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cover.Open
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Morphism
public import TauCeti.Geometry.Toric.Algebraic.ChangeLattice
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal

/-!
# Finite toric morphisms of a change of lattice over an arbitrary ring

Let `i : N →+ V` and `i' : N' →+ V` be integral lattices in the same real vector space and
`f : N' →+ N` a compatible map, `i' n = i (f n)`, so that `f` has finite index. A cone is
lattice rational for `N'` exactly when it is for `N`, so a finite fan `Φ` for `N` has the same
cones as a finite fan `Φ.changeLattice` for `N'`. Restricting characters along `f` gives, for
every cone `σ` and every commutative ring `R`, the chart map `R[σ^∨ ∩ M] → R[σ^∨ ∩ M']`, finite
when `σ` is lattice rational by `TauCeti.Toric.finite_mapDomainRingHom_dualSemigroupMap`.

The change of lattice defines a fan morphism, which induces a morphism of toric schemes
`X(Φ.changeLattice)_R ⟶ X(Φ)_R` by `TauCeti.Toric.FanHom.schemeMap`. This file proves that
the morphism is finite over every commutative ring `R`.
The chart maps commute with face restrictions, and for a face `τ` of `σ` the chart ring of `τ`
for `N'` is the base change of the chart ring of `σ` for `N'` along the localization defining
the chart of `τ` for `N`: a character `m` cutting out `τ` on `σ` restricts to a character cutting
out `τ` for `N'`. So the chart of `σ` for `N'` is exactly the inverse image of the chart of `σ`
for `N`, the toric scheme for `N'` is glued relative to the chart cover of the toric scheme for
`N` (Mathlib's `AlgebraicGeometry.Scheme.Cover.RelativeGluingData`), and finiteness, which is
local on the target, follows chart by chart. The morphism lies over `Spec R` and commutes with
every change of coefficients.

In rank one with `f = e •` the chart map of the positive ray is `q ↦ q'^e`. A subdivision of a
fan, by contrast, gives a proper morphism that need not be finite; it is not of this form.

## Main declarations

* `TauCeti.Toric.isPullback_faceAffineChartMap_coneChartMap`: the chart of a face for
  `N'` is the inverse image of its chart for `N` in the chart of the cone for `N'`.
* `TauCeti.Toric.Fan.changeLattice`: the same finite fan, for the lattice `N'`.
* `TauCeti.Toric.Fan.changeLatticeHom`: the fan morphism induced by a change of lattice.
* `TauCeti.Toric.Fan.affineChartι_comp_schemeMap_changeLatticeHom`: the induced map on charts.
* `TauCeti.Toric.Fan.isPullback_affineChartι_schemeMap_changeLatticeHom`: the chart for `N'`
  is the inverse image of its chart for `N`.
* `TauCeti.Toric.Fan.isFinite_schemeMap_changeLatticeHom`: the induced morphism is finite.

## References

* K.-W. Lan, *Integral models of toroidal compactifications with projective cone
  decompositions*, Int. Math. Res. Not. IMRN 2017, Construction 4.5 and Theorem 6.1(3)–(4).
* M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
  Hilbert pour Γ₁(c, n)*, in *Geometric Aspects of Dwork Theory*, de Gruyter, 2004, Remarque 7.3.
* The Stacks Project, Tag 01LH, for relative gluing.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

/-! ### Chart rings -/

section Ring

variable (R : Type*) [CommSemiring R] {N N' V : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} {i' : N' →+ V} (hi : IsIntegralLattice i)
  (hi' : IsIntegralLattice i') {f : N' →+ N} (hf : ∀ n, i' n = i (f n))
  {σ τ : PointedCone ℝ V}

/-- Changing the lattice commutes with restriction to a face. -/
theorem faceAffineChartRingMap_comp_coneChartRingMap (hτσ : τ.IsFaceOf σ) :
    (faceAffineChartRingMap R hi' hτσ).comp
      (coneChartRingMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V))) =
      (coneChartRingMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (τ : Set V))).comp
        (faceAffineChartRingMap R hi hτσ) := by
  rw [faceAffineChartRingMap_eq_coneChartRingMap, faceAffineChartRingMap_eq_coneChartRingMap,
    coneChartRingMap_comp, coneChartRingMap_comp]
  simp only [AddMonoidHom.comp_id, AddMonoidHom.id_comp, LinearMap.comp_id]

end Ring

/-! ### Chart morphisms -/

section Scheme

universe u

variable (R : Type u) [CommRing R] {N N' : Type u} {V : Type*} [AddCommGroup N]
  [AddCommGroup N'] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {i' : N' →+ V}
  (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i') {f : N' →+ N}
  (hf : ∀ n, i' n = i (f n)) {σ τ : PointedCone ℝ V}

/-- For a face `τ` of a lattice-rational cone `σ`, the chart ring of `τ` for `N'` is the base
change of the chart ring of `σ` for `N'` along the restriction from the chart ring of `σ` to that
of `τ` for `N`. Both restrictions invert the monomial of one character, and the character for
`N'` is the restriction of the character for `N`. -/
theorem isPushout_coneChartRingMap_faceAffineChartRingMap
    (hσ : IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ) :
    IsPushout (CommRingCat.ofHom
      (coneChartRingMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V))).toRingHom)
      (CommRingCat.ofHom (faceAffineChartRingMap R hi hτσ).toRingHom)
      (CommRingCat.ofHom (faceAffineChartRingMap R hi' hτσ).toRingHom)
      (CommRingCat.ofHom
        (coneChartRingMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (τ : Set V))).toRingHom) := by
  obtain ⟨m, hm, hτ⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτσ
  let m₀ : dualSemigroup hi σ := ⟨m, hm⟩
  let m' : dualSemigroup hi' σ :=
    dualSemigroupMap hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V)) m₀
  -- The restricted character cuts out the same face for `N'`.
  have hτ' : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi'.realCharacter m')) = τ := by
    rw [coe_dualSemigroupMap, hi'.realCharacter_comp hi f LinearMap.id hf, LinearMap.comp_id, hτ]
  let := (faceAffineChartRingMap R hi hτσ).toRingHom.toAlgebra
  let := (faceAffineChartRingMap R hi' hτσ).toRingHom.toAlgebra
  have hloc : IsLocalization.Away (single m₀ (1 : R)) (affineChartRing R hi τ) := by
    subst hτ
    exact isLocalization_away_faceAffineChartRingMap_inf_ker R hi hσ.fg m₀
  have hloc' : IsLocalization ((Submonoid.powers (single m₀ (1 : R))).map
      (coneChartRingMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V))).toRingHom)
      (affineChartRing R hi' τ) := by
    rw [Submonoid.map_powers, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coneChartRingMap_single]
    subst hτ'
    exact isLocalization_away_faceAffineChartRingMap_inf_ker R hi'
      ((isLatticeRational_iff_of_comp hi hi' hf).2 hσ).fg m'
  exact CommRingCat.isPushout_of_isLocalization _ _
    (congrArg AlgHom.toRingHom
      (faceAffineChartRingMap_comp_coneChartRingMap R hi hi' hf hτσ)).symm
    (Submonoid.powers (single m₀ (1 : R)))

/-- The chart morphism of a change of lattice is finite for a lattice-rational cone. -/
theorem isFinite_coneChartMap_of_isLatticeRational (hσ : IsLatticeRational i σ) :
    IsFinite (coneChartMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V))) := by
  rw [coneChartMap_def, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom,
    coneChartRingMap_toRingHom]
  exact finite_mapDomainRingHom_dualSemigroupMap hi hi' hf hσ R

/-- Changing the lattice commutes with the face chart morphisms. -/
@[reassoc]
theorem faceAffineChartMap_comp_coneChartMap (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap R hi' hτσ ≫
        coneChartMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V)) =
      coneChartMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (τ : Set V)) ≫
        faceAffineChartMap R hi hτσ := by
  rw [faceAffineChartMap_eq_coneChartMap, faceAffineChartMap_eq_coneChartMap,
    coneChartMap_comp, coneChartMap_comp]
  simp only [AddMonoidHom.comp_id, AddMonoidHom.id_comp, LinearMap.comp_id]

/-- For a face `τ` of a lattice-rational cone `σ`, the chart of `τ` for `N'` is the inverse
image of the chart of `τ` for `N` under the chart morphism of `σ`: the face chart morphisms and
the chart morphisms of a change of lattice form a cartesian square. -/
theorem isPullback_faceAffineChartMap_coneChartMap (hσ : IsLatticeRational i σ)
    (hτσ : τ.IsFaceOf σ) :
    IsPullback (faceAffineChartMap R hi' hτσ)
      (coneChartMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (τ : Set V)))
      (coneChartMap R hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V)))
      (faceAffineChartMap R hi hτσ) := by
  rw [faceAffineChartMap_def, faceAffineChartMap_def, coneChartMap_def, coneChartMap_def]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_coneChartRingMap_faceAffineChartRingMap R hi hi' hf hσ hτσ)

end Scheme

/-! ### Toric schemes of finite fans -/

namespace Fan

universe u

variable {N N' : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} {i' : N' →+ V} (Φ : Fan i) (hi' : IsIntegralLattice i')
  {f : N' →+ N} (hf : ∀ n, i' n = i (f n))

/-- A finite fan for `N`, viewed as a finite fan for an integral lattice `N'` in the same real
vector space that maps compatibly to `N`: it has the same cones, which are lattice rational for
`N'` because they are for `N`. -/
def changeLattice : Fan i' where
  lattice := hi'
  cones := Φ.cones
  finite_cones := Φ.finite_cones
  isToricCone _ hσ := ⟨(isLatticeRational_iff_of_comp Φ.lattice hi' hf).2
    (Φ.isToricCone hσ).rational, (Φ.isToricCone hσ).salient⟩
  mem_of_isFaceOf := Φ.mem_of_isFaceOf
  inf_isFaceOf_left := Φ.inf_isFaceOf_left

/-- Changing the lattice keeps the cones of a fan. -/
@[simp]
theorem changeLattice_cones : (Φ.changeLattice hi' hf).cones = Φ.cones :=
  (rfl)

/-- A cone belongs to the fan with changed lattice exactly when it belongs to the original fan. -/
theorem mem_changeLattice_cones {σ : PointedCone ℝ V} :
    σ ∈ (Φ.changeLattice hi' hf).cones ↔ σ ∈ Φ.cones :=
  Iff.rfl

/-- The fan morphism induced by a change of lattice, with the identity as its real-linear map. -/
def changeLatticeHom : FanHom (Φ.changeLattice hi' hf) Φ where
  latticeMap := f
  realMap := LinearMap.id
  map_lattice := hf
  map_cone σ hσ := ⟨σ, (Φ.mem_changeLattice_cones hi' hf).1 hσ, (PointedCone.map_id σ).le⟩

/-- The lattice map of the fan morphism is the given compatible map. -/
@[simp] theorem changeLatticeHom_latticeMap : (Φ.changeLatticeHom hi' hf).latticeMap = f := (rfl)

/-- The real-linear map of the fan morphism is the identity. -/
@[simp] theorem changeLatticeHom_realMap :
    (Φ.changeLatticeHom hi' hf).realMap = LinearMap.id := (rfl)

variable (R : Type u) [CommRing R]

/-- On each affine chart, the morphism of a change of lattice is the chart morphism followed by
the inclusion of the chart. -/
@[reassoc]
theorem affineChartι_comp_schemeMap_changeLatticeHom (σ : (Φ.changeLattice hi' hf).cones) :
    (Φ.changeLattice hi' hf).affineChartι R σ ≫ (Φ.changeLatticeHom hi' hf).schemeMap R =
      coneChartMap R hi' Φ.lattice f LinearMap.id hf (Set.mapsTo_id (σ : Set V)) ≫
        Φ.affineChartι R ⟨σ, (Φ.mem_changeLattice_cones hi' hf).1 σ.property⟩ := by
  have hσ : Set.MapsTo (Φ.changeLatticeHom hi' hf).realMap (σ : Set V) (σ : Set V) := by
    rw [changeLatticeHom_realMap]
    exact Set.mapsTo_id _
  simpa only [changeLatticeHom_latticeMap, changeLatticeHom_realMap] using
    (Φ.changeLatticeHom hi' hf).affineChartι_comp_schemeMap_of_mapsTo R σ
      ⟨σ, (Φ.mem_changeLattice_cones hi' hf).1 σ.property⟩ hσ

/-- The toric scheme for `N'` is glued relative to the affine chart cover of the toric scheme
for `N`: its charts map to the charts for `N` by the chart morphisms of the change of lattice,
and these form cartesian squares with the face chart morphisms. -/
private noncomputable def changeLatticeRelativeGluingData :
    (Φ.affineChartOpenCover R).RelativeGluingData where
  functor := (Φ.changeLattice hi' hf).affineChartDiagram R
  natTrans :=
    { app := fun (σ : Φ.cones) ↦
        coneChartMap R hi' Φ.lattice f LinearMap.id hf (Set.mapsTo_id (σ : Set V))
      naturality := fun (τ σ : Φ.cones) g ↦
        faceAffineChartMap_comp_coneChartMap R Φ.lattice hi' hf
          (Φ.isFaceOf_of_le σ.property τ.property (leOfHom g)) }
  equifibered := fun (τ σ : Φ.cones) g ↦
    isPullback_faceAffineChartMap_coneChartMap R Φ.lattice hi' hf
      (Φ.isToricCone σ.property).rational (Φ.isFaceOf_of_le σ.property τ.property (leOfHom g))

private theorem schemeMap_changeLatticeHom_eq_toBase :
    (Φ.changeLatticeHom hi' hf).schemeMap R =
      (Φ.changeLatticeRelativeGluingData hi' hf R).toBase := by
  ext σ : 1
  rw [affineChartι_comp_schemeMap_changeLatticeHom]
  exact ((Φ.changeLatticeRelativeGluingData hi' hf R).ι_toBase σ).symm

/-- The affine chart of a cone for `N'` is the inverse image of its affine chart for `N` under
the morphism of a change of lattice. -/
theorem isPullback_affineChartι_schemeMap_changeLatticeHom (σ : (Φ.changeLattice hi' hf).cones) :
    IsPullback (coneChartMap R hi' Φ.lattice f LinearMap.id hf (Set.mapsTo_id (σ : Set V)))
      ((Φ.changeLattice hi' hf).affineChartι R σ)
      (Φ.affineChartι R ⟨σ, (Φ.mem_changeLattice_cones hi' hf).1 σ.property⟩)
      ((Φ.changeLatticeHom hi' hf).schemeMap R) := by
  rw [schemeMap_changeLatticeHom_eq_toBase]
  exact (Φ.changeLatticeRelativeGluingData hi' hf R).isPullback_natTrans_ι_toBase σ

/-- **Finite toric morphism of a change of lattice.** For a finite fan `Φ` for `N` and a
compatible map `N' →+ N` of integral lattices in the same real vector space, the morphism of
toric schemes `X(Φ.changeLattice)_R ⟶ X(Φ)_R` is finite over every commutative ring `R`. -/
instance isFinite_schemeMap_changeLatticeHom :
    IsFinite ((Φ.changeLatticeHom hi' hf).schemeMap R) := by
  exact Scheme.OpenCover.of_forall_isPullback (Φ.affineChartOpenCover R) @IsFinite
    fun (σ : Φ.cones) ↦ ⟨_, _, _,
      (Φ.isPullback_affineChartι_schemeMap_changeLatticeHom hi' hf R ⟨σ, σ.property⟩).flip,
      isFinite_coneChartMap_of_isLatticeRational R Φ.lattice hi' hf
        (Φ.isToricCone σ.property).rational⟩

end Fan

end TauCeti.Toric
