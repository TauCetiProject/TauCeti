/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cover.Open
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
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

This file glues these chart maps to a morphism of toric schemes
`X(Φ.changeLattice)_R ⟶ X(Φ)_R` and proves that it is finite over every commutative ring `R`.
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

* `TauCeti.Toric.changeLatticeChartRingMap`, `TauCeti.Toric.changeLatticeChartMap`: the chart
  ring map `R[σ^∨ ∩ M] → R[σ^∨ ∩ M']` and the chart morphism of a change of lattice.
* `TauCeti.Toric.isPullback_faceAffineChartMap_changeLatticeChartMap`: the chart of a face for
  `N'` is the inverse image of its chart for `N` in the chart of the cone for `N'`.
* `TauCeti.Toric.Fan.changeLattice`: the same finite fan, for the lattice `N'`.
* `TauCeti.Toric.Fan.changeLatticeMap`: the glued morphism `X(Φ.changeLattice)_R ⟶ X(Φ)_R`.
* `TauCeti.Toric.Fan.isPullback_affineChartι_changeLatticeMap`: the chart of a cone for `N'`
  is the inverse image of its chart for `N`.
* `TauCeti.Toric.Fan.isFinite_changeLatticeMap`: the glued morphism is finite over every `R`.
* `TauCeti.Toric.Fan.changeLatticeMap_comp_finiteFanSchemeToSpec` and
  `TauCeti.Toric.Fan.finiteFanSchemeMap_comp_changeLatticeMap`: it lies over `Spec R` and
  commutes with coefficient change.
* `TauCeti.Toric.Fan.isOver_changeLatticeMap`: the glued morphism as a morphism over `Spec R`.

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

/-- The chart ring map `R[σ^∨ ∩ M] → R[σ^∨ ∩ M']` of a change of lattice: restriction of
characters along a compatible map `f : N' →+ N` of integral lattices in the same real vector
space, extended `R`-linearly on monomials. -/
noncomputable def changeLatticeChartRingMap (σ : PointedCone ℝ V) :
    affineChartRing R hi σ →ₐ[R] affineChartRing R hi' σ :=
  mapDomainAlgHom R R (dualSemigroupMap hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V)))

/-- The chart ring map of a change of lattice sends the monomial of a character to the monomial
of its restriction. -/
@[simp]
theorem changeLatticeChartRingMap_single (m : dualSemigroup hi σ) (r : R) :
    changeLatticeChartRingMap R hi hi' hf σ (single m r) =
      single (dualSemigroupMap hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V)) m) r := by
  simp [changeLatticeChartRingMap]

/-- As a ring homomorphism, the chart ring map of a change of lattice is the map of monoid
algebras induced by restriction of characters. -/
theorem changeLatticeChartRingMap_toRingHom (σ : PointedCone ℝ V) :
    (changeLatticeChartRingMap R hi hi' hf σ).toRingHom =
      mapDomainRingHom R (dualSemigroupMap hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V))) :=
  (rfl)

/-- Changing the lattice commutes with restriction to a face. -/
theorem faceAffineChartRingMap_comp_changeLatticeChartRingMap (hτσ : τ.IsFaceOf σ) :
    (faceAffineChartRingMap R hi' hτσ).comp (changeLatticeChartRingMap R hi hi' hf σ) =
      (changeLatticeChartRingMap R hi hi' hf τ).comp (faceAffineChartRingMap R hi hτσ) := by
  apply AlgHom.toLinearMap_injective
  ext m : 2
  simpa using congrArg (single · (1 : R)) (Subtype.ext (by ext; simp) :
    AddSubmonoid.inclusion (dualSemigroup_anti hi' hτσ.le)
        (dualSemigroupMap hi' hi f LinearMap.id hf (Set.mapsTo_id (σ : Set V)) m) =
      dualSemigroupMap hi' hi f LinearMap.id hf (Set.mapsTo_id (τ : Set V))
        (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le) m))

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
theorem isPushout_changeLatticeChartRingMap_faceAffineChartRingMap
    (hσ : IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ) :
    IsPushout (CommRingCat.ofHom (changeLatticeChartRingMap R hi hi' hf σ).toRingHom)
      (CommRingCat.ofHom (faceAffineChartRingMap R hi hτσ).toRingHom)
      (CommRingCat.ofHom (faceAffineChartRingMap R hi' hτσ).toRingHom)
      (CommRingCat.ofHom (changeLatticeChartRingMap R hi hi' hf τ).toRingHom) := by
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
      (changeLatticeChartRingMap R hi hi' hf σ).toRingHom) (affineChartRing R hi' τ) := by
    rw [Submonoid.map_powers, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      changeLatticeChartRingMap_single]
    subst hτ'
    exact isLocalization_away_faceAffineChartRingMap_inf_ker R hi'
      ((isLatticeRational_iff_of_comp hi hi' hf).2 hσ).fg m'
  exact CommRingCat.isPushout_of_isLocalization _ _
    (congrArg AlgHom.toRingHom
      (faceAffineChartRingMap_comp_changeLatticeChartRingMap R hi hi' hf hτσ)).symm
    (Submonoid.powers (single m₀ (1 : R)))

/-- The chart morphism of a change of lattice, from the affine chart of a cone for `N'` to its
affine chart for `N`. -/
noncomputable def changeLatticeChartMap (σ : PointedCone ℝ V) :
    affineChart R hi' σ ⟶ affineChart R hi σ :=
  Spec.map (CommRingCat.ofHom (changeLatticeChartRingMap R hi hi' hf σ).toRingHom)

/-- The chart morphism of a change of lattice is the spectrum of the chart ring map. -/
theorem changeLatticeChartMap_def (σ : PointedCone ℝ V) :
    changeLatticeChartMap R hi hi' hf σ =
      Spec.map (CommRingCat.ofHom (changeLatticeChartRingMap R hi hi' hf σ).toRingHom) :=
  (rfl)

/-- The chart morphism of a change of lattice is finite for a lattice-rational cone. -/
theorem isFinite_changeLatticeChartMap (hσ : IsLatticeRational i σ) :
    IsFinite (changeLatticeChartMap R hi hi' hf σ) := by
  rw [changeLatticeChartMap_def, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom,
    changeLatticeChartRingMap_toRingHom]
  exact finite_mapDomainRingHom_dualSemigroupMap hi hi' hf hσ R

/-- Changing the lattice commutes with the face chart morphisms. -/
@[reassoc]
theorem faceAffineChartMap_comp_changeLatticeChartMap (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap R hi' hτσ ≫ changeLatticeChartMap R hi hi' hf σ =
      changeLatticeChartMap R hi hi' hf τ ≫ faceAffineChartMap R hi hτσ := by
  rw [faceAffineChartMap_def, faceAffineChartMap_def, changeLatticeChartMap_def,
    changeLatticeChartMap_def, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ : affineChartRing R hi σ →ₐ[R] affineChartRing R hi' τ ↦
    Spec.map (CommRingCat.ofHom φ.toRingHom))
    (faceAffineChartRingMap_comp_changeLatticeChartRingMap R hi hi' hf hτσ)

/-- For a face `τ` of a lattice-rational cone `σ`, the chart of `τ` for `N'` is the inverse
image of the chart of `τ` for `N` under the chart morphism of `σ`: the face chart morphisms and
the chart morphisms of a change of lattice form a cartesian square. -/
theorem isPullback_faceAffineChartMap_changeLatticeChartMap (hσ : IsLatticeRational i σ)
    (hτσ : τ.IsFaceOf σ) :
    IsPullback (faceAffineChartMap R hi' hτσ) (changeLatticeChartMap R hi hi' hf τ)
      (changeLatticeChartMap R hi hi' hf σ) (faceAffineChartMap R hi hτσ) := by
  rw [faceAffineChartMap_def, faceAffineChartMap_def]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_changeLatticeChartRingMap_faceAffineChartRingMap R hi hi' hf hσ hτσ)

/-- The chart morphism of a change of lattice is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem changeLatticeChartMap_comp_specAlgebraMap (σ : PointedCone ℝ V) :
    changeLatticeChartMap R hi hi' hf σ ≫ Spec.algebraMap R (affineChartRing R hi σ) =
      Spec.algebraMap R (affineChartRing R hi' σ) := by
  rw [changeLatticeChartMap_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
    (changeLatticeChartRingMap R hi hi' hf σ).comp_algebraMap

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Changing the lattice commutes with changing coefficients along `R → S`. -/
@[reassoc]
theorem specAlgebraMap_affineChartRing_comp_changeLatticeChartMap (σ : PointedCone ℝ V) :
    Spec.algebraMap (affineChartRing R hi' σ) (affineChartRing S hi' σ) ≫
        changeLatticeChartMap R hi hi' hf σ =
      changeLatticeChartMap S hi hi' hf σ ≫
        Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ) := by
  rw [changeLatticeChartMap_def, changeLatticeChartMap_def, Spec.algebraMap, Spec.algebraMap,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp
  · intro m
    simp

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

variable (R : Type u) [CommRing R]

-- The chart morphisms of a change of lattice are compatible with the face chart morphisms.
private theorem faceAffineChartMap_comp_changeLatticeChartMap_comp_affineChartι
    {τ σ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) (hσ : σ ∈ Φ.cones) (h : τ.IsFaceOf σ) :
    faceAffineChartMap R hi' h ≫ changeLatticeChartMap R Φ.lattice hi' hf σ ≫
        Φ.affineChartι R ⟨σ, hσ⟩ =
      changeLatticeChartMap R Φ.lattice hi' hf τ ≫ Φ.affineChartι R ⟨τ, hτ⟩ := by
  rw [faceAffineChartMap_comp_changeLatticeChartMap_assoc]
  exact congrArg (changeLatticeChartMap R Φ.lattice hi' hf τ ≫ ·)
    (faceAffineChartMap_comp_affineChartι R (τ := ⟨τ, hτ⟩) (σ := ⟨σ, hσ⟩) h)

/-- The morphism of toric schemes `X(Φ.changeLattice)_R ⟶ X(Φ)_R` of a change of lattice: on the
affine chart of each cone, it is the chart morphism `Spec R[σ^∨ ∩ M'] ⟶ Spec R[σ^∨ ∩ M]` induced
by restricting characters. -/
noncomputable def changeLatticeMap :
    (Φ.changeLattice hi' hf).finiteFanScheme R ⟶ Φ.finiteFanScheme R :=
  (Φ.changeLattice hi' hf).finiteFanSchemeDesc R
    (fun σ ↦ changeLatticeChartMap R Φ.lattice hi' hf σ ≫
      Φ.affineChartι R ⟨σ, (Φ.mem_changeLattice_cones hi' hf).1 σ.property⟩)
    fun _ ↦ Φ.faceAffineChartMap_comp_changeLatticeChartMap_comp_affineChartι hi' hf R _ _ _

/-- On each affine chart, the morphism of a change of lattice is the chart morphism followed by
the inclusion of the chart. -/
@[reassoc (attr := simp)]
theorem affineChartι_changeLatticeMap (σ : (Φ.changeLattice hi' hf).cones) :
    (Φ.changeLattice hi' hf).affineChartι R σ ≫ Φ.changeLatticeMap hi' hf R =
      changeLatticeChartMap R Φ.lattice hi' hf σ ≫
        Φ.affineChartι R ⟨σ, (Φ.mem_changeLattice_cones hi' hf).1 σ.property⟩ :=
  (Φ.changeLattice hi' hf).affineChartι_finiteFanSchemeDesc R _
    (fun _ ↦ Φ.faceAffineChartMap_comp_changeLatticeChartMap_comp_affineChartι hi' hf R _ _ _) σ

/-- The toric scheme for `N'` is glued relative to the affine chart cover of the toric scheme
for `N`: its charts map to the charts for `N` by the chart morphisms of the change of lattice,
and these form cartesian squares with the face chart morphisms. -/
private noncomputable def changeLatticeRelativeGluingData :
    (Φ.affineChartOpenCover R).RelativeGluingData where
  functor := (Φ.changeLattice hi' hf).affineChartDiagram R
  natTrans :=
    { app := fun (σ : Φ.cones) ↦ changeLatticeChartMap R Φ.lattice hi' hf σ
      naturality := fun (τ σ : Φ.cones) g ↦
        faceAffineChartMap_comp_changeLatticeChartMap R Φ.lattice hi' hf
          (Φ.isFaceOf_of_le σ.property τ.property (leOfHom g)) }
  equifibered := fun (τ σ : Φ.cones) g ↦
    isPullback_faceAffineChartMap_changeLatticeChartMap R Φ.lattice hi' hf
      (Φ.isToricCone σ.property).rational (Φ.isFaceOf_of_le σ.property τ.property (leOfHom g))

private theorem changeLatticeMap_eq_toBase :
    Φ.changeLatticeMap hi' hf R = (Φ.changeLatticeRelativeGluingData hi' hf R).toBase := by
  ext σ : 1
  rw [affineChartι_changeLatticeMap]
  exact ((Φ.changeLatticeRelativeGluingData hi' hf R).ι_toBase σ).symm

/-- The affine chart of a cone for `N'` is the inverse image of its affine chart for `N` under
the morphism of a change of lattice. -/
theorem isPullback_affineChartι_changeLatticeMap (σ : (Φ.changeLattice hi' hf).cones) :
    IsPullback (changeLatticeChartMap R Φ.lattice hi' hf σ)
      ((Φ.changeLattice hi' hf).affineChartι R σ)
      (Φ.affineChartι R ⟨σ, (Φ.mem_changeLattice_cones hi' hf).1 σ.property⟩)
      (Φ.changeLatticeMap hi' hf R) := by
  rw [changeLatticeMap_eq_toBase]
  exact (Φ.changeLatticeRelativeGluingData hi' hf R).isPullback_natTrans_ι_toBase σ

/-- **Finite toric morphism of a change of lattice.** For a finite fan `Φ` for `N` and a
compatible map `N' →+ N` of integral lattices in the same real vector space, the morphism of
toric schemes `X(Φ.changeLattice)_R ⟶ X(Φ)_R` is finite over every commutative ring `R`. -/
instance isFinite_changeLatticeMap : IsFinite (Φ.changeLatticeMap hi' hf R) := by
  exact Scheme.OpenCover.of_forall_isPullback (Φ.affineChartOpenCover R) @IsFinite
    fun (σ : Φ.cones) ↦ ⟨_, _, _,
      (Φ.isPullback_affineChartι_changeLatticeMap hi' hf R ⟨σ, σ.property⟩).flip,
      isFinite_changeLatticeChartMap R Φ.lattice hi' hf (Φ.isToricCone σ.property).rational⟩

/-- The morphism of a change of lattice is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem changeLatticeMap_comp_finiteFanSchemeToSpec :
    Φ.changeLatticeMap hi' hf R ≫ Φ.finiteFanSchemeToSpec R =
      (Φ.changeLattice hi' hf).finiteFanSchemeToSpec R := by
  ext σ : 1
  rw [affineChartι_changeLatticeMap_assoc, affineChartι_finiteFanSchemeToSpec,
    affineChartι_finiteFanSchemeToSpec]
  exact changeLatticeChartMap_comp_specAlgebraMap R Φ.lattice hi' hf σ

/-- The morphism of a change of lattice is a morphism over `Spec R`. -/
instance isOver_changeLatticeMap : (Φ.changeLatticeMap hi' hf R).IsOver (Spec (.of R)) where
  comp_over := Φ.changeLatticeMap_comp_finiteFanSchemeToSpec hi' hf R

/-- The morphism of a change of lattice commutes with coefficient change along `R → S`. -/
@[reassoc]
theorem finiteFanSchemeMap_comp_changeLatticeMap (S : Type u) [CommRing S] [Algebra R S] :
    (Φ.changeLattice hi' hf).finiteFanSchemeMap R S ≫ Φ.changeLatticeMap hi' hf R =
      Φ.changeLatticeMap hi' hf S ≫ Φ.finiteFanSchemeMap R S := by
  ext σ : 1
  rw [affineChartι_finiteFanSchemeMap_assoc, affineChartι_changeLatticeMap,
    affineChartι_changeLatticeMap_assoc, affineChartι_finiteFanSchemeMap,
    specAlgebraMap_affineChartRing_comp_changeLatticeChartMap_assoc]

end Fan

end TauCeti.Toric
