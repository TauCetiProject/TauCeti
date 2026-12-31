/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import TauCeti.Algebra.MonoidAlgebra.Localization
public import TauCeti.Algebra.MonoidAlgebra.Supported
public import TauCeti.AlgebraicGeometry.MonoidAlgebra.BaseChange
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.UniqueFactorization
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Affine toric charts over an arbitrary commutative ring

For a commutative ring `R` and a cone `σ` with dual semigroup `P_σ`, the affine toric chart of
`σ` over `R` is `Spec R[P_σ]`, where `R[P_σ]` is the additive monoid algebra with coefficients
in `R`. No hypothesis is placed on `R`: it may be the zero ring, nonreduced, or non-noetherian,
and nilpotent coefficients are kept.

A face `τ` of `σ` has the larger dual semigroup `P_τ ⊇ P_σ`, and the inclusion induces the
restriction map `R[P_σ] → R[P_τ]`. When `σ` is lattice rational, `τ = σ ⊓ ker m` for a character
`m ∈ P_σ`, and this map is the localization away from the monomial `e_m`: the affine chart of `τ`
is the basic open subscheme of the affine chart of `σ` where `e_m` is invertible. These open
immersions are the maps along which the affine charts of a fan are glued.

A homomorphism `R → S` of coefficient rings changes coefficients in the charts. This commutes
with the face maps, and the square formed by the face maps of `τ ≼ σ` over `R` and over `S` is
cartesian. Both facts follow from the affine base-change square
`TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec`, which identifies `Spec S[P]` with
`Spec R[P] ×_{Spec R} Spec S` with no flatness hypothesis.

## Main declarations

* `TauCeti.Toric.affineChartRing`, `TauCeti.Toric.affineChart`: the coordinate ring `R[P_σ]` and
  the affine toric chart `Spec R[P_σ]`.
* `TauCeti.Toric.faceAffineChartRingMap`, `TauCeti.Toric.faceAffineChartMap`: the restriction map
  and the chart morphism attached to a face inclusion, with identity and composition laws.
* `TauCeti.Toric.IsLatticeRational.exists_isLocalization_away_faceAffineChartRingMap`,
  `TauCeti.Toric.IsLatticeRational.isOpenImmersion_faceAffineChartMap`,
  `TauCeti.Toric.rayMonomial`, and
  `TauCeti.Toric.isLocalization_away_faceAffineChartRingMap_rayCone`: face maps of a lattice
  rational cone are localizations at one monomial and open immersions, and inverting a character
  taking value `1` on `v` localizes the ray-cone chart ring to the zero-cone chart ring.
* `TauCeti.Toric.coneChartRingMap` and `TauCeti.Toric.coneChartMap`: a compatible lattice map
  carrying one cone into another induces the pullback on chart rings and the chart morphism.
* `TauCeti.Toric.coneChartRingMap_id`, `TauCeti.Toric.coneChartMap_id`,
  `TauCeti.Toric.coneChartRingMap_comp`, and `TauCeti.Toric.coneChartMap_comp`: identity and
  composition for cone chart maps.
* `TauCeti.Toric.faceAffineChartRingMap_eq_coneChartRingMap` and
  `TauCeti.Toric.faceAffineChartMap_eq_coneChartMap`: a face inclusion induces the corresponding
  cone chart map for the identity lattice map.
* `TauCeti.Toric.surjective_tensorProduct_lift_faceAffineChartRingMap`: for two lattice-rational
  cones that meet along a common face, its chart ring is a quotient of the tensor product of
  their chart rings.
* `TauCeti.Toric.IsLatticeRational.range_faceAffineChartMap_inf`: the images of two faces meet in
  the image of their intersection.
* `TauCeti.Toric.isPullback_faceAffineChartMap`: coefficient change and face maps form cartesian
  squares.
* `TauCeti.Toric.IsRegularCone.uniqueFactorizationMonoid_affineChartRing` and
  `TauCeti.Toric.uniqueFactorizationMonoid_affineChartRing_bot`: the coordinate ring of a regular
  toric cone (in particular of the zero cone) over a unique factorization domain is factorial.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.2–1.3.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§1.1–1.3.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, 6.1.1–6.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

/-! ### Coordinate rings -/

section Ring

variable (R : Type*) [CommSemiring R] {N V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ τ υ : PointedCone ℝ V}

/-- The coordinate ring `R[P_σ]` of the affine toric chart of a cone `σ` over a commutative ring
`R`: the additive monoid algebra of the dual semigroup of `σ` with coefficients in `R`. -/
abbrev affineChartRing (σ : PointedCone ℝ V) : Type _ :=
  AddMonoidAlgebra R (dualSemigroup hi σ)

variable {R hi} in
/-- The monomial `χ^(m - m)` of the chart ring `R[P_σ]` is `1`. -/
theorem single_sub_self_eq_one (m : N →+ ℤ) (h : m - m ∈ dualSemigroup hi σ) :
    (single ⟨m - m, h⟩ (1 : R) : affineChartRing R hi σ) = 1 :=
  (congrArg (single · (1 : R)) (Subtype.ext (sub_self m))).trans one_def.symm

/-- A face inclusion `τ ≼ σ` induces the restriction map `R[P_σ] → R[P_τ]`, sending the monomial
of a character of `σ` to the monomial of the same character, viewed in the dual semigroup of
`τ`. -/
noncomputable def faceAffineChartRingMap (hτσ : τ.IsFaceOf σ) :
    affineChartRing R hi σ →ₐ[R] affineChartRing R hi τ :=
  mapDomainAlgHom R R (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le))

/-- Restriction along a face sends a monomial to the monomial of the same character. -/
@[simp]
theorem faceAffineChartRingMap_single (hτσ : τ.IsFaceOf σ) (m : dualSemigroup hi σ) (r : R) :
    faceAffineChartRingMap R hi hτσ (single m r) =
      single (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le) m) r := by
  simp [faceAffineChartRingMap]

/-- As a ring homomorphism, restriction along a face is the map of monoid algebras induced by the
inclusion of dual semigroups. -/
theorem faceAffineChartRingMap_toRingHom (hτσ : τ.IsFaceOf σ) :
    (faceAffineChartRingMap R hi hτσ).toRingHom =
      mapDomainRingHom R (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)) := by
  apply AddMonoidAlgebra.ringHom_ext <;> simp

/-- Viewing a chart function in the character algebra is unchanged by face restriction. -/
@[simp]
theorem mapDomain_faceAffineChartRingMap (hτσ : τ.IsFaceOf σ) (x : affineChartRing R hi σ) :
    mapDomain Subtype.val (faceAffineChartRingMap R hi hτσ x) = mapDomain Subtype.val x := by
  have h : (mapDomainRingHom R (dualSemigroup hi τ).subtype).comp
      (faceAffineChartRingMap R hi hτσ).toRingHom =
      mapDomainRingHom R (dualSemigroup hi σ).subtype := by
    apply AddMonoidAlgebra.ringHom_ext <;> simp
  simpa using RingHom.congr_fun h x

/-- The canonical `R`-algebra inclusion `R[P_σ] →ₐ[R] R[M]` of a toric chart ring into the
coordinate ring of the dense torus. -/
noncomputable def chartToTorus (σ : PointedCone ℝ V) :
    affineChartRing R hi σ →ₐ[R] AddMonoidAlgebra R (N →+ ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (dualSemigroup hi σ).subtype

theorem chartToTorus_toRingHom (σ : PointedCone ℝ V) :
    (chartToTorus R hi σ).toRingHom =
      AddMonoidAlgebra.mapDomainRingHom R (dualSemigroup hi σ).subtype := (rfl)

/-- The algebra of the dense torus over a chart ring, induced by the chart inclusion. -/
noncomputable abbrev chartToTorusAlgebra (σ : PointedCone ℝ V) :
    Algebra (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
  (chartToTorus R hi σ).toRingHom.toAlgebra

/-- Under the chart-to-torus algebra structure, its structure map is the chart inclusion. -/
@[simp] theorem algebraMap_eq_chartToTorus (σ : PointedCone ℝ V) :
    letI := chartToTorusAlgebra R hi σ
    algebraMap (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      (chartToTorus R hi σ).toRingHom :=
  RingHom.algebraMap_toAlgebra _

/-- The chart inclusion gives a scalar tower from the base ring through the chart to the torus. -/
theorem chartToTorus_isScalarTower (σ : PointedCone ℝ V) :
    letI := chartToTorusAlgebra R hi σ
    IsScalarTower R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) :=
  IsScalarTower.of_algHom (chartToTorus R hi σ)

/-- The chart-to-torus inclusion is the induced algebra homomorphism in the scalar tower. -/
theorem isScalarTower_toAlgHom_eq_chartToTorus (σ : PointedCone ℝ V) :
    letI := chartToTorusAlgebra R hi σ
    haveI := chartToTorus_isScalarTower R hi σ
    IsScalarTower.toAlgHom R (affineChartRing R hi σ) (AddMonoidAlgebra R (N →+ ℤ)) =
      chartToTorus R hi σ := by
  apply AlgHom.ext
  intro x
  rw [IsScalarTower.toAlgHom_apply, algebraMap_eq_chartToTorus]
  exact congrFun (AlgHom.coe_toRingHom (chartToTorus R hi σ)) x

/-- A torus Laurent polynomial comes from the chart exactly when its support is in the dual
semigroup. -/
theorem mem_range_chartToTorus_iff (σ : PointedCone ℝ V) {c : AddMonoidAlgebra R (N →+ ℤ)} :
    c ∈ Set.range (chartToTorus R hi σ) ↔
      c ∈ AddMonoidAlgebra.supported R R (dualSemigroup hi σ : Set (N →+ ℤ)) := by
  rw [← AlgHom.coe_toRingHom, ← AlgHom.toRingHom_eq_coe, chartToTorus_toRingHom]
  exact AddSubmonoid.mem_range_mapDomainRingHom_subtype _

variable {R hi}
@[simp] theorem chartToTorus_single (σ : PointedCone ℝ V) (m : dualSemigroup hi σ) (r : R) :
    chartToTorus R hi σ (single m r) = single (m : N →+ ℤ) r := by simp [chartToTorus]

/-- The inclusion of an affine chart ring into the torus ring is injective. -/
theorem chartToTorus_injective (σ : PointedCone ℝ V) : Function.Injective (chartToTorus R hi σ) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
@[simp] theorem chartToTorus_comp_faceAffineChartRingMap {σ τ : PointedCone ℝ V}
    (hτσ : τ.IsFaceOf σ) :
    (chartToTorus R hi τ).comp (faceAffineChartRingMap R hi hτσ) = chartToTorus R hi σ :=
  AlgHom.ext (mapDomain_faceAffineChartRingMap R hi hτσ)

variable (R hi)

/-- The zero-cone inclusion is the algebra equivalence induced by the dual lattice. -/
theorem chartToTorus_bot_eq :
    chartToTorus R hi ⊥ = (AddMonoidAlgebra.domCongr R R (denseTorusDualEquiv hi)).toAlgHom := by
  rw [chartToTorus, AddMonoidAlgebra.domCongr_toAlgHom]
  congr 1
  exact AddMonoidHom.ext fun m ↦ (denseTorusDualEquiv_apply hi m).symm

/-- Restriction to a cone viewed as its own face is the identity. -/
@[simp]
theorem faceAffineChartRingMap_id :
    faceAffineChartRingMap R hi (PointedCone.IsFaceOf.refl σ) =
      AlgHom.id R (affineChartRing R hi σ) := by
  apply AlgHom.toLinearMap_injective
  ext m : 2
  simpa using congrArg (single · (1 : R)) (Subtype.ext rfl :
    AddSubmonoid.inclusion (dualSemigroup_anti hi le_rfl) m = m)

/-- Restriction through two successive face inclusions is restriction along their composite. -/
@[simp]
theorem faceAffineChartRingMap_comp (hυτ : υ.IsFaceOf τ) (hτσ : τ.IsFaceOf σ) :
    (faceAffineChartRingMap R hi hυτ).comp (faceAffineChartRingMap R hi hτσ) =
      faceAffineChartRingMap R hi (hυτ.trans hτσ) := by
  apply AlgHom.toLinearMap_injective
  ext m : 2
  simpa using congrArg (single · (1 : R)) (Subtype.ext rfl :
    AddSubmonoid.inclusion (dualSemigroup_anti hi hυτ.le)
      (AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le) m) =
    AddSubmonoid.inclusion (dualSemigroup_anti hi (hυτ.trans hτσ).le) m)

/-- Changing coefficients along `R → S` commutes with restriction to a face. -/
theorem faceAffineChartRingMap_comp_algebraMap (S : Type*) [CommSemiring S] [Algebra R S]
    (hτσ : τ.IsFaceOf σ) :
    (faceAffineChartRingMap S hi hτσ).toRingHom.comp
        (algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ)) =
      (algebraMap (affineChartRing R hi τ) (affineChartRing S hi τ)).comp
        (faceAffineChartRingMap R hi hτσ).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp
  · intro m
    simp

/-- For a character `m` in the dual semigroup of a finitely generated cone `σ`, restriction from
`R[P_σ]` to the coordinate ring of the face `σ ⊓ ker m` is the localization away from the monomial
of `m`. -/
theorem isLocalization_away_faceAffineChartRingMap_inf_ker (hσ : σ.FG) (m : dualSemigroup hi σ) :
    letI := (faceAffineChartRingMap R hi
      (PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup hi m).1 m.property))).toRingHom.toAlgebra
    IsLocalization.Away (single m (1 : R))
      (affineChartRing R hi
        (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m)))) := by
  rw [faceAffineChartRingMap_toRingHom]
  refine AddMonoidAlgebra.isLocalization_away_mapDomainRingHom R _
    (AddSubmonoid.inclusion_injective _) m ?_ fun y ↦ ?_
  · -- The image of `m` is an additive unit because `-m` lies in the dual semigroup of the face.
    refine ⟨⟨_, ⟨-(m : N →+ ℤ), neg_mem_dualSemigroup_inf_ker hi σ m⟩, ?_, ?_⟩, rfl⟩ <;>
      ext1 <;> simp
  · obtain ⟨n, hn⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ m.property y.property
    exact ⟨n, ⟨_, hn⟩, Subtype.ext (by simp)⟩

/-- For a face `τ` of a lattice-rational cone `σ`, restriction from `R[P_σ]` to `R[P_τ]` is the
localization away from the monomial of a character in the dual semigroup of `σ`. -/
theorem IsLatticeRational.exists_isLocalization_away_faceAffineChartRingMap
    (hσ : IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ) :
    ∃ m : dualSemigroup hi σ,
      letI := (faceAffineChartRingMap R hi hτσ).toRingHom.toAlgebra
      IsLocalization.Away (single m (1 : R)) (affineChartRing R hi τ) := by
  obtain ⟨m, hm, rfl⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτσ
  exact ⟨⟨m, hm⟩, isLocalization_away_faceAffineChartRingMap_inf_ker R hi hσ.fg ⟨m, hm⟩⟩

/-! ### Ray cone localization -/

/-- The monomial `z^e` in `affineChartRing R hi (rayCone i v)` for `e v = 1`. -/
noncomputable abbrev rayMonomial {v : N} (e : N →+ ℤ) (he : e v = 1) :
    affineChartRing R hi (rayCone i v) :=
  single (rayCharacter hi e he) 1

/-- The `affineChartRing R hi (rayCone i v)`-algebra structure on `affineChartRing R hi ⊥`
given by the face restriction map. -/
noncomputable abbrev rayToBotAlgebra (v : N) :
    Algebra (affineChartRing R hi (rayCone i v))
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v)).toRingHom.toAlgebra

@[simp] theorem algebraMap_rayToBotAlgebra {v : N} (x : affineChartRing R hi (rayCone i v)) :
    letI := rayToBotAlgebra R hi v
    algebraMap _ (affineChartRing R hi (⊥ : PointedCone ℝ V)) x =
      faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) x := (rfl)

private theorem rayCone_inf_ker_eq_bot {v : N} {e : N →+ ℤ} (he : e v = 1) :
    rayCone i v ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter e)) = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨r, _, rfl⟩ := (mem_rayCone_iff i v x).mp hx.1
  have hr := LinearMap.mem_ker.mp hx.2
  rw [map_smul, hi.realCharacter_apply, he, Int.cast_one, smul_eq_mul, mul_one] at hr
  simp [hr]

/-- Inverting a character `e` with `e v = 1` localizes the chart ring of `rayCone i v` to the
zero-cone chart ring. -/
theorem isLocalization_away_faceAffineChartRingMap_rayCone {v : N} {e : N →+ ℤ}
    (he : e v = 1) :
    letI := rayToBotAlgebra R hi v
    IsLocalization.Away (rayMonomial R hi e he)
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) := by
  have transport (τ : PointedCone ℝ V) (hτ : τ.IsFaceOf (rayCone i v)) (hbot : τ = ⊥)
      (hloc : letI := (faceAffineChartRingMap R hi hτ).toRingHom.toAlgebra
        IsLocalization.Away (rayMonomial R hi e he) (affineChartRing R hi τ)) :
      letI := rayToBotAlgebra R hi v
      IsLocalization.Away (rayMonomial R hi e he)
        (affineChartRing R hi (⊥ : PointedCone ℝ V)) := by
    subst τ
    exact hloc
  have hfg : (rayCone i v).FG := by
    rw [rayCone_def]
    exact (isToricCone_hull_singleton i v).fg
  exact transport _ _ (by rw [rayCharacter_val]; exact rayCone_inf_ker_eq_bot hi he)
    (isLocalization_away_faceAffineChartRingMap_inf_ker R hi hfg (rayCharacter hi e he))

/-- The face-restriction algebra structure from the ray chart to the zero-cone chart. -/
noncomputable scoped instance instRayToBotAlgebra {v : N} :
    Algebra (affineChartRing R hi (rayCone i v))
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  rayToBotAlgebra R hi v

/-- The zero-cone chart ring is the localization of the ray chart ring away from
the monomial of a character `e` with `e v = 1`. -/
scoped instance instIsLocalizationAwayRayMonomial {v : N} (e : N →+ ℤ) (he : e v = 1) :
    IsLocalization.Away (rayMonomial R hi e he)
      (affineChartRing R hi (⊥ : PointedCone ℝ V)) :=
  isLocalization_away_faceAffineChartRingMap_rayCone R hi he

/-- For lattice-rational cones meeting along a common face, the tensor product of the
two chart rings surjects onto the ring of the intersection. -/
theorem surjective_tensorProduct_lift_faceAffineChartRingMap (hi : IsIntegralLattice i)
    (R : Type*) [CommSemiring R] {σ τ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (hτ : IsLatticeRational i τ) (hL : (σ ⊓ τ).IsFaceOf σ) (hR : (σ ⊓ τ).IsFaceOf τ) :
    Function.Surjective (Algebra.TensorProduct.lift
      (faceAffineChartRingMap R hi hL)
      (faceAffineChartRingMap R hi hR)
      fun _ _ ↦ .all _ _) := by
  let μ := Algebra.TensorProduct.lift
    (faceAffineChartRingMap R hi hL)
    (faceAffineChartRingMap R hi hR)
    fun _ _ ↦ .all _ _
  intro x
  refine AddMonoidAlgebra.induction_linear x ⟨0, map_zero μ⟩ ?_ ?_
  · rintro a b ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, map_add μ x₁ x₂⟩
  · intro m r
    have hmem : (m : N →+ ℤ) ∈
        dualSemigroup hi σ ⊔ dualSemigroup hi τ := by
      rw [← dualSemigroup_inf_eq_sup hi hσ hτ hL hR]
      exact m.property
    obtain ⟨m₁, hm₁, m₂, hm₂, hm⟩ := AddSubmonoid.mem_sup.mp hmem
    refine ⟨single (⟨m₁, hm₁⟩ : dualSemigroup hi σ) r ⊗ₜ[R]
      single (⟨m₂, hm₂⟩ : dualSemigroup hi τ) (1 : R), ?_⟩
    simp only [Algebra.TensorProduct.lift_tmul, faceAffineChartRingMap_single,
      single_mul_single, mul_one]
    congr 1
    exact Subtype.ext hm

variable {v : N}

/-- On the zero cone a monomial retains the underlying lattice character. -/
theorem faceAffineChartRingMap_bot_single (h : (⊥ : PointedCone ℝ V).IsFaceOf σ)
    (a : dualSemigroup hi σ) (r : R) :
    faceAffineChartRingMap R hi h (single a r) = single ⟨a.val, by simp⟩ r := by
  rw [faceAffineChartRingMap_single]
  exact congrArg (single · r) (Subtype.ext (AddSubmonoid.coe_inclusion ..))

/-- The ray monomial restricts to its character on the torus. -/
@[simp↓] theorem faceAffineChartRingMap_rayMonomial {v : N} (e : N →+ ℤ) (he : e v = 1) :
    faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) (rayMonomial R hi e he) =
      single ⟨e, by simp⟩ (1 : R) := by
  rw [rayMonomial, faceAffineChartRingMap_single]
  exact congrArg (single · (1 : R)) (Subtype.ext (rayCharacter_val ..))

/-- Torus ring maps agreeing on scalars and characters vanishing on `v` agree everywhere
if the images of the opposite splitting monomials multiply to one. -/
theorem ringHom_ext_bot_of_map_single_mul_map_single_neg
    {B : Type*} [Semiring B] {e : N →+ ℤ} (he : e v = 1)
    {β₀ β₁ : affineChartRing R hi ⊥ →+* B}
    (hR : ∀ r : R, β₀ (algebraMap R _ r) = β₁ (algebraMap R _ r))
    (hcommon : ∀ (a₀ : N →+ ℤ), a₀ v = 0 →
      β₀ (single ⟨a₀, by simp⟩ 1) = β₁ (single ⟨a₀, by simp⟩ 1))
    (hinv : β₀ (single ⟨e, by simp⟩ 1) * β₁ (single ⟨-e, by simp⟩ 1) = 1) :
    β₀ = β₁ := by
  have hneg (β : affineChartRing R hi ⊥ →+* B) :
      β (single ⟨-e, by simp⟩ (1 : R)) * β (single ⟨e, by simp⟩ (1 : R)) = 1 := by
    exact AddMonoidAlgebra.map_single_one_mul_map_single_one_eq_one β (by ext x; simp)
  have heq_e := (left_inv_eq_right_inv hinv (hneg β₁)).symm
  let := rayToBotAlgebra R hi v
  let := instIsLocalizationAwayRayMonomial R hi e he
  apply IsLocalization.ringHom_ext (Submonoid.powers (rayMonomial R hi e he))
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun a ↦ ?_)
  · simp only [RingHom.comp_apply, algebraMap_rayToBotAlgebra, faceAffineChartRingMap_bot_single]
    have hs := hR r
    simp only [AddMonoidAlgebra.coe_algebraMap] at hs
    exact hs
  simp only [RingHom.comp_apply, algebraMap_rayToBotAlgebra, faceAffineChartRingMap_bot_single]
  have h := (mem_dualSemigroup_rayCone_iff hi v _).mp a.property
  let k := (a.val v).toNat
  have hsp : single (⟨a.val, by simp⟩ : dualSemigroup hi ⊥) (1 : R) =
      single ⟨a.val - k • e, by simp⟩ 1 * (single ⟨e, by simp⟩ 1) ^ k := by
    rw [single_pow, one_pow, single_mul_single, one_mul]; congr 1; ext x; simp
  rw [hsp, map_mul, map_mul, map_pow, map_pow,
    hcommon _ (by simp [k, he, Int.toNat_of_nonneg h]),
    heq_e]

end Ring

/-! ### Affine charts -/

section Scheme

universe u

/- Morphisms of schemes require a common universe, so the coefficient ring and the lattice live
in the same universe; the ambient real vector space remains universe polymorphic. -/
variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) {σ τ υ : PointedCone ℝ V}

/-- The affine toric chart `Spec R[P_σ]` of a cone `σ` over a commutative ring `R`. -/
noncomputable abbrev affineChart (σ : PointedCone ℝ V) : Scheme.{u} :=
  Spec (.of (affineChartRing R hi σ))

/-- The chart morphism attached to a face inclusion `τ ≼ σ`, from the affine chart of `τ` to the
affine chart of `σ`. -/
noncomputable def faceAffineChartMap (hτσ : τ.IsFaceOf σ) :
    affineChart R hi τ ⟶ affineChart R hi σ :=
  Spec.map (CommRingCat.ofHom (faceAffineChartRingMap R hi hτσ).toRingHom)

/-- The face chart morphism is the spectrum of the restriction map. -/
theorem faceAffineChartMap_def (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap R hi hτσ =
      Spec.map (CommRingCat.ofHom (faceAffineChartRingMap R hi hτσ).toRingHom) :=
  (rfl)

/-- The chart of a face is dense in the chart of its cone. The restriction on coordinate rings
is injective because distinct characters remain distinct under the inclusion of dual semigroups. -/
theorem denseRange_faceAffineChartMap (hτσ : τ.IsFaceOf σ) :
    DenseRange (faceAffineChartMap R hi hτσ) := by
  have hinj : Function.Injective (faceAffineChartRingMap R hi hτσ) :=
    AddMonoidAlgebra.mapDomain_injective (AddSubmonoid.inclusion_injective _)
  rw [faceAffineChartMap_def]
  exact RingHom.denseRange_comap_of_injective _ hinj

/-- The chart morphism of a cone viewed as its own face is the identity. -/
@[simp]
theorem faceAffineChartMap_id :
    faceAffineChartMap R hi (PointedCone.IsFaceOf.refl σ) = 𝟙 (affineChart R hi σ) := by
  rw [faceAffineChartMap_def, faceAffineChartRingMap_id]
  exact Spec.map_id _

/-- The chart morphism of a composite face inclusion is the composite of the chart morphisms. -/
@[reassoc (attr := simp)]
theorem faceAffineChartMap_comp (hυτ : υ.IsFaceOf τ) (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap R hi hυτ ≫ faceAffineChartMap R hi hτσ =
      faceAffineChartMap R hi (hυτ.trans hτσ) := by
  rw [faceAffineChartMap_def, faceAffineChartMap_def, faceAffineChartMap_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← faceAffineChartRingMap_comp R hi hυτ hτσ]
  rfl

/-- Face chart morphisms are morphisms over `Spec R`. -/
@[reassoc (attr := simp)]
theorem faceAffineChartMap_comp_specAlgebraMap (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap R hi hτσ ≫ Spec.algebraMap R (affineChartRing R hi σ) =
      Spec.algebraMap R (affineChartRing R hi τ) := by
  rw [faceAffineChartMap_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
    (faceAffineChartRingMap R hi hτσ).comp_algebraMap

/-- If the face `τ` of a finitely generated cone `σ` is cut out by a character `m` in the dual
semigroup of `σ`, the image of the affine chart of `τ` in that of `σ` is the basic open set where
the monomial of `m` does not vanish. -/
theorem range_faceAffineChartMap (hσ : σ.FG) (hτσ : τ.IsFaceOf σ)
    (m : dualSemigroup hi σ)
    (hm : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m)) = τ) :
    Set.range (faceAffineChartMap R hi hτσ) =
      (PrimeSpectrum.basicOpen (single m (1 : R)) :
        Set (PrimeSpectrum (affineChartRing R hi σ))) := by
  subst hm
  let := (faceAffineChartRingMap R hi hτσ).toRingHom.toAlgebra
  have := isLocalization_away_faceAffineChartRingMap_inf_ker R hi hσ m
  rw [faceAffineChartMap_def]
  exact PrimeSpectrum.localization_away_comap_range _ _

namespace IsLatticeRational

/-- For a face `τ` of a lattice-rational cone `σ`, the chart morphism from the affine chart of `τ`
to that of `σ` is an open immersion. -/
theorem isOpenImmersion_faceAffineChartMap (hσ : IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ) :
    IsOpenImmersion (faceAffineChartMap R hi hτσ) := by
  obtain ⟨m, hm⟩ := hσ.exists_isLocalization_away_faceAffineChartRingMap R hi hτσ
  let := (faceAffineChartRingMap R hi hτσ).toRingHom.toAlgebra
  have h := IsOpenImmersion.of_isLocalization (S := affineChartRing R hi τ) (single m (1 : R))
  rwa [RingHom.algebraMap_toAlgebra] at h

/-- For two faces `τ` and `υ` of a lattice-rational cone `σ`, the image of the affine chart of
`τ ⊓ υ` in that of `σ` is the intersection of the images of the affine charts of `τ` and `υ`. -/
theorem range_faceAffineChartMap_inf (hσ : IsLatticeRational i σ) (hτσ : τ.IsFaceOf σ)
    (hυσ : υ.IsFaceOf σ) :
    Set.range (faceAffineChartMap R hi (hτσ.inf_left hυσ)) =
      Set.range (faceAffineChartMap R hi hτσ) ∩ Set.range (faceAffineChartMap R hi hυσ) := by
  obtain ⟨m₁, hm₁, h₁⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτσ
  obtain ⟨m₂, hm₂, h₂⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hυσ
  have single_add_one : single (⟨m₁, hm₁⟩ + ⟨m₂, hm₂⟩ : dualSemigroup hi σ) (1 : R) =
      single ⟨m₁, hm₁⟩ 1 * single ⟨m₂, hm₂⟩ 1 := by
    rw [single_mul_single, mul_one]
  rw [range_faceAffineChartMap R hi hσ.fg hτσ ⟨m₁, hm₁⟩ h₁,
    range_faceAffineChartMap R hi hσ.fg hυσ ⟨m₂, hm₂⟩ h₂,
    range_faceAffineChartMap R hi hσ.fg _ (⟨m₁, hm₁⟩ + ⟨m₂, hm₂⟩)
      (by rw [AddSubmonoid.coe_add, map_add, PointedCone.inf_ker_add
        ((mem_dualSemigroup hi m₁).1 hm₁) ((mem_dualSemigroup hi m₂).1 hm₂), h₁, h₂]),
    single_add_one, PrimeSpectrum.basicOpen_mul]
  exact TopologicalSpace.Opens.coe_inf ..

end IsLatticeRational

/-! ### Change of coefficients -/

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Changing coefficients along `R → S` commutes with the face chart morphisms. -/
@[reassoc]
theorem faceAffineChartMap_comp_specAlgebraMap_affineChartRing (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap S hi hτσ ≫
        Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ) =
      Spec.algebraMap (affineChartRing R hi τ) (affineChartRing S hi τ) ≫
        faceAffineChartMap R hi hτσ := by
  rw [faceAffineChartMap_def, faceAffineChartMap_def, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    faceAffineChartRingMap_comp_algebraMap R hi S hτσ]

/-- The face chart morphisms of `τ ≼ σ` over `R` and over `S` form a cartesian square with the
coefficient changes: the face chart over `S` is the inverse image of the face chart over `R`. -/
theorem isPullback_faceAffineChartMap (hτσ : τ.IsFaceOf σ) :
    IsPullback (faceAffineChartMap S hi hτσ)
      (Spec.algebraMap (affineChartRing R hi τ) (affineChartRing S hi τ))
      (Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ))
      (faceAffineChartMap R hi hτσ) := by
  refine IsPullback.of_right ?_ (faceAffineChartMap_comp_specAlgebraMap_affineChartRing R hi S hτσ)
    (AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S (dualSemigroup hi σ)).flip
  simpa using (AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S (dualSemigroup hi τ)).flip

/-- Pullback along a face chart inclusion precomposes with its map of coordinate rings. -/
@[simp↓] theorem comp_faceAffineChartMap_specHomRingHom {σ τ : PointedCone ℝ V}
    (h : τ.IsFaceOf σ) {P : Scheme.{u}} (f : P ⟶ affineChart R hi τ) :
    (f ≫ faceAffineChartMap R hi h).specHomRingHom =
      f.specHomRingHom.comp (faceAffineChartRingMap R hi h).toRingHom := by
  rw [faceAffineChartMap_def, Scheme.Hom.comp_SpecMap_specHomRingHom]

/-- A lift of the coordinate map to a face gives a factorization through its affine chart. -/
theorem eq_toSpecΓ_comp_SpecMap_comp_faceAffineChartMap {σ τ : PointedCone ℝ V}
    (h : τ.IsFaceOf σ) {P : Scheme.{u}} (f : P ⟶ affineChart R hi σ)
    (β : affineChartRing R hi τ →+* Γ(P, ⊤))
    (hβ : ∀ x, β (faceAffineChartRingMap R hi h x) = f.specHomRingHom x) :
    f = P.toSpecΓ ≫ Spec.map (CommRingCat.ofHom β) ≫ faceAffineChartMap R hi h := by
  rw [faceAffineChartMap_def, ← Spec.map_comp]
  rw [Scheme.Hom.specHomRingHom_def] at hβ
  exact (Scheme.toSpecΓ_SpecMap_eq_iff.mpr (CommRingCat.hom_ext (RingHom.ext hβ))).symm

end Scheme

/-! ### Factoriality of regular affine toric charts -/

section RegularChart

/-- The coordinate ring of a regular toric cone over a unique factorization domain is a unique
factorization domain, being isomorphic to a mixed polynomial–Laurent ring `R[(ToricRay σ →₀ ℕ) ×
(Fin l →₀ ℤ)]`. -/
theorem IsRegularCone.uniqueFactorizationMonoid_affineChartRing
    (R : Type*) [CommRing R] [UniqueFactorizationMonoid R]
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsRegularCone i σ) :
    UniqueFactorizationMonoid (affineChartRing R hi σ) := by
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  have e := regularDualSemigroupEquiv hi hσ.toIsToricCone hb
  exact (mapDomainRingEquiv R e).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- Over a unique factorization domain, the coordinate ring `R[M]` of the dense torus is a unique
factorization domain. -/
instance uniqueFactorizationMonoid_affineChartRing_bot (R : Type*) [CommRing R]
    [UniqueFactorizationMonoid R] {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (hi : IsIntegralLattice i) :
    UniqueFactorizationMonoid (affineChartRing R hi ⊥) :=
  (isRegularCone_bot hi).uniqueFactorizationMonoid_affineChartRing R hi

end RegularChart

/-! ### Cone chart morphisms -/

section ConeChartRing

variable (R : Type*) [CommSemiring R] {N N' N'' V V' V'' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} {υ : PointedCone ℝ V''}

/-- The `R`-algebra map `R[P_τ] →ₐ[R] R[P_σ]` induced by a compatible map of integral lattices
carrying the cone `σ` into `τ`. -/
noncomputable def coneChartRingMap (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    affineChartRing R hi' τ →ₐ[R] affineChartRing R hi σ :=
  mapDomainAlgHom R R (dualSemigroupMap hi hi' f g hfg hστ)

theorem coneChartRingMap_toRingHom (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    (coneChartRingMap R hi hi' f g hfg hστ).toRingHom =
      mapDomainRingHom R (dualSemigroupMap hi hi' f g hfg hστ) := (rfl)

/-- The cone chart ring map sends a character monomial to the monomial of its pullback. -/
@[simp]
theorem coneChartRingMap_single (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) (m : dualSemigroup hi' τ) (r : R) :
    coneChartRingMap R hi hi' f g hfg hστ (single m r) =
      single (dualSemigroupMap hi hi' f g hfg hστ m) r := by
  simp [coneChartRingMap]

/-- The cone chart ring map of the identity is the identity. -/
@[simp]
theorem coneChartRingMap_id (hi : IsIntegralLattice i) :
    coneChartRingMap R hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
        (Set.mapsTo_id (σ : Set V)) =
      AlgHom.id R (affineChartRing R hi σ) := by
  rw [coneChartRingMap, dualSemigroupMap_id, AddMonoidAlgebra.mapDomainAlgHom_id]

/-- Cone chart ring maps compose contravariantly. -/
@[simp]
theorem coneChartRingMap_comp (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (hi'' : IsIntegralLattice i'') (f : N →+ N') (f' : N' →+ N'')
    (g : V →ₗ[ℝ] V') (g' : V' →ₗ[ℝ] V'')
    (hfg : ∀ n, g (i n) = i' (f n)) (hf'g' : ∀ n, g' (i' n) = i'' (f' n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V'))
    (hτυ : Set.MapsTo g' (τ : Set V') (υ : Set V'')) :
    (coneChartRingMap R hi hi' f g hfg hστ).comp
        (coneChartRingMap R hi' hi'' f' g' hf'g' hτυ) =
      coneChartRingMap R hi hi'' (f'.comp f) (g' ∘ₗ g)
        (fun n ↦ by simp [hfg, hf'g']) (hτυ.comp hστ) := by
  unfold coneChartRingMap
  rw [dualSemigroupMap_comp, AddMonoidAlgebra.mapDomainAlgHom_comp]

/-- Face restriction is the special case of `coneChartRingMap` for the identity lattice map. -/
theorem faceAffineChartRingMap_eq_coneChartRingMap (hi : IsIntegralLattice i)
    {τ σ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    faceAffineChartRingMap R hi hτσ =
      coneChartRingMap R hi hi (AddMonoidHom.id N) (LinearMap.id : V →ₗ[ℝ] V) (fun _ ↦ rfl)
        (show Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (τ : Set V) (σ : Set V) from
          fun _ hx ↦ hτσ.le hx) := by
  apply AlgHom.toRingHom_injective
  refine (faceAffineChartRingMap_toRingHom R hi hτσ).trans ?_
  have h : Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (τ : Set V) (σ : Set V) :=
    fun _ hx ↦ hτσ.le hx
  rw [← AlgHom.toRingHom_eq_coe, coneChartRingMap_toRingHom]
  exact congrArg (mapDomainRingHom R) (show AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le) =
      dualSemigroupMap hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl) h from
    AddMonoidHom.ext fun m ↦ Subtype.ext (coe_dualSemigroupMap_id hi h m).symm)

/-- Cone chart ring maps commute with the restrictions to compatible faces. -/
theorem faceAffineChartRingMap_comp_coneChartRingMap (hi : IsIntegralLattice i)
    (hi' : IsIntegralLattice i') {σ₀ : PointedCone ℝ V} {τ₀ : PointedCone ℝ V'}
    (hσ₀ : σ₀.IsFaceOf σ) (hτ₀ : τ₀.IsFaceOf τ)
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V'))
    (hσ₀τ₀ : Set.MapsTo g (σ₀ : Set V) (τ₀ : Set V')) :
    (faceAffineChartRingMap R hi hσ₀).comp (coneChartRingMap R hi hi' f g hfg hστ) =
      (coneChartRingMap R hi hi' f g hfg hσ₀τ₀).comp (faceAffineChartRingMap R hi' hτ₀) := by
  rw [faceAffineChartRingMap_eq_coneChartRingMap, faceAffineChartRingMap_eq_coneChartRingMap,
    coneChartRingMap_comp, coneChartRingMap_comp]
  simp only [AddMonoidHom.comp_id, AddMonoidHom.id_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- Changing coefficients commutes with the cone chart ring map. -/
theorem coneChartRingMap_comp_algebraMap (S : Type*) [CommSemiring S] [Algebra R S]
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    (coneChartRingMap S hi hi' f g hfg hστ).toRingHom.comp
        (algebraMap (affineChartRing R hi' τ) (affineChartRing S hi' τ)) =
      (algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ)).comp
        (coneChartRingMap R hi hi' f g hfg hστ).toRingHom := by
  rw [coneChartRingMap_toRingHom, coneChartRingMap_toRingHom,
    AddMonoidAlgebra.algebraMap_def, AddMonoidAlgebra.algebraMap_def]
  exact (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom (algebraMap R S)
    (dualSemigroupMap hi hi' f g hfg hστ)).symm

end ConeChartRing

section ConeChartScheme

variable (R : Type u) [CommRing R] {N N' N'' : Type u} {V V' V'' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} {υ : PointedCone ℝ V''}

/-- The morphism of affine toric charts `Spec R[P_σ] ⟶ Spec R[P_τ]` induced by a compatible map
of integral lattices carrying `σ` into `τ`. -/
noncomputable def coneChartMap (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    affineChart R hi σ ⟶ affineChart R hi' τ :=
  Spec.map (CommRingCat.ofHom (coneChartRingMap R hi hi' f g hfg hστ).toRingHom)

theorem coneChartMap_def (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    coneChartMap R hi hi' f g hfg hστ =
      Spec.map (CommRingCat.ofHom (coneChartRingMap R hi hi' f g hfg hστ).toRingHom) := (rfl)

/-- The cone chart map of the identity is the identity. -/
@[simp]
theorem coneChartMap_id (hi : IsIntegralLattice i) :
    coneChartMap R hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
        (Set.mapsTo_id (σ : Set V)) =
      𝟙 (affineChart R hi σ) := by
  simp only [coneChartMap, coneChartRingMap_id, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom,
    CommRingCat.ofHom_id, Spec.map_id]

/-- Cone chart maps compose covariantly. -/
@[simp, reassoc (attr := simp)]
theorem coneChartMap_comp (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (hi'' : IsIntegralLattice i'') (f : N →+ N') (f' : N' →+ N'')
    (g : V →ₗ[ℝ] V') (g' : V' →ₗ[ℝ] V'')
    (hfg : ∀ n, g (i n) = i' (f n)) (hf'g' : ∀ n, g' (i' n) = i'' (f' n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V'))
    (hτυ : Set.MapsTo g' (τ : Set V') (υ : Set V'')) :
    coneChartMap R hi hi' f g hfg hστ ≫ coneChartMap R hi' hi'' f' g' hf'g' hτυ =
      coneChartMap R hi hi'' (f'.comp f) (g' ∘ₗ g)
        (fun n ↦ by simp [hfg, hf'g']) (hτυ.comp hστ) := by
  simp only [coneChartMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    ← AlgHom.comp_toRingHom, coneChartRingMap_comp]

/-- A cone chart map lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem coneChartMap_comp_specAlgebraMap (hi : IsIntegralLattice i)
    (hi' : IsIntegralLattice i') (f : N →+ N') (g : V →ₗ[ℝ] V')
    (hfg : ∀ n, g (i n) = i' (f n)) (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    coneChartMap R hi hi' f g hfg hστ ≫
        Spec.algebraMap R (affineChartRing R hi' τ) =
      Spec.algebraMap R (affineChartRing R hi σ) := by
  rw [coneChartMap_def, AlgHom.toRingHom_eq_coe]
  exact Spec.map_algHom_comp_map_algebraMap (coneChartRingMap R hi hi' f g hfg hστ)

/-- Face chart morphisms are the special case of `coneChartMap` for the identity lattice map. -/
theorem faceAffineChartMap_eq_coneChartMap (hi : IsIntegralLattice i)
    {τ σ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap R hi hτσ =
      coneChartMap R hi hi (AddMonoidHom.id N) (LinearMap.id : V →ₗ[ℝ] V) (fun _ ↦ rfl)
        (show Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (τ : Set V) (σ : Set V) from
          fun _ hx ↦ hτσ.le hx) := by
  rw [faceAffineChartMap_def, coneChartMap, faceAffineChartRingMap_eq_coneChartRingMap]

/-- Cone chart morphisms commute with the inclusions of compatible faces. -/
@[reassoc]
theorem faceAffineChartMap_comp_coneChartMap (hi : IsIntegralLattice i)
    (hi' : IsIntegralLattice i') {σ₀ : PointedCone ℝ V} {τ₀ : PointedCone ℝ V'}
    (hσ₀ : σ₀.IsFaceOf σ) (hτ₀ : τ₀.IsFaceOf τ)
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V'))
    (hσ₀τ₀ : Set.MapsTo g (σ₀ : Set V) (τ₀ : Set V')) :
    faceAffineChartMap R hi hσ₀ ≫ coneChartMap R hi hi' f g hfg hστ =
      coneChartMap R hi hi' f g hfg hσ₀τ₀ ≫ faceAffineChartMap R hi' hτ₀ := by
  rw [faceAffineChartMap_def, faceAffineChartMap_def, coneChartMap_def, coneChartMap_def,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun k : _ →ₐ[R] _ ↦ Spec.map (CommRingCat.ofHom k.toRingHom))
    (faceAffineChartRingMap_comp_coneChartRingMap R hi hi' hσ₀ hτ₀ f g hfg hστ hσ₀τ₀)

/-- Changing coefficients commutes with the cone chart map. -/
@[reassoc]
theorem specAlgebraMap_affineChartRing_comp_coneChartMap (S : Type u) [CommRing S] [Algebra R S]
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ) ≫
        coneChartMap R hi hi' f g hfg hστ =
      coneChartMap S hi hi' f g hfg hστ ≫
        Spec.algebraMap (affineChartRing R hi' τ) (affineChartRing S hi' τ) := by
  rw [coneChartMap, coneChartMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h))
    (coneChartRingMap_comp_algebraMap R S hi hi' f g hfg hστ).symm

end ConeChartScheme

end TauCeti.Toric
