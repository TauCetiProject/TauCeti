/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.ThetaFamily.FullLevel
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Coordinates
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.Theta.Coordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group.Section
import TauCeti.Algebra.Algebra.Tower
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Commutator
import TauCeti.AlgebraicGeometry.LineBundle.Theta.Isomorphism
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.WeilPairing

/-!
# Objects of a theta family modelled on theta tori

Let `𝒳` be a theta family, `x` an object of `𝒳` over a ring `O` with a homomorphism to
`ℂ`, and `Y` a polarized period map for `(g, ℓ)` onto `V`, with period map `Q`, form `B` and period
lattice `Λ_0`. A *model* of `x` on `Y` (`TauCeti.PELData.ThetaFamily.Object.TorusModel`) is
a uniformization `e` of the abelian scheme of `x` by `V` with kernel `Λ_0` such that the structure
map `𝓞_E → O → ℂ` is `φ₀`, `e` carries multiplication by `c ∈ 𝓞_E` to the action of `c`, the level
point of each class `l` is `e (a_l)` for the point `a_l` of `Y` over `l`, and the line bundle has
theta coordinates of type `(B, χ)` along `e` for some semicharacter `χ`.

Over a valuative arc, a valuation ring `O ⊂ ℂ` with fraction field `ℂ`, a model gives a full level
structure (`TauCeti.PELData.ThetaFamily.Object.TorusModel.fullLevelStructure`): the class
`t` goes to the section `e (a_t)`. The Weil pairing of this structure is read from the theta
coordinates: the lifts of the translations by `e (a)` and `e (b)` to a tensor power `N^m` of the
line bundle commute up to `exp (2πi m E_B (b, a))`
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_eq_smul_comp`), which is the adelic phase of
the pairing by the frame `g` of `Y`, and the action of `κ : O →+* ℂ` on roots of unity is a unit
of `Ô_ℚ` (`TauCeti.PolarizedPeriodMap.exists_zhatUnit_forall_exists_circleExp_riemannForm`).

Over a local ring, the translations by `e (b)` for `b` in the dual of `Λ_0` lift to the line bundle
`N` and preserve the span of the coordinates, by the theta law of the theta structure, and the
semicharacter `χ` is `χ_D`. For the latter, the class law of `D` at the identity point
makes `N ⊗ N ⊗ β^* N` isomorphic to `(β + 1)^* N`; their theta coordinates, of types
`(B, χ) + (B, χ) + β^* (B, χ)` and `(β + 1)^* (B, χ)`, then have the same semicharacter
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_sumElim_exp_of_iso`), which gives
`χ (l) = exp (πi E_B (β l, l))` on `Λ_0`.

## Main definitions

* `TauCeti.PELData.ThetaFamily.Object.TorusModel`: models of an object on a polarized period map.
* `TauCeti.PELData.ThetaFamily.Object.TorusModel.fullLevelStructure`: the full level structure of
  a model.

## Main results

* `TauCeti.PELData.ThetaFamily.Object.TorusModel.complexPointFamily_comp_leftTranslation`: the
  translation by the section at `t` moves the complex point at `z` to the one at `z + a_t`.
* `TauCeti.PELData.ThetaFamily.Object.dense_range_complexPointFamily`: over a valuative arc, the
  complex points of an object along a surjective map, such as the uniformization of a model, are
  dense.
* `TauCeti.PELData.ThetaFamily.Object.forall_apply_apply_tensorPowProdSection_eq_smul_iff`: over a
  valuative arc, lifts of the translations by `e (a)` and `e (b)` to the `k`-th tensor power of the
  line bundle commute on products of coordinates up to `c` exactly when the image of `c` is
  `exp (2πi k E (b, a))`, for theta coordinates along a uniformization `e`.
* `TauCeti.PELData.ThetaFamily.Object.TorusModel.exists_isSectionLift_periodPoint`: the theta law
  for the translation by `e (Q y)`, `[y]_g ∈ T`.
* `TauCeti.PELData.ThetaFamily.Object.TorusModel.exists_isSectionLift_of_mem_dualSubmodule`: over
  a local ring, the translations by `e (b)` for `b` in the dual of `Λ_0` lift to the sections of
  the line bundle and preserve the span of the coordinates.
* `TauCeti.PELData.ThetaFamily.Object.TorusModel.appellHumbertData_eq`: over a local ring, the
  type of the theta coordinates of a model is `(B, χ_D)`.

## References

* Adapted from `New.ThetaObject.TorusModel`, `New.ThetaObject.TorusModel.fullStructure`,
  `New.ThetaObject.TorusModel.exists_isTranslationLift_of_mem_dualLattice` and
  `New.ThetaObject.TorusModel.multiplier_eq_canonicalMultiplier` in
  `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry NumberField TauCeti.AlgebraicGeometry
open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix

open scoped CategoryTheory.MonObj CategoryTheory.Obj NumberField.AdeleRing

namespace TauCeti.PELData.ThetaFamily.Object

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {S : Scheme.{0}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ}
  {O : Type} [CommRing O] [Algebra O ℂ]

/-- The family of complex points of the abelian scheme of an object `x` over `O`, for a ring `O`
with a homomorphism to `ℂ`, given by a homomorphism `e` from `V` to the `O`-points. -/
noncomputable abbrev complexPointFamily (x : X.Object (Spec (.of O))) {V : Type}
    [NormedAddCommGroup V]
    (e : V →+ Additive (SchemePointTopology.Points (R := O) x.datum.toOver.hom)) :
    V → (Spec (.of ℂ) ⟶ x.datum.toOver.left) :=
  fun z ↦ (SchemePointTopology.mapAlgHom (IsScalarTower.toAlgHom O O ℂ) (e z).toMul).val

/-- **Models on theta tori**. A model of an object `x` over a ring `O` with a
homomorphism to `ℂ` (a valuative arc in the applications) on a polarized period map `Y` for
`(g, ℓ)` onto `V` is a uniformization `e` of the abelian scheme of `x` by `V` with kernel the period
lattice `Λ_0`, such that the structure map `𝓞_E → O → ℂ` is `φ₀`, `e` carries multiplication by
`c ∈ 𝓞_E` on `V` to the action of `c`, the level point of each class `l` is `e` of the point `a_l`
of `Y` over `l`, and the line bundle has theta coordinates along `e` of type `(B, χ)` for the form
`B` of `Y` and some semicharacter `χ`. Two models with the same `e` and `(B, χ)` are equal:
the theta coordinates are only determined up to a nonzero scalar, so they are not data. -/
@[ext]
structure TorusModel (x : X.Object (Spec (.of O))) {g : GL n 𝔸ᶠ[E]} {ℓ : Matrix n n ℂ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (Y : PolarizedPeriodMap D g ℓ V) where
  /-- The structure map `𝓞_E → O → ℂ` is `φ₀`. -/
  algebraMap_baseHom (c : 𝓞 E) : algebraMap O ℂ (x.baseHom c) = (φ₀ : E →+* ℂ) c
  /-- The uniformization `e`. -/
  expMap : V →+ Additive (SchemePointTopology.Points (R := O) x.datum.toOver.hom)
  /-- `e` is a uniformization. -/
  isUniformization : SchemePointTopology.IsUniformization expMap
  /-- The kernel of `e` is the period lattice. -/
  ker_expMap : expMap.ker = Y.periodLattice.toAddSubgroup
  /-- `e` carries multiplication by `c ∈ 𝓞_E` to the action of `c`. -/
  expMap_scalarAction (c : 𝓞 E) (v : V) :
    (expMap (Y.scalarAction (c : E) v)).toMul.val =
      (expMap v).toMul.val ≫ (x.datum.action c).asHom.hom.hom.hom.left
  /-- The level point of a class `l` is `e (a_l)`. -/
  levelPoint_left (l : D.levelTorsion) :
    (x.datum.levelPoint l).toMul.left = (expMap (Y.liftPoint l)).toMul.val
  /-- The Appell–Humbert datum `(B, χ)` of the theta coordinates. -/
  appellHumbertData : AppellHumbertData Y.periodLattice
  /-- The form of the datum is the form `B` of `Y`. -/
  appellHumbertData_form : appellHumbertData.form = Y.form
  /-- Along `e`, the coordinates of the line bundle have theta coordinates of type `(B, χ)`. -/
  exists_hasThetaCoordinates : ∃ theta : V → D.dualTorsion → ℂ,
    HasThetaCoordinates x.datum.lineBundle.obj x.datum.coordinate (complexPointFamily x expMap)
      appellHumbertData theta


section ComplexPoints

open SchemePointTopology

omit [DecidableEq n]

/-- Over `ℂ`, the complex point of an object at `z` along `e` is `e z`. -/
theorem complexPointFamily_complex {x : X.Object (Spec (.of ℂ))} {V : Type} [NormedAddCommGroup V]
    {e : V →+ Additive (Points (R := ℂ) x.datum.toOver.hom)} (z : V) :
    complexPointFamily x e z = (e z).toMul.val := by
  simp only [complexPointFamily, TauCeti.IsScalarTower.toAlgHom_self, mapAlgHom_id]

variable (x : X.Object (Spec (.of O))) {V : Type} [NormedAddCommGroup V]
  {e : V →+ Additive (Points (R := O) x.datum.toOver.hom)}

variable (e) in
/-- The translation by the section `e (b)` moves the complex point at `z` to the one at
`z + b`. -/
theorem complexPointFamily_comp_leftTranslation (b z : V) :
    complexPointFamily x e z ≫
        (leftTranslation ((unitHomMulEquiv x.datum.toOver).symm (e b).toMul)).hom.left =
      complexPointFamily x e (z + b) := by
  simp only [complexPointFamily, mapAlgHom_val, Category.assoc, leftTranslation_hom]
  rw [val_comp_mulLeft_left, MulEquiv.apply_symm_apply, add_comm z, map_add, toMul_add]

/-- Over a valuation ring with fraction field `ℂ`, the complex points of the abelian scheme of an
object along a surjective homomorphism `e` onto its `O`-points are dense. -/
theorem dense_range_complexPointFamily [IsDomain O] [ValuationRing O] [IsFractionRing O ℂ]
    (he : Function.Surjective e) :
    Dense (Set.range fun z ↦ (complexPointFamily x e z) (IsLocalRing.closedPoint ℂ)) := by
  have := x.datum.toAbelianScheme.smooth
  have := x.datum.toAbelianScheme.isProper
  refine (AlgebraicGeometry.dense_range_specMap_comp_left (K := ℂ) x.datum.toOver).mono ?_
  rintro _ ⟨P, rfl⟩
  obtain ⟨z, hz⟩ := he (Additive.ofMul (unitHomMulEquiv _ P))
  refine ⟨z, ?_⟩
  simp only [complexPointFamily, mapAlgHom_val, hz, toMul_ofMul, unitHomMulEquiv_apply_val]
  -- `IsScalarTower.toAlgHom O O ℂ` is `algebraMap O ℂ` as a ring map, by definition
  rfl

/-- **The commutator of lifts of translations along a uniformization.** Let `x` be an object over a
valuation ring `O` with fraction field `ℂ`, `e` a uniformization of its abelian scheme with kernel
`L`, and `θ` theta coordinates of type `D'` along `e` for the coordinates of `x`. Let `Φ'`, `Ψ'` be
lifts to the `k`-th tensor power of the line bundle of the translations by the sections `e (a)` and
`e (b)`. Then `Φ' (Ψ' σ) = c • Ψ' (Φ' σ)` on all products `σ` of `k` coordinates exactly when the
image of `c` in `ℂ` is the phase `exp (2πi k E_{D'} (b, a))`. -/
theorem forall_apply_apply_tensorPowProdSection_eq_smul_iff [IsDomain O] [ValuationRing O]
    [IsFractionRing O ℂ] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (he : IsUniformization e)
    {L : Submodule ℤ V} (hL : e.ker = L.toAddSubgroup) {D' : AppellHumbertData L}
    {θ : V → D.dualTorsion → ℂ}
    (hθ : HasThetaCoordinates x.datum.lineBundle.obj x.datum.coordinate (complexPointFamily x e)
      D' θ)
    {k : ℕ} {a b : V} {Φ' Ψ' : Γ(TauCeti.tensorPow x.datum.lineBundle.obj k, ⊤) →
      Γ(TauCeti.tensorPow x.datum.lineBundle.obj k, ⊤)}
    (hΦ' : Scheme.Hom.IsSectionLift
      (leftTranslation ((unitHomMulEquiv x.datum.toOver).symm (e a).toMul)).hom.left
      (TauCeti.tensorPow x.datum.lineBundle.obj k) (TauCeti.tensorPow x.datum.lineBundle.obj k) Φ')
    (hΨ' : Scheme.Hom.IsSectionLift
      (leftTranslation ((unitHomMulEquiv x.datum.toOver).symm (e b).toMul)).hom.left
      (TauCeti.tensorPow x.datum.lineBundle.obj k) (TauCeti.tensorPow x.datum.lineBundle.obj k) Ψ')
    (c : O) :
    (∀ i : Fin k → D.dualTorsion,
      Φ' (Ψ' (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i))) =
        c • Ψ' (Φ' (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i)))) ↔
      algebraMap O ℂ c = Circle.exp (2 * Real.pi * (k • D').riemannForm b a) := by
  have := x.datum.toAbelianScheme.smooth
  have := x.datum.toOver.hom.isReduced_of_smooth
  have := he.discreteTopology hL
  have := he.isZLattice hL
  let : x.datum.toOver.left.Over (Spec (.of O)) := OverClass.fromOver x.datum.toOver
  have hne (z : V) : ∃ j, θ z j ≠ 0 :=
    hθ.exists_ne_zero x.separatesPointsOver.iSup_nonvanishingLocus_eq_top z
  refine HasThetaCoordinates.forall_comp_eq_smul_comp_iff (k := O)
    (φ := fun z ↦ mapAlgHom (IsScalarTower.toAlgHom O O ℂ) (e z).toMul)
    (fun z ↦ he.isAnalyticFamilyAt z) (fun l z ↦ ?_)
    (hθ.tensorPowProdSection k) (fun z ↦ ?_) (dense_range_complexPointFamily x he.surjective)
    hΦ' hΨ' (fun z ↦ complexPointFamily_comp_leftTranslation x e a z)
    (fun z ↦ complexPointFamily_comp_leftTranslation x e b z) c
  · have hl : e l = 0 := by
      rw [← AddMonoidHom.mem_ker, hL, Submodule.mem_toAddSubgroup]
      exact l.property
    rw [map_add, hl, add_zero]
  · obtain ⟨j, hj⟩ := hne z
    exact ⟨fun _ ↦ j, Finset.prod_ne_zero_iff.2 fun _ _ ↦ hj⟩

end ComplexPoints

end TauCeti.PELData.ThetaFamily.Object

namespace TauCeti.PELData.ThetaFamily.Object.TorusModel

open SchemePointTopology

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {S : Scheme.{0}}
  {τ : S ⟶ Spec (.of (𝓞 E))} {X : D.ThetaFamily S τ}
  {O : Type} [CommRing O] [Algebra O ℂ] {x : X.Object (Spec (.of O))} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Y : PolarizedPeriodMap D g ℓ V} (m : x.TorusModel Y)

/-- Theta coordinates of a model along `e`, a choice among those of
`TauCeti.PELData.ThetaFamily.Object.TorusModel.exists_hasThetaCoordinates`, which differ by
nonzero scalars. -/
noncomputable def theta : V → D.dualTorsion → ℂ :=
  m.exists_hasThetaCoordinates.choose

/-- Along `e`, the coordinates of the line bundle have theta coordinates `m.theta` of type
`(B, χ)`. -/
theorem hasThetaCoordinates : HasThetaCoordinates x.datum.lineBundle.obj x.datum.coordinate
    (complexPointFamily x m.expMap) m.appellHumbertData m.theta :=
  m.exists_hasThetaCoordinates.choose_spec

include m in
/-- The uniformization of a model vanishes exactly on the period lattice. -/
theorem expMap_eq_zero_iff (v : V) : m.expMap v = 0 ↔ v ∈ Y.periodLattice := by
  rw [← AddMonoidHom.mem_ker, m.ker_expMap, Submodule.mem_toAddSubgroup]

/-- The uniformization of a model at the points `a_t` over the torsion classes `t`, an additive
map. -/
noncomputable def torsionPointHom :
    (n → AdeleQuotient (𝓞 E) E) →+ Additive (Points (R := O) x.datum.toOver.hom) where
  toFun t := m.expMap (Y.liftPoint t)
  map_zero' := (m.expMap_eq_zero_iff _).2 (Y.liftPoint_mem_latticeOver.2 (zero_mem _))
  map_add' s t := by
    rw [← sub_eq_zero, ← map_add, ← map_sub, expMap_eq_zero_iff]
    exact Y.liftPoint_add_sub_mem_periodLattice s t

/-- The point at `t` is `e (a_t)`. -/
theorem torsionPointHom_apply (t : n → AdeleQuotient (𝓞 E) E) :
    m.torsionPointHom t = m.expMap (Y.liftPoint t) :=
  (rfl)

/-- The point at `a • t` is `e (a • a_t)`. -/
theorem torsionPointHom_smul (a : 𝓞 E) (t : n → AdeleQuotient (𝓞 E) E) :
    m.torsionPointHom (a • t) = m.expMap (Y.scalarAction (a : E) (Y.liftPoint t)) := by
  rw [torsionPointHom_apply, eq_comm, ← sub_eq_zero, ← map_sub, expMap_eq_zero_iff]
  simpa using Y.liftPoint_sum_smul_sub_mem_periodLattice (fun _ : Unit ↦ a) (fun _ ↦ t)
    (t := a • t) (by simp)

/-- Distinct classes have distinct points, since `a_t ∈ Λ_0` only for `t = 0`. -/
theorem torsionPointHom_injective : Function.Injective m.torsionPointHom := by
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  rw [torsionPointHom_apply, expMap_eq_zero_iff, PolarizedPeriodMap.liftPoint_mem_latticeOver] at ht
  exact ht

/-- The sections of a model at the torsion classes: the section of `e (a_t)` at the class `t`. -/
noncomputable def torsionSectionHom :
    (n → AdeleQuotient (𝓞 E) E) →+ Additive (𝟙_ (Over (Spec (.of O))) ⟶ x.datum.toOver) :=
  (unitHomMulEquiv x.datum.toOver).symm.toAdditive.toAddMonoidHom.comp m.torsionPointHom

/-- The section at `t` is the section of the point `e (a_t)`. -/
theorem torsionSectionHom_apply (t : n → AdeleQuotient (𝓞 E) E) :
    (m.torsionSectionHom t).toMul =
      (unitHomMulEquiv x.datum.toOver).symm (m.torsionPointHom t).toMul :=
  (rfl)

/-- The section at the class `t` has underlying morphism `e (a_t)`. -/
@[simp]
theorem torsionSectionHom_left (t : n → AdeleQuotient (𝓞 E) E) :
    (m.torsionSectionHom t).toMul.left = (m.expMap (Y.liftPoint t)).toMul.val := by
  rw [torsionSectionHom_apply, unitHomMulEquiv_symm_apply_left, torsionPointHom_apply]

/-- The uniformization of a model takes the same value at `Q y` and at the point `a_[y]` over the
class of `y`. -/
theorem expMap_liftPoint_torsionClass (y : n → E) :
    m.expMap (Y.liftPoint (g.torsionClass y)) = m.expMap (Y.periodPoint y) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, expMap_eq_zero_iff]
  exact Y.periodPoint_sub_liftPoint_mem_periodLattice rfl

/-- The translation by the section at `t` moves the complex point at `z` to the one at
`z + a_t`. -/
theorem complexPointFamily_comp_leftTranslation (t : n → AdeleQuotient (𝓞 E) E) (z : V) :
    complexPointFamily x m.expMap z ≫ (leftTranslation (m.torsionSectionHom t).toMul).hom.left =
      complexPointFamily x m.expMap (z + Y.liftPoint t) := by
  rw [torsionSectionHom_apply, torsionPointHom_apply,
    Object.complexPointFamily_comp_leftTranslation]

/-- **The commutator of lifts of translations on a model.** Over a valuative arc, lifts `Φ'` and
`Ψ'` to the `k`-th tensor power of the line bundle of the translations by the sections at `s` and
`t` satisfy `Φ' (Ψ' σ) = c • Ψ' (Φ' σ)` on the products `σ` of coordinates, for every `c : O` whose
image in `ℂ` is the phase `exp (2πi k E_B (a_t, a_s))`. -/
theorem apply_apply_tensorPowProdSection_eq_smul_apply_apply [IsDomain O] [ValuationRing O]
    [IsFractionRing O ℂ]
    {k : ℕ} {s t : n → AdeleQuotient (𝓞 E) E} {c : O}
    (hc : algebraMap O ℂ c = Circle.exp (2 * Real.pi * (k • m.appellHumbertData).riemannForm
      (Y.liftPoint t) (Y.liftPoint s)))
    {Φ' Ψ' : Γ(TauCeti.tensorPow x.datum.lineBundle.obj k, ⊤) →
      Γ(TauCeti.tensorPow x.datum.lineBundle.obj k, ⊤)}
    (hΦ' : (leftTranslation (m.torsionSectionHom s).toMul).hom.left.IsSectionLift
      (TauCeti.tensorPow x.datum.lineBundle.obj k) (TauCeti.tensorPow x.datum.lineBundle.obj k) Φ')
    (hΨ' : (leftTranslation (m.torsionSectionHom t).toMul).hom.left.IsSectionLift
      (TauCeti.tensorPow x.datum.lineBundle.obj k) (TauCeti.tensorPow x.datum.lineBundle.obj k) Ψ')
    (i : Fin k → D.dualTorsion) :
    Φ' (Ψ' (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i))) =
      c • Ψ' (Φ' (Scheme.Modules.tensorPowProdSection (x.datum.coordinate ∘ i))) := by
  have := Y.finiteDimensional
  rw [torsionSectionHom_apply, torsionPointHom_apply] at hΦ' hΨ'
  exact (forall_apply_apply_tensorPowProdSection_eq_smul_iff x m.isUniformization
    m.ker_expMap m.hasThetaCoordinates hΦ' hΨ' c).2 hc i

/-- **The full level structure of a model**: the class `[y]_g` of `y ∈ Eⁿ` goes to
`e (Q y)`. -/
noncomputable def fullLevelStructure [IsDomain O] [ValuationRing O] [IsFractionRing O ℂ] :
    FullLevelStructure X x where
  torsionPoint := m.torsionSectionHom
  torsionPoint_smul a l := by
    ext1
    rw [Over.comp_left, torsionSectionHom_apply, torsionSectionHom_apply,
      unitHomMulEquiv_symm_apply_left, unitHomMulEquiv_symm_apply_left, torsionPointHom_smul,
      torsionPointHom_apply]
    exact m.expMap_scalarAction a _
  torsionPoint_injective := (unitHomMulEquiv x.datum.toOver).symm.toAdditive.injective.comp
    m.torsionPointHom_injective
  torsionPoint_levelTorsion l := by
    apply Additive.toMul.injective
    ext1
    rw [torsionSectionHom_left]
    exact (m.levelPoint_left l).symm
  exists_zhatUnit_weilPairing κ := by
    have := (ValuationRing.integers O ℂ).isIntegrallyClosed
    obtain ⟨ε, h⟩ := Y.exists_zhatUnit_forall_exists_circleExp_riemannForm κ
    refine ⟨ε, fun k y z hy hz ↦ ?_⟩
    obtain ⟨c, hc, hκc⟩ := h k y z hy hz
    exact ⟨c, hκc, fun Φ' Ψ' hΦ' hΨ' i ↦
      m.apply_apply_tensorPowProdSection_eq_smul_apply_apply (hc.trans (by
        rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul,
          AppellHumbertData.riemannForm_eq_form_riemannForm, m.appellHumbertData_form])) hΦ' hΨ' i⟩

/-- The sections of the full level structure of a model are those of the model, `e (a_t)` at
the class `t`. -/
theorem fullLevelStructure_torsionPoint [IsDomain O] [ValuationRing O] [IsFractionRing O ℂ] :
    m.fullLevelStructure.torsionPoint = m.torsionSectionHom :=
  (rfl)

/-- The full level structure of a model sends the class `[y]_g` of `y ∈ Eⁿ` to the section with
underlying morphism `e (Q y)`. -/
@[simp]
theorem fullLevelStructure_torsionPoint_left [IsDomain O] [ValuationRing O] [IsFractionRing O ℂ]
    (y : n → E) :
    (m.fullLevelStructure.torsionPoint (g.torsionClass y)).toMul.left =
      (m.expMap (Y.periodPoint y)).toMul.val := by
  rw [fullLevelStructure_torsionPoint, torsionSectionHom_left, expMap_liftPoint_torsionClass]

/-- For `y ∈ Eⁿ` with class `[y]_g` in `T`, the section `e (Q y)` is the level point of
`[y]_g`. -/
theorem unitHomMulEquiv_symm_expMap_eq_dualLevelPoint {y : n → E}
    (hy : g.torsionClass y ∈ D.dualTorsion) :
    (unitHomMulEquiv x.datum.toOver).symm (m.expMap (Y.periodPoint y)).toMul =
      x.datum.dualLevelPoint (.ofAdd ⟨_, hy⟩) := by
  ext1
  rw [unitHomMulEquiv_symm_apply_left, ThetaDatum.dualLevelPoint_apply,
    ← expMap_liftPoint_torsionClass]
  exact (m.levelPoint_left (AddSubgroup.inclusion D.dualTorsion_le_levelTorsion ⟨_, hy⟩)).symm

/-- **The theta law on a model.** For `y ∈ Eⁿ` with class `s = [y]_g` in `T` and characters `c`
of a theta structure on the coordinates, the translation by the section `e (Q y)` has an `O`-linear
lift `Φ` to the sections of the line bundle with `Φ (X t) = c s t • X (s + t)`. -/
theorem exists_isSectionLift_periodPoint {y : n → E} (hy : g.torsionClass y ∈ D.dualTorsion)
    {c : D.dualTorsion → AddChar D.dualTorsion O}
    (hθ : IsThetaStructure (D.lagrangian.addSubgroupOf D.dualTorsion) x.datum.dualLevelPoint
      x.datum.lineBundle x.datum.coordinate c) :
    ∃ Φ : Γ(x.datum.lineBundle.obj, ⊤) →ₗ[O] Γ(x.datum.lineBundle.obj, ⊤),
      (leftTranslation ((unitHomMulEquiv x.datum.toOver).symm
        (m.expMap (Y.periodPoint y)).toMul)).hom.left.IsSectionLift x.datum.lineBundle.obj
        x.datum.lineBundle.obj Φ ∧
      ∀ t, Φ (x.datum.coordinate t) = c ⟨_, hy⟩ t • x.datum.coordinate (⟨_, hy⟩ + t) := by
  obtain ⟨Φ, hΦ, hΦX⟩ := hθ.theta_law 1 ⟨_, hy⟩
  refine ⟨Φ, hΦ.of_eq ?_, fun t ↦ by rw [hΦX t, Units.val_one, one_smul]⟩
  rw [m.unitHomMulEquiv_symm_expMap_eq_dualLevelPoint hy, Units.val_one, zpow_one, Category.id_comp]

/-- **Lifts of translations by the dual lattice**. Over a local ring, for `b` in the
dual of `Λ_0` for the Riemann form of `B`, `#T • b ∈ Λ_0`, and the translation by the section
`e (b)` has an `O`-linear lift to the sections of the line bundle that maps the `O`-span of the
coordinates into itself. -/
theorem exists_isSectionLift_of_mem_dualSubmodule [IsLocalRing O] {b : V}
    (hb : b ∈ Y.form.riemannForm.dualSubmodule Y.periodLattice) :
    Nat.card D.dualTorsion • b ∈ Y.periodLattice ∧
      ∃ Φ : Γ(x.datum.lineBundle.obj, ⊤) →ₗ[O] Γ(x.datum.lineBundle.obj, ⊤),
        (leftTranslation ((unitHomMulEquiv x.datum.toOver).symm
          (m.expMap b).toMul)).hom.left.IsSectionLift x.datum.lineBundle.obj
          x.datum.lineBundle.obj Φ ∧
        (Submodule.span O (Set.range x.datum.coordinate)).map Φ ≤
          Submodule.span O (Set.range x.datum.coordinate) := by
  rw [Y.dualSubmodule_periodLattice] at hb
  refine ⟨Y.natCard_nsmul_mem_periodLattice hb, ?_⟩
  obtain ⟨y, hy, rfl⟩ := PolarizedPeriodMap.mem_latticeOver.mp hb
  obtain ⟨c, hθ⟩ := x.exists_isThetaStructure
  obtain ⟨Φ, hΦ, hΦX⟩ := m.exists_isSectionLift_periodPoint hy hθ
  refine ⟨Φ, hΦ, ?_⟩
  rw [Submodule.map_span_le]
  rintro _ ⟨t, rfl⟩
  rw [hΦX t]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The action of `c ∈ 𝓞_E` moves the complex point at `z` to the one at `c z`. -/
theorem complexPointFamily_comp_action (c : 𝓞 E) (z : V) :
    complexPointFamily x m.expMap z ≫ (x.datum.action c).asHom.hom.hom.hom.left =
      complexPointFamily x m.expMap (Y.scalarAction (algebraMap (𝓞 E) E c) z) := by
  simp only [complexPointFamily, mapAlgHom_val, Category.assoc]
  rw [m.expMap_scalarAction]

/-- **Multipliers and the class law.** Over a local ring, the semicharacter `χ` of the theta
coordinates of a model satisfies `χ ((β + 1) l) = χ (l) ^ 2 χ (β l)` on `Λ_0`. -/
theorem semichar_scalarAction_add_one [IsLocalRing O] (l : Y.periodLattice) :
    m.appellHumbertData.semichar ⟨Y.scalarAction (algebraMap (𝓞 E) E (D.beta + 1)) l,
        Y.scalarAction_mem_periodLattice _ l.property⟩ =
      m.appellHumbertData.semichar l * m.appellHumbertData.semichar l *
        m.appellHumbertData.semichar ⟨Y.scalarAction (algebraMap (𝓞 E) E D.beta) l,
          Y.scalarAction_mem_periodLattice _ l.property⟩ := by
  -- the class law at the identity point makes `N ⊗ N ⊗ β^* N` isomorphic to `(β + 1)^* N`, and
  -- their theta coordinates, of types `(B, χ) + (B, χ) + β^* (B, χ)` and `(β + 1)^* (B, χ)`, have
  -- the same semicharacter
  have := Y.finiteDimensional
  have := Y.discreteTopology_latticeOver (S := ⊥) bot_le
  have := Y.isZLattice_latticeOver (S := ⊥) bot_le
  set L := x.datum.lineBundle
  set fβ := (x.datum.action D.beta).asHom.hom.hom.hom.left
  set f₁ := (x.datum.action (D.beta + 1)).asHom.hom.hom.hom.left
  set Q := (InvertibleSheaf.pullback fβ).obj L
  set P := (InvertibleSheaf.pullback f₁).obj L
  have hAβ : Set.MapsTo (Y.scalarAction (algebraMap (𝓞 E) E D.beta)) Y.periodLattice
      Y.periodLattice := fun _ hl ↦ Y.scalarAction_mem_periodLattice D.beta hl
  have hA₁ : Set.MapsTo (Y.scalarAction (algebraMap (𝓞 E) E (D.beta + 1))) Y.periodLattice
      Y.periodLattice := fun _ hl ↦ Y.scalarAction_mem_periodLattice (D.beta + 1) hl
  obtain ⟨Φβ, hΦβ⟩ := (exists_isSectionLift_iff (f := fβ) (L := L) (L' := Q)).2
    (LineBundleClass.pullback_mk _ _).symm
  obtain ⟨Φ₁, hΦ₁⟩ := (exists_isSectionLift_iff (f := f₁) (L := L) (L' := P)).2
    (LineBundleClass.pullback_mk _ _).symm
  have hθ (z : V) : ∃ j, m.theta z j ≠ 0 :=
    m.hasThetaCoordinates.exists_ne_zero x.separatesPointsOver.iSup_nonvanishingLocus_eq_top z
  have hβ := m.hasThetaCoordinates.pullback_of_isSectionLift hΦβ _ hAβ
    (fun w ↦ m.complexPointFamily_comp_action D.beta w)
  have h₁ := m.hasThetaCoordinates.pullback_of_isSectionLift hΦ₁ _ hA₁
    (fun w ↦ m.complexPointFamily_comp_action (D.beta + 1) w)
  have hT := (m.hasThetaCoordinates.tensorObj m.hasThetaCoordinates).tensorObj hβ
  -- the bundles `(N ⊗ N) ⊗ β^* N` and `(β + 1)^* N` are isomorphic
  have hcls : LineBundleClass.mk (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct L L)
      Q) = LineBundleClass.mk P := by
    -- the class of `N` is trivial along the unit section, as `O` is local
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct, ←
      LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      x.hasClassLaws.pullback_beta_add_one
        (Subsingleton.elim (α := LineBundleClass (Spec (.of O))) _ _)]
  obtain ⟨e₀⟩ := LineBundleClass.mk_eq_mk_iff.1 hcls
  let e : (L.obj ⊗ L.obj) ⊗ Q.obj ≅ P.obj :=
    (InvertibleSheaf.tensorProductObjIso _ _ ≪≫
      whiskerRightIso (InvertibleSheaf.tensorProductObjIso L L) Q.obj).symm ≪≫ e₀
  obtain ⟨-, hχ, -⟩ := HasThetaCoordinates.exists_ne_zero_sumElim_exp_of_iso (k := O)
    (φ := fun z ↦ mapAlgHom (IsScalarTower.toAlgHom O O ℂ) (m.expMap z).toMul)
    (fun z ↦ m.isUniformization.isAnalyticFamilyAt z)
    (fun p z ↦ by rw [map_add, (m.expMap_eq_zero_iff p).2 p.property, add_zero]) e h₁
    (fun z ↦ hθ _) hT (fun z ↦ by
      obtain ⟨j, hj⟩ := hθ z
      obtain ⟨j', hj'⟩ := hθ (Y.scalarAction (algebraMap (𝓞 E) E D.beta) z)
      exact ⟨((j, j), j'), mul_ne_zero (mul_ne_zero hj hj) hj'⟩)
  simpa only [AppellHumbertData.semichar_pullback, AppellHumbertData.semichar_add,
    Pi.mul_apply] using congrFun hχ l

/-- **The multiplier of a model**. Over a local ring, the Appell–Humbert datum
`(B, χ)` of the theta coordinates of a model is `(B, χ_D)`: on `Λ_0` the semicharacter is
`χ_D (l) = exp (πi E_B (β₁ l, l))`, the canonical multiplier of `β`. -/
theorem appellHumbertData_eq [IsLocalRing O] :
    m.appellHumbertData = Y.appellHumbertData Y.periodLattice (Y.latticeOver_mono bot_le) := by
  have hE (u v : V) : m.appellHumbertData.riemannForm u v = Y.form.riemannForm u v := by
    rw [AppellHumbertData.riemannForm_eq_form_riemannForm, m.appellHumbertData_form]
  refine AppellHumbertData.ext (m.appellHumbertData_form.trans
    (PolarizedPeriodMap.form_appellHumbertData _).symm) (funext fun l ↦ ?_)
  have key := m.semichar_scalarAction_add_one l
  set lβ : Y.periodLattice := ⟨Y.scalarAction (algebraMap (𝓞 E) E D.beta) l,
    Y.scalarAction_mem_periodLattice _ l.property⟩
  have hsum : (⟨Y.scalarAction (algebraMap (𝓞 E) E (D.beta + 1)) l,
      Y.scalarAction_mem_periodLattice _ l.property⟩ : Y.periodLattice) = lβ + l := by
    ext
    simp [lβ, map_add, map_one]
  rw [hsum, AppellHumbertData.semichar_add_eq_circleExp_mul, hE] at key
  rw [PolarizedPeriodMap.semichar_appellHumbertData_apply,
    Y.circleExp_riemannForm_scalarAction_rescaledBeta l.property]
  -- `exp (πi E (β l, l)) χ (β l) χ (l) = χ (l) χ (l) χ (β l)`
  refine (mul_right_cancel (b := m.appellHumbertData.semichar lβ *
    m.appellHumbertData.semichar l) ?_).symm
  rw [← mul_assoc]
  exact key.trans (by ac_rfl)

end TauCeti.PELData.ThetaFamily.Object.TorusModel
