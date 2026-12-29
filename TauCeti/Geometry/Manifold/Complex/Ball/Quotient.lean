/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Covolume
public import TauCeti.Geometry.Manifold.Complex.Ball.Geodesic
public import TauCeti.Geometry.Manifold.Complex.Ball.Projective
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Descent
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
import TauCeti.Geometry.Manifold.Complex.Ball.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering
import TauCeti.GroupTheory.GroupAction.FixedBy
import TauCeti.Topology.Algebra.GroupAction.Cocompact.Basic
import TauCeti.Topology.Algebra.GroupAction.FreeLocus

/-!
# Torsion-free ball quotients

Let `B` be the open unit ball of `EuclideanSpace ℂ q` with the complex hyperbolic metric, of Kähler
form `ω = -i∂∂bar log (1 - ‖x‖²)`, and let `Γ` be a subgroup of `PU(1, q)`. The orbit space `Γ \ B`
is `TauCeti.BallQuotient Γ`.

Let `Γ` be discrete and torsion free. Then `Γ` acts freely and properly discontinuously, so `Γ \ B`
is a Hausdorff complex manifold, the projection `π : B → Γ \ B` is a holomorphic covering map and a
local biholomorphism, and the fundamental group of `Γ \ B` is isomorphic to `Γ`. The form `ω` and
the metric descend to a closed form `ω_Γ` and a complete Kähler metric with fundamental form `ω_Γ`.
If `n` is the complex dimension of `B`, the Ricci form of this metric is `-(n + 1) ω_Γ`.

The orbit space is compact exactly when `Γ` is a uniform lattice in `PU(1, q)`, and its Riemannian
volume is finite exactly when `Γ` is a lattice.

The complex manifold structure is Mathlib's structure on the orbit space of a free, properly
discontinuous action, found by instance search. The metric is normalized as on the ball: it is the
metric `g(v, w) = ω(v, i w)` of `TauCeti.ComplexUnitBall.riemannianMetric`.

## Main definitions

* `TauCeti.BallQuotient`: the orbit space `Γ \ B`.
* `TauCeti.BallQuotient.fundamentalGroupEquiv`: the isomorphism of its fundamental group with `Γ`.
* `TauCeti.BallQuotient.kahlerForm`: the descended Kähler form `ω_Γ`.
* `TauCeti.BallQuotient.riemannianMetric`: the descended metric.

## Main results

* `TauCeti.BallQuotient.isCoveringMap_quotientMk_iff`: for discrete `Γ`, the projection is a
  covering map exactly when `Γ` acts freely.
* `TauCeti.BallQuotient.isQuotientCoveringMap` and
  `TauCeti.BallQuotient.isLocalDiffeomorph_quotientMk`: the projection is a covering map, with
  deck group `Γ`, and a local biholomorphism.
* `TauCeti.BallQuotient.fundamentalGroupEquiv_apply_of_lift`: the class of a loop whose lift ends
  at `γ • x` corresponds to `γ⁻¹`.
* `TauCeti.BallQuotient.isClosed_kahlerForm`, `TauCeti.BallQuotient.eq_kahlerForm_iff`: `ω_Γ` is
  closed, and it is the only smooth form with pullback `ω`.
* `TauCeti.BallQuotient.riemannianMetric_inner_mfderiv`,
  `TauCeti.BallQuotient.eq_riemannianMetric_iff`: the differential of the projection preserves
  inner products, and the descended metric is the only one with this property.
* `TauCeti.BallQuotient.isKahlerMetric_riemannianMetric`,
  `TauCeti.BallQuotient.fundamentalForm_riemannianMetric`: the descended metric is a Kähler metric
  with fundamental form `ω_Γ`.
* `TauCeti.BallQuotient.completeSpace_ofRiemannianMetric`: it is complete.
* `TauCeti.BallQuotient.ricciTensor_eq`, `TauCeti.BallQuotient.ricciTensor_ofComplexManifold`: the
  Ricci tensor is `-(n + 1)` times the metric, and the Ricci form is `-(n + 1) ω_Γ`.
* `TauCeti.BallQuotient.isUniformLattice_iff`: `Γ` is a uniform lattice exactly when it is discrete
  and `Γ \ B` is compact. This holds for all subgroups.
* `TauCeti.BallQuotient.riemannianVolume_univ`, `TauCeti.BallQuotient.isLattice_iff`: the volume of
  `Γ \ B` is the covolume of `Γ` on the ball, and it is finite exactly when `Γ` is a lattice.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §4.1.
-/

public section

open Bundle CovariantDerivative Manifold MeasureTheory Set TauCeti.Matrix
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- **The ball quotient** `Γ \ B` of a subgroup `Γ` of `PU(1, q)`: the space of orbits of `Γ` in the
open unit ball `B` of `EuclideanSpace ℂ q`. It is an abbreviation, so that the topology and the
manifold structure of orbit spaces apply. -/
abbrev BallQuotient (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)) : Type _ :=
  MulAction.orbitRel.Quotient Γ (ComplexUnitBall (EuclideanSpace ℂ q))

namespace BallQuotient

variable (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ))

/-! ### Topology -/

/-- A ball quotient is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (BallQuotient Γ) :=
  MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace

/-- A ball quotient is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (BallQuotient Γ) :=
  ContinuousConstSMul.secondCountableTopology

/-- The ball quotient of a discrete subgroup is Hausdorff. Without this shortcut, instance search
finds a longer proof from the proper action of `PU(1, q)`, and then fails to find
`T3Space (BallQuotient Γ)`. -/
instance instT2Space [DiscreteTopology Γ] : T2Space (BallQuotient Γ) :=
  t2Space_of_properlyDiscontinuousSMul_of_t2Space

section Lattice

variable [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  [BorelSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  {μ : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} [μ.IsHaarMeasure]

/-- **Uniform lattices and compact ball quotients**: a subgroup of `PU(1, q)` is a uniform lattice
exactly when it is discrete and its ball quotient is compact. The subgroup may have torsion. -/
theorem isUniformLattice_iff :
    Γ.IsUniformLattice μ ↔ DiscreteTopology Γ ∧ CompactSpace (BallQuotient Γ) := by
  rw [Subgroup.isUniformLattice_iff_discreteTopology_and_compactSpace,
    compactSpace_quotient_iff_compactSpace_orbitRelQuotient
      ComplexUnitBall.isProperMap_projective_smul_zero
      (MulAction.surjective_smul _ (0 : ComplexUnitBall (EuclideanSpace ℂ q))) Γ]

end Lattice

/-! ### Ramification -/

/-- **The projection to a ball quotient is ramified at the points with nontrivial stabilizer**: if
it is locally injective, then `Γ` acts freely. Here `Γ` is any subgroup of `PU(1, q)`. -/
theorem isCancelSMul_of_isLocallyInjective_quotientMk
    (h : IsLocallyInjective
      (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q))))) :
    IsCancelSMul Γ (ComplexUnitBall (EuclideanSpace ℂ q)) := by
  refine TauCeti.isCancelSMul_of_isLocallyInjective_quotientMk (fun γ hγ ↦ ?_) h
  rw [Subgroup.fixedBy_eq_fixedBy_coe]
  exact ComplexUnitBall.interior_fixedBy_eq_empty (OneMemClass.coe_eq_one.not.2 hγ)

/-- **For a discrete subgroup `Γ` of `PU(1, q)`, the projection of the ball to its quotient is a
covering map exactly when `Γ` acts freely.** -/
theorem isCoveringMap_quotientMk_iff [DiscreteTopology Γ] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) ↔
      IsCancelSMul Γ (ComplexUnitBall (EuclideanSpace ℂ q)) :=
  ⟨fun h ↦ isCancelSMul_of_isLocallyInjective_quotientMk Γ
    h.isLocalHomeomorph.isLocallyInjective, fun _ ↦
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)).isCoveringMap⟩

/-! ### The complex manifold and its fundamental group -/

variable [DiscreteTopology Γ] [IsMulTorsionFree Γ]

-- The quotient by a torsion-free discrete subgroup is a complex manifold by instance search.
example : IsManifold 𝓘(ℂ, EuclideanSpace ℂ q) ω (BallQuotient Γ) := inferInstance

/-- **The projection of the ball to a torsion-free ball quotient is a covering map**, whose fibres
are the orbits of the freely acting group `Γ`. -/
theorem isQuotientCoveringMap : IsQuotientCoveringMap
    (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) Γ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **The projection of the ball to a torsion-free ball quotient is a local biholomorphism.** -/
theorem isLocalDiffeomorph_quotientMk :
    IsLocalDiffeomorph 𝓘(ℂ, EuclideanSpace ℂ q) 𝓘(ℂ, EuclideanSpace ℂ q) ω
      (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) :=
  TauCeti.isLocalDiffeomorph_quotientMk

/-- **The fundamental group of a torsion-free ball quotient is `Γ`.** The isomorphism depends on a
point `x` of the ball over the base point. It sends the class of a loop whose lift from `x` ends at
`γ • x` to `γ⁻¹` (`TauCeti.BallQuotient.fundamentalGroupEquiv_apply_of_lift`); the map to `γ` itself
reverses products. -/
def fundamentalGroupEquiv (x : ComplexUnitBall (EuclideanSpace ℂ q)) :
    FundamentalGroup (BallQuotient Γ) (Quotient.mk _ x) ≃* Γ :=
  ((isQuotientCoveringMap Γ).fundamentalGroupEquiv (x := Quotient.mk _ x) ⟨x, rfl⟩).trans
    (MulEquiv.inv' Γ).symm

/-- The isomorphism `fundamentalGroupEquiv Γ x` sends the class of a loop `p` to `γ⁻¹`, if the lift
`c` of `p` to the ball which starts at `x` ends at `γ • x`. -/
theorem fundamentalGroupEquiv_apply_of_lift {x : ComplexUnitBall (EuclideanSpace ℂ q)}
    {p : Path (Quotient.mk _ x : BallQuotient Γ) (Quotient.mk _ x)}
    {c : C(unitInterval, ComplexUnitBall (EuclideanSpace ℂ q))}
    (hc : Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q))) ∘ c = p)
    (h0 : c 0 = x) {γ : Γ} (h1 : c 1 = γ • x) :
    fundamentalGroupEquiv Γ x (.of (.mk p)) = γ⁻¹ := by
  rw [fundamentalGroupEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
  -- `IsQuotientCoveringMap.fundamentalGroupEquiv` is by definition the bijective homomorphism
  -- `IsQuotientCoveringMap.fundamentalGroupToMulOpposite`.
  refine Eq.trans ((isQuotientCoveringMap Γ).fundamentalGroupToMulOpposite_apply_mk_eq
    (x := Quotient.mk _ x) (e := ⟨x, rfl⟩) hc h0 h1) ?_
  simp

/-! ### The Kähler form and the Kähler metric -/

/-- **The Kähler form `ω_Γ` of a torsion-free ball quotient**: the descent of the invariant Kähler
form `ω = -i∂∂bar log (1 - ‖x‖²)` of the ball. -/
def kahlerForm : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ) :=
  SmoothForm.descend ComplexUnitBall.kahlerForm fun γ ↦
    ComplexUnitBall.mpullback_projective_smul_kahlerForm
      (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)

variable {Γ} in
/-- `ω_Γ` is the unique smooth form on `Γ \ B` whose pullback to the ball is `ω`. -/
theorem eq_kahlerForm_iff {β : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ)} :
    β = kahlerForm Γ ↔
      SmoothForm.mpullback
          (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q))))
          TauCeti.isLocalDiffeomorph_quotientMk.contMDiff β =
        ComplexUnitBall.kahlerForm :=
  SmoothForm.eq_descend_iff

/-- The pullback of `ω_Γ` to the ball is `ω`. -/
@[simp]
theorem mpullback_quotientMk_kahlerForm :
    SmoothForm.mpullback
        (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q))))
        TauCeti.isLocalDiffeomorph_quotientMk.contMDiff (kahlerForm Γ) =
      ComplexUnitBall.kahlerForm :=
  eq_kahlerForm_iff.1 rfl

/-- **The Kähler form of a torsion-free ball quotient is closed.** -/
theorem isClosed_kahlerForm : (kahlerForm Γ).IsClosed :=
  SmoothForm.isClosed_descend_iff.2 ComplexUnitBall.isClosed_kahlerForm

omit [DiscreteTopology Γ] [IsMulTorsionFree Γ] in
/-- The complex hyperbolic metric of the ball is invariant under `Γ`. -/
private theorem riemannianMetric_inner_mfderiv_smul (γ : Γ)
    (x : ComplexUnitBall (EuclideanSpace ℂ q)) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) x) :
    ComplexUnitBall.riemannianMetric.inner (γ • x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (γ • ·) x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q) (γ • ·) x w) =
      ComplexUnitBall.riemannianMetric.inner x v w := by
  have h := ComplexUnitBall.inner_mfderiv_projective_smul
    (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) x v w
  rw [ComplexUnitBall.inner_eq_riemannianMetric_inner,
    ComplexUnitBall.inner_eq_riemannianMetric_inner] at h
  -- The action of `γ : Γ` is by definition that of its image in `PU(1, q)`.
  exact h

/-- **The metric of a torsion-free ball quotient**: the descent of the complex hyperbolic metric of
the ball. -/
def riemannianMetric : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ q) ∞ (EuclideanSpace ℂ q)
    (fun y : BallQuotient Γ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y) :=
  ComplexUnitBall.riemannianMetric.quotient (riemannianMetric_inner_mfderiv_smul Γ)

/-- The metric of a torsion-free ball quotient, applied to the images under the differential of the
projection of two tangent vectors of the ball, is their inner product for the metric of the
ball. -/
@[simp]
theorem riemannianMetric_inner_mfderiv (x : ComplexUnitBall (EuclideanSpace ℂ q))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) x) :
    (riemannianMetric Γ).inner (Quotient.mk _ x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q)
          (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q)
          (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) x w) =
      ComplexUnitBall.riemannianMetric.inner x v w :=
  ComplexUnitBall.riemannianMetric.quotient_inner_mfderiv
    (riemannianMetric_inner_mfderiv_smul Γ) x v w

variable {Γ} in
/-- The metric of a torsion-free ball quotient is the unique smooth metric for which the
differential of the projection from the ball preserves inner products. -/
theorem eq_riemannianMetric_iff
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ q) ∞ (EuclideanSpace ℂ q)
      (fun y : BallQuotient Γ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y)} :
    h = riemannianMetric Γ ↔
      ∀ (x : ComplexUnitBall (EuclideanSpace ℂ q))
        (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) x),
        h.inner (Quotient.mk _ x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q)
              (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q)
              (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) x w) =
          ComplexUnitBall.riemannianMetric.inner x v w := by
  refine ⟨fun hh x v w ↦ hh ▸ riemannianMetric_inner_mfderiv Γ x v w, fun hh ↦ ?_⟩
  have hπ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q)
      ((∞ : ℕ∞ω) + 1)
      (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) :=
    TauCeti.isLocalDiffeomorph_quotientMk
  refine (ComplexUnitBall.riemannianMetric.pullback_eq_iff_eq_quotient
    (riemannianMetric_inner_mfderiv_smul Γ) h hπ.contMDiff
    fun x ↦ (hπ.isInvertible_mfderiv (by simp) x).injective).1 ?_
  ext x v w
  rw [ContMDiffRiemannianMetric.pullback_inner, hh]

/-- **The metric of a torsion-free ball quotient is a Kähler metric.** -/
theorem isKahlerMetric_riemannianMetric : IsKahlerMetric (riemannianMetric Γ) :=
  ComplexUnitBall.isKahlerMetric_riemannianMetric.quotient (riemannianMetric_inner_mfderiv_smul Γ)

/-- **The fundamental form of the metric of a torsion-free ball quotient is `ω_Γ`.** -/
theorem fundamentalForm_riemannianMetric :
    (riemannianMetric Γ).fundamentalForm (isKahlerMetric_riemannianMetric Γ).inner_I_smul =
      kahlerForm Γ := by
  -- `riemannianMetric Γ` is by definition the quotient of the metric of the ball.
  have h : (riemannianMetric Γ).fundamentalForm
      (isKahlerMetric_riemannianMetric Γ).inner_I_smul = _ :=
    ComplexUnitBall.riemannianMetric.fundamentalForm_quotient
      (riemannianMetric_inner_mfderiv_smul Γ)
      ComplexUnitBall.isKahlerMetric_riemannianMetric.inner_I_smul
  rw [eq_kahlerForm_iff, h, SmoothForm.mpullback_quotientMk_descend]
  exact ComplexUnitBall.fundamentalForm_riemannianMetric

/-- A torsion-free ball quotient carries the metric descended from the ball. -/
instance instRiemannianBundle : RiemannianBundle
    (fun y : BallQuotient Γ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y) :=
  ⟨(riemannianMetric Γ).toRiemannianMetric⟩

/-- The metric of a torsion-free ball quotient is smooth. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℂ q) ∞ (EuclideanSpace ℂ q)
      (fun y : BallQuotient Γ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric Γ)

/-- The metric of a torsion-free ball quotient is continuous. -/
instance instIsContinuousRiemannianBundle : IsContinuousRiemannianBundle (EuclideanSpace ℂ q)
    (fun y : BallQuotient Γ ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y) :=
  Bundle.instIsContinuousRiemannianBundle (riemannianMetric Γ).toContinuousRiemannianMetric

/-- The inner product of tangent vectors of a torsion-free ball quotient is that of the metric
`TauCeti.BallQuotient.riemannianMetric`. -/
theorem inner_eq_riemannianMetric_inner (y : BallQuotient Γ)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y) :
    inner ℝ v w = (riemannianMetric Γ).inner y v w :=
  -- `instRiemannianBundle` is built from `riemannianMetric`, so this holds by definition.
  (rfl)

/-- **The projection of the ball to a torsion-free ball quotient is a local isometry.** -/
theorem isLocalRiemannianIsometry_quotientMk :
    IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℂ q) 𝓘(ℝ, EuclideanSpace ℂ q)
      (Quotient.mk (MulAction.orbitRel Γ (ComplexUnitBall (EuclideanSpace ℂ q)))) :=
  ComplexUnitBall.riemannianMetric.isLocalRiemannianIsometry_quotient
    (riemannianMetric_inner_mfderiv_smul Γ)

/-! ### Completeness -/

/-- Every geodesic of a torsion-free ball quotient is defined for all time. -/
theorem isGeodesicallyCompleteAt (y : BallQuotient Γ) :
    Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ) y := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  exact (isLocalRiemannianIsometry_quotientMk Γ).isGeodesicallyCompleteAt
    (ComplexUnitBall.isGeodesicallyCompleteAt x)

/-- **The metric of a torsion-free ball quotient is complete**: the quotient is a complete metric
space for its Riemannian distance. -/
theorem completeSpace_ofRiemannianMetric :
    letI : MetricSpace (BallQuotient Γ) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ q) _
    CompleteSpace (BallQuotient Γ) := by
  let : MetricSpace (BallQuotient Γ) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ q) _
  let y : BallQuotient Γ := Quotient.mk _ 0
  exact (Manifold.completeSpace_iff_isGeodesicallyCompleteAt
    (I := 𝓘(ℝ, EuclideanSpace ℂ q)) y).2 (isGeodesicallyCompleteAt Γ y)

/-! ### The Ricci form -/

/-- **A torsion-free ball quotient is Einstein**: its Ricci tensor is `-(n + 1)` times the metric,
where `n` is its complex dimension. -/
@[simp 1100]
theorem ricciTensor_eq (y : BallQuotient Γ) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ)).ricciTensor y u v =
      -(Fintype.card q + 1) * inner ℝ u v := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  have hπ := isLocalRiemannianIsometry_quotientMk Γ
  obtain ⟨u, rfl⟩ := (hπ.isInvertible_mfderiv x).surjective u
  obtain ⟨v, rfl⟩ := (hπ.isInvertible_mfderiv x).surjective v
  rw [hπ.ricciTensor_mfderiv, hπ.inner_mfderiv, ComplexUnitBall.ricciTensor_eq,
    finrank_euclideanSpace]

/-- **The Ricci curvature of a torsion-free ball quotient is negative.** -/
theorem ricciTensor_self_neg {y : BallQuotient Γ} {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y}
    (hv : v ≠ 0) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ)).ricciTensor y v v < 0 := by
  rw [ricciTensor_eq]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) (real_inner_self_pos.2 hv)

/-- **The Ricci form of a torsion-free ball quotient is `-(n + 1) ω_Γ`**, where `n` is its complex
dimension and the Ricci form is `(u, v) ↦ Ric(i u, v)`. -/
theorem ricciTensor_ofComplexManifold (y : BallQuotient Γ)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℂ q) y) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ)).ricciTensor y
        (SmoothAlmostComplexStructure.ofComplexManifold (EuclideanSpace ℂ q) (BallQuotient Γ) y u)
        v =
      -(Fintype.card q + 1) * (kahlerForm Γ).eval₂ y u v := by
  rw [ricciTensor_eq, ← fundamentalForm_riemannianMetric,
    ContMDiffRiemannianMetric.eval₂_fundamentalForm, inner_eq_riemannianMetric_inner]

/-! ### Volume -/

/-- **The volume of a torsion-free ball quotient** is the covolume of `Γ` for the action on the ball
with its invariant volume, that is, the volume of any fundamental domain. -/
theorem riemannianVolume_univ :
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ) univ =
      covolume Γ (Metric.ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨F, -, -, hF⟩ := ProjectiveIndefiniteUnitaryGroup.exists_isFundamentalDomain_ball Γ
  have he : MeasurePreserving (ComplexUnitBall.homeomorphBall (EuclideanSpace ℂ q))
      (riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ q) (ComplexUnitBall (EuclideanSpace ℂ q)))
      (ballVolume q) :=
    ⟨(ComplexUnitBall.homeomorphBall _).continuous.measurable, (ballVolume_def q).symm⟩
  have hF' : IsFundamentalDomain Γ (ComplexUnitBall.homeomorphBall (EuclideanSpace ℂ q) ⁻¹' F)
      (riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ q) (ComplexUnitBall (EuclideanSpace ℂ q))) :=
    hF.preimage_of_equiv he.quasiMeasurePreserving Function.bijective_id fun γ x ↦
      ComplexUnitBall.homeomorphBall_projective_smul
        (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) x
  have := hF'.hasFundamentalDomain
  have := (isQuotientCoveringMap Γ).smulInvariantMeasure_riemannianVolume
    (isLocalRiemannianIsometry_quotientMk Γ).inner_mfderiv rfl
  rw [(isQuotientCoveringMap Γ).riemannianVolume_univ_eq_covolume
      (isLocalRiemannianIsometry_quotientMk Γ).inner_mfderiv rfl,
    hF'.covolume_eq_volume, he.measure_preimage hF.nullMeasurableSet, hF.covolume_eq_volume]

variable [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  [BorelSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  {μ : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} [μ.IsHaarMeasure]

/-- **Lattices and ball quotients of finite volume**: a torsion-free discrete subgroup of `PU(1, q)`
is a lattice exactly when its ball quotient has finite Riemannian volume. -/
theorem isLattice_iff :
    Γ.IsLattice μ ↔
      riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ q) (BallQuotient Γ) univ < (∞ : ℝ≥0∞) := by
  rw [ProjectiveIndefiniteUnitaryGroup.isLattice_iff_discreteTopology_and_covolume_ball_lt_top,
    and_iff_right ‹_›, riemannianVolume_univ]

end BallQuotient

end TauCeti
