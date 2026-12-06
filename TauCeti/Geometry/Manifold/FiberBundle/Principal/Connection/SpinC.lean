/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Lift
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Projection

/-!
# The `Spinᶜ` connection form

A `Spinᶜ` structure on an oriented Riemannian manifold `B` gives a principal `Spinᶜ(n)`-bundle `R`
with a smooth map `f : R → P ×_B Q` to the fibre product of the oriented orthonormal frame bundle
`P`, a principal `SO(n)`-bundle, and the circle bundle `Q` of the determinant line `L`. It covers
the identity of `B` and is equivariant along the covering homomorphism
`[s, z] ↦ (π(s), z²) : Spinᶜ(n) → SO(n) × U(1)`, whose differential at the identity is an
isomorphism `e : spinᶜ(n) ≃ so(n) × u(1)`
(`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv`). A connection
form `A` on `P`, such as the Levi-Civita connection, and a connection form `A'` on `Q`, a unitary
connection on `L`, lift to the **`Spinᶜ` connection form**

`ω = e⁻¹ ∘ f^* (A, A')`

on `R` (`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`), a connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.spinCConnectionForm`). It is the lift of
`TauCeti.PrincipalBundle.FiberProd.liftForm` for this homomorphism; the principal bundles here are
arbitrary smooth principal bundles with these structure groups.

**Changing the connection on the determinant line.** The central circle `ι z = [1, z]` maps to
`(1, z²)`, so the differential of `[s, z] ↦ (π(s), z²)` sends its tangent vector `v` to `(0, 2 v)`
and the inverse of `e` sends `(0, v)` to the central direction `v / 2`
(`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod`).
Hence, if `f` covers the identity of `B`, changing the circle connection `A'` to `A' + π_Q^* a`
changes the `Spinᶜ` connection form by `a / 2` in the central direction
(`TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm_add_mpullback_proj`):

`ω_(A' + a) = ω_(A') + (1 / 2) ι_* (π_R^* a)`,

with `ι_*` the differential of `ι`. The factor is the inverse of the derivative `2` of `z ↦ z²`,
not an input. It is the source of the factor `1 / 2` in `∇_(A + a) = ∇_A + a / 2` for the
connection induced on spinors, on which the central circle acts with weight one, while on `L`, on
which it acts with weight two, the induced connection changes by `a`; the induced connections
themselves are not treated in this file.

**Curvature.** Both components of `e` are differentials of homomorphisms, so they preserve
brackets, and the components of the curvature `F_ω` under `e` are the pullbacks `f^* pr₁^* F_A`
and `f^* pr₂^* F_A'` of the curvatures of `A` and `A'`
(`TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm`,
`TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm`): the
rotation part of the curvature of the `Spinᶜ` connection is that of `A`, and its determinant part
that of `A'`.

## Main definitions

* `TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`: the `Spinᶜ` connection form of an
  `SO(n)`-connection and a `U(1)`-connection.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.spinCConnectionForm`: it is a connection form.
* `TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm_add_mpullback_proj`: changing the
  `U(1)`-connection by `a` changes the `Spinᶜ` connection form by `a / 2` in the central direction.
* `TauCeti.PrincipalBundle.FiberProd.mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm`,
  `TauCeti.PrincipalBundle.FiberProd.mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm`: the
  rotation and determinant parts of the curvature of the `Spinᶜ` connection form are the
  pullbacks of the curvatures of the `SO(n)`- and `U(1)`-connections, with pointwise forms
  `fst_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_gaugeCurvature_spinCConnectionForm` and
  `snd_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_gaugeCurvature_spinCConnectionForm`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra TauCeti.CliffordAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.PrincipalBundle

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)))

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {R : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)]
  [∀ b, TopologicalSpace (R b)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) R]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) R IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {P : B → Type*} [TopologicalSpace (TotalSpace (SpecialOrthogonalUnitsRange(n)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (SpecialOrthogonalUnitsRange(n)) P]
  [ContMDiffFiberBundle ∞ (SpecialOrthogonalUnitsRange(n)) P IB
    𝓘(ℝ, SpecialOrthogonalLieModel(n))]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]
  {f : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R →
    ManifoldTotalSpace (SpecialOrthogonalUnitsRange(n) × Circle) (FiberProd P Q)}

namespace FiberProd

variable (hQ) in
/-- The **`Spinᶜ` connection form** of a connection form `A` on a principal `SO(n)`-bundle `P`
and a connection form `A'` on a principal circle bundle `Q`, along a smooth map `f` from a
principal `Spinᶜ(n)`-bundle `R` into `P ×_B Q`: the lift `e⁻¹ ∘ f^* (A, A')` through the
isomorphism `e : spinᶜ(n) ≃ so(n) × u(1)` of Lie algebras, the differential at the identity of
`[s, z] ↦ (π(s), z²)`. For a `Spinᶜ` structure, `P` is the oriented orthonormal frame bundle, `Q`
the circle bundle of the determinant line, `A` the Levi-Civita connection and `A'` a unitary
connection on the determinant line. -/
def spinCConnectionForm
    (hf : ContMDiff (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (𝓘(ℝ, SpecialOrthogonalLieModel(n)).prod (𝓡 1))) ∞ f)
    (A : SmoothForm (IB.prod 𝓘(ℝ, SpecialOrthogonalLieModel(n)))
      (ManifoldTotalSpace (SpecialOrthogonalUnitsRange(n)) P) (SpecialOrthogonalLieModel(n)) 1)
    (A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1 :=
  liftForm hf (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ) A A'

variable (hf : ContMDiff (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (𝓘(ℝ, SpecialOrthogonalLieModel(n)).prod (𝓡 1))) ∞ f)
    (A : SmoothForm (IB.prod 𝓘(ℝ, SpecialOrthogonalLieModel(n)))
      (ManifoldTotalSpace (SpecialOrthogonalUnitsRange(n)) P) (SpecialOrthogonalLieModel(n)) 1)
    (A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1)

theorem spinCConnectionForm_def :
    spinCConnectionForm hQ hf A A' =
      liftForm hf (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ) A A' :=
  (rfl)

/-- **Changing the connection on the determinant line changes the `Spinᶜ` connection by half.**
If `f` covers the identity of `B`, replacing the circle connection `A'` by `A' + π_Q^* a` adds to
the `Spinᶜ` connection form half of the pullback `π_R^* a`, read in the central direction through
the differential `ι_*` of the central circle `ι z = [1, z]`:

`ω_(A' + a) = ω_(A') + (1 / 2) ι_* (π_R^* a)`.

The factor `1 / 2` is the inverse of the derivative `2` of the determinant `z ↦ z²` on the central
circle
(`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod`). -/
theorem spinCConnectionForm_add_mpullback_proj
    (hproj : ∀ x, ManifoldTotalSpace.proj _ (FiberProd P Q) (f x) =
      ManifoldTotalSpace.proj _ R x)
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    spinCConnectionForm hQ hf A
        (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle Q IB (𝓡 1)) a) =
      spinCConnectionForm hQ hf A A' +
        SmoothForm.mapCoeff
          ((2 : ℝ)⁻¹ • (spinCGroup.ofCircle (realCliffordForm n 0) hQ).groupLieAlgebraMap (𝓡 1)
            (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
          (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ _ R IB _) a) := by
  refine (liftForm_add_mpullback_proj_right hf _ A A' hproj a).trans ?_
  congr 3
  ext v : 1
  exact (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_symm_zero_prod n hQ v).trans
    (map_smul _ _ _)

/-! ### The curvature of the `Spinᶜ` connection form -/

variable {βK : realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
    realSpinLieModel n × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      realSpinLieModel n × EuclideanSpace ℝ (Fin 1)}
  {β : SpecialOrthogonalLieModel(n) →L[ℝ] SpecialOrthogonalLieModel(n) →L[ℝ]
    SpecialOrthogonalLieModel(n)}
  {β' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}

/-- The `so(n)`-component of `e : spinᶜ(n) ≃ so(n) × u(1)` carries the bracket `βK` of `spinᶜ(n)`
to the bracket `β` of `so(n)`. -/
private theorem fst_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_apply
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (SpecialOrthogonalUnitsRange(n)), β a b = ⁅a, b⁆)
    (a b : realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) :
    (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ (βK a b)).1 =
      β (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ a).1
        (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ b).1 := by
  -- The first projection `SO(n) × U(1) → SO(n)` is a smooth homomorphism with the linear
  -- projection as differential, so the bracket of the product is componentwise.
  have h := (ContMDiffMonoidMorphism.fst (I := 𝓘(ℝ, SpecialOrthogonalLieModel(n)))
    (I' := 𝓡 1) (n := ∞) (G := SpecialOrthogonalUnitsRange(n))
      (G' := Circle)).groupLieAlgebraMap_lie
      (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ a)
      (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ b)
  rw [ContMDiffMonoidMorphism.toMonoidHom_fst, MonoidHom.groupLieAlgebraMap_fst] at h
  -- The brackets live on the Lie algebras, which are the model spaces; the chain is assembled
  -- with `trans` because `rw` does not match across these type synonyms.
  exact (congrArg (fun y ↦ (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ
    y).1) (hβK a b)).trans ((congrArg Prod.fst
      (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie n hQ a b)).trans
        (h.trans (hβ _ _).symm))

/-- The `u(1)`-component of `e : spinᶜ(n) ≃ so(n) × u(1)` carries the bracket `βK` of `spinᶜ(n)`
to the bracket `β'` of `u(1)`. -/
private theorem snd_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_apply
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆)
    (a b : realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) :
    (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ (βK a b)).2 =
      β' (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ a).2
        (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ b).2 := by
  have h := (ContMDiffMonoidMorphism.snd (I := 𝓘(ℝ, SpecialOrthogonalLieModel(n)))
    (I' := 𝓡 1) (n := ∞) (G := SpecialOrthogonalUnitsRange(n))
      (G' := Circle)).groupLieAlgebraMap_lie
      (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ a)
      (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ b)
  rw [ContMDiffMonoidMorphism.toMonoidHom_snd, MonoidHom.groupLieAlgebraMap_snd] at h
  exact (congrArg (fun y ↦ (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ
    y).2) (hβK a b)).trans ((congrArg Prod.snd
      (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_lie n hQ a b)).trans
        (h.trans (hβ' _ _).symm))

/-- **The rotation part of the curvature of a `Spinᶜ` connection.** The `so(n)`-component, under
`e : spinᶜ(n) ≃ so(n) × u(1)`, of the curvature of the `Spinᶜ` connection form of `A` and `A'` is
the pullback `f^* pr₁^* F_A` of the curvature of the `SO(n)`-connection `A`. Here `βK` and `β` are
the brackets of `spinᶜ(n)` and `so(n)`, read on the model spaces. -/
theorem mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (SpecialOrthogonalUnitsRange(n)), β a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := SpecialOrthogonalLieModel(n)) ((ContinuousLinearMap.fst ℝ _ _).comp
        (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
        (gaugeCurvature βK (spinCConnectionForm hQ hf A A')) =
      SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (gaugeCurvature β A)) :=
  mapCoeff_fst_comp_gaugeCurvature_liftForm hf _ A A'
    (fst_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_apply hβK hβ)

/-- **The determinant part of the curvature of a `Spinᶜ` connection.** The `u(1)`-component, under
`e : spinᶜ(n) ≃ so(n) × u(1)`, of the curvature of the `Spinᶜ` connection form of `A` and `A'` is
the pullback `f^* pr₂^* F_A'` of the curvature of the circle connection `A'`. Here `βK` and `β'`
are the brackets of `spinᶜ(n)` and `u(1)`, read on the model spaces. -/
theorem mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆) :
    SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1)) ((ContinuousLinearMap.snd ℝ _ _).comp
        (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
        (gaugeCurvature βK (spinCConnectionForm hQ hf A A')) =
      SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (gaugeCurvature β' A')) :=
  mapCoeff_snd_comp_gaugeCurvature_liftForm hf _ A A'
    (snd_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_apply hβK hβ')

/-- The rotation part of the curvature of a `Spinᶜ` connection, at a point `p` of `R` and tangent
vectors `w`: the `so(n)`-component of `e (F_ω(w))` is `(f^* pr₁^* F_A)(w)`. -/
theorem fst_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ : ∀ a b : GroupLieAlgebra 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (SpecialOrthogonalUnitsRange(n)), β a b = ⁅a, b⁆)
    (p : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)
    (w : Fin 2 → TangentSpace (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) p) :
    (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ
        ((gaugeCurvature βK (spinCConnectionForm hQ hf A A')).val p w)).1 =
      (SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_fst (gaugeCurvature β A))).val p w := by
  -- `rw [SmoothForm.coe_mapCoeff]` does not find the coefficient map here, whose codomain is the
  -- Lie algebra of `SO(n)`, so the identity is unfolded by `Eq.trans`, which unifies up to
  -- definitional equality.
  have h := (SmoothForm.coe_mapCoeff _ _).symm.trans (congrArg Subtype.val
    (mapCoeff_fst_comp_gaugeCurvature_spinCConnectionForm hf A A' hβK hβ))
  exact (RoughForm.mapCoeff_apply _ _ p w).symm.trans (DFunLike.congr_fun (congrFun h p) w)

/-- The determinant part of the curvature of a `Spinᶜ` connection, at a point `p` of `R` and
tangent vectors `w`: the `u(1)`-component of `e (F_ω(w))` is `(f^* pr₂^* F_A')(w)`. -/
theorem snd_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv_gaugeCurvature_spinCConnectionForm
    (hβK : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), βK a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β' a b = ⁅a, b⁆)
    (p : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)
    (w : Fin 2 → TangentSpace (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) p) :
    (spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ
        ((gaugeCurvature βK (spinCConnectionForm hQ hf A A')).val p w)).2 =
      (SmoothForm.mpullback f hf
        (SmoothForm.mpullback _ contMDiff_fiberwiseMap_snd (gaugeCurvature β' A'))).val p w := by
  have h := congrArg (fun φ ↦ φ.val p w)
    (mapCoeff_snd_comp_gaugeCurvature_spinCConnectionForm hf A A' hβK hβ')
  rwa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] at h

end FiberProd

namespace IsConnectionForm

variable [∀ b, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (R b)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) R]
  [∀ b, MulAction (SpecialOrthogonalUnitsRange(n))ᵐᵒᵖ (P b)]
  [PrincipalBundle (SpecialOrthogonalUnitsRange(n)) P] [∀ b, MulAction Circleᵐᵒᵖ (Q b)]
  [PrincipalBundle Circle Q]

/-- **The `Spinᶜ` connection form is a connection form.** If `f` is smooth and equivariant along
`[s, z] ↦ (π(s), z²)`, then the `Spinᶜ` connection form of connection forms on the principal
`SO(n)`-bundle and on the circle bundle is a connection form on the principal `Spinᶜ(n)`-bundle. -/
theorem spinCConnectionForm
    {A : SmoothForm (IB.prod 𝓘(ℝ, SpecialOrthogonalLieModel(n)))
      (ManifoldTotalSpace (SpecialOrthogonalUnitsRange(n)) P) (SpecialOrthogonalLieModel(n)) 1}
    {A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hf : ContMDiff (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (𝓘(ℝ, SpecialOrthogonalLieModel(n)).prod (𝓡 1))) ∞ f)
    (hfφ : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) (x : ManifoldTotalSpace _ R),
      f (op g • x) = op (spinCGroup.realToSpecialOrthogonalProdDetSmoothRange n hQ g) • f x) :
    IsConnectionForm (FiberProd.spinCConnectionForm hQ hf A A') :=
  hA.liftForm hA' _ hf hfφ _
    (spinCGroup.coe_realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv n hQ)

end IsConnectionForm

end TauCeti.PrincipalBundle
