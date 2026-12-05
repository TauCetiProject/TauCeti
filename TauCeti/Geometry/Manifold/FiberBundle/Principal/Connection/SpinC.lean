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

## Main definitions

* `TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm`: the `Spinᶜ` connection form of an
  `SO(n)`-connection and a `U(1)`-connection.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.spinCConnectionForm`: it is a connection form.
* `TauCeti.PrincipalBundle.FiberProd.spinCConnectionForm_add_mpullback_proj`: changing the
  `U(1)`-connection by `a` changes the `Spinᶜ` connection form by `a / 2` in the central direction.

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
