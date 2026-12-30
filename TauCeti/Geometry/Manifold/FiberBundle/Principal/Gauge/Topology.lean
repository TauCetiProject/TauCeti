/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The topology of the moduli spaces of flat connections

Let `P → B` be a smooth principal `G`-bundle over a finite-dimensional manifold, with gauge group
`𝒢`. The smooth one-forms on the total space carry the weak Whitney topology of uniform convergence
of all derivatives on compact sets (`TauCeti.SmoothForm.weakWhitneyTopology`). A gauge
transformation `Φ_u` acts by pullback, so it acts by a homeomorphism
(`TauCeti.PrincipalBundle.instContinuousConstSMulGaugeGroupSmoothForm`). The flat connection forms
carry the subspace topology, and the framed and unbased moduli spaces

`A_flat / 𝒢_{x₀}` and `A_flat / 𝒢`

(`TauCeti.PrincipalBundle.framedFlatModuli`, `TauCeti.PrincipalBundle.flatModuli`) the quotient
topologies. Both quotient maps are open, by Mathlib's `MulAction.isOpenQuotientMap_quotientMk`. The
unbased moduli space is the quotient of the framed one by the residual group `𝒢 / 𝒢_{x₀}`, as a
topological space (`TauCeti.PrincipalBundle.framedFlatModuliQuotientHomeomorph`).

The topologies are available after `open scoped TauCeti.ManifoldWeakWhitney`.

## Main definitions

* `TauCeti.PrincipalBundle.framedFlatModuliQuotientHomeomorph`: the homeomorphism from the quotient
  of the framed moduli space by the residual group to the unbased moduli space.

## Main results

* `TauCeti.PrincipalBundle.instContinuousConstSMulGaugeGroupSmoothForm`: the gauge group acts on
  smooth one-forms by homeomorphisms.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Sections 2 and 6 (the gauge group acting on the
  space of connections, and flat connections modulo gauge).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 (the framed and
  unbased moduli spaces of flat connections).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The gauge group acts on smooth one-forms by homeomorphisms** for the weak Whitney topology:
a gauge function acts by the pullback along a gauge transformation. -/
instance instContinuousConstSMulGaugeGroupSmoothForm [FiniteDimensional ℝ EB] :
    ContinuousConstSMul (gaugeGroup G P IB IG)
      (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F 1) where
  continuous_const_smul u := by
    have := FiniteDimensional.proper_real (EB × EG)
    simp only [gaugeGroup_smul_def]
    exact SmoothForm.continuous_mpullback_weakWhitney _

variable [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

variable (IB IG) in
/-- **The unbased moduli space of flat connections is the framed one modulo the residual group, as a
topological space.** The underlying bijection is
`TauCeti.PrincipalBundle.framedFlatModuliQuotientEquiv`. -/
def framedFlatModuliQuotientHomeomorph (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) :
    MulAction.orbitRel.Quotient (gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀)
        (framedFlatModuli IB IG hβ x₀) ≃ₜ
      flatModuli G P IB IG hβ :=
  (basedGaugeGroup IB IG x₀).orbitRelQuotientHomeomorph

/-- The underlying equivalence of `framedFlatModuliQuotientHomeomorph` is
`framedFlatModuliQuotientEquiv`. -/
@[simp]
theorem framedFlatModuliQuotientHomeomorph_toEquiv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (x₀ : ManifoldTotalSpace G P) :
    (framedFlatModuliQuotientHomeomorph IB IG hβ x₀).toEquiv =
      framedFlatModuliQuotientEquiv IB IG hβ x₀ := by
  ext q
  induction q using Quotient.inductionOn with | h q
  induction q using Quotient.inductionOn with | h A
  exact (Subgroup.orbitRelQuotientHomeomorph_mk _ A).trans
    (framedFlatModuliQuotientEquiv_mk hβ x₀ A).symm

/-- The class of the framed class of `A` is sent to the class of `A`. -/
@[simp]
theorem framedFlatModuliQuotientHomeomorph_mk (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) (A : flatConnectionForms G P IB IG hβ) :
    framedFlatModuliQuotientHomeomorph IB IG hβ x₀
        (Quotient.mk'' (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀)) =
      (Quotient.mk'' A : flatModuli G P IB IG hβ) :=
  Subgroup.orbitRelQuotientHomeomorph_mk _ A

/-- The inverse of `framedFlatModuliQuotientHomeomorph` sends the class of `A` to the class of the
framed class of `A`. -/
@[simp]
theorem framedFlatModuliQuotientHomeomorph_symm_mk
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (x₀ : ManifoldTotalSpace G P)
    (A : flatConnectionForms G P IB IG hβ) :
    (framedFlatModuliQuotientHomeomorph IB IG hβ x₀).symm
        (Quotient.mk'' A : flatModuli G P IB IG hβ) =
      Quotient.mk'' (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) :=
  Subgroup.orbitRelQuotientHomeomorph_symm_mk _ A

end TauCeti.PrincipalBundle
