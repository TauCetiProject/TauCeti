/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation

/-!
# The moduli spaces of flat connections, based and unbased

For the moduli spaces of flat connections we assume both models are boundaryless and the group
model is finite-dimensional. For freeness of the based gauge action on all connections,
completeness of the group model suffices over a preconnected base.

Let `P → B` be a smooth principal `G`-bundle with gauge group `𝒢`
(`TauCeti.PrincipalBundle.gaugeGroup`), acting on the flat connection forms on `P` by
`u • A = (Φ_{u⁻¹})^* A` (`TauCeti.PrincipalBundle.flatConnectionForms`). This file defines the two
moduli spaces of smooth flat connections on the fixed bundle `P`. It also defines the moduli space
of connections with a prescribed gauge-invariant curvature, which needs neither of the assumptions
above.

* The **moduli space of flat connections** (`TauCeti.PrincipalBundle.flatModuli`) is the orbit
  space of the flat connection forms under `𝒢`. More generally, for a two-form `ζ` on the total
  space fixed by `𝒢`, the connection forms with curvature `ζ` have an orbit space
  (`TauCeti.PrincipalBundle.curvatureModuli`).
* Fix a point `x₀` of the total space. The **based gauge group**
  (`TauCeti.PrincipalBundle.basedGaugeGroup x₀`) is the normal subgroup of the gauge functions with
  `u(x₀) = 1`, the kernel of evaluation at `x₀` (`TauCeti.PrincipalBundle.evalGauge x₀`). Since
  `u(x₀ · g) = g⁻¹ u(x₀) g`, it only depends on the fibre of `x₀`
  (`TauCeti.PrincipalBundle.basedGaugeGroup_op_smul`): it is the group of gauge transformations
  fixing a point of `P` over a base point of `B`. The **framed moduli space**
  (`TauCeti.PrincipalBundle.framedFlatModuli x₀`) is the orbit space of the flat connection forms
  under the based gauge group.

The quotient group `𝒢 / 𝒢_{x₀}` acts on the framed moduli space
(`MulAction.orbitRel.Quotient.instMulActionQuotientGroup`), and evaluation at `x₀` identifies it
with a subgroup of `G` (`TauCeti.PrincipalBundle.quotientBasedGaugeGroupEquivRange`). The unbased
moduli space is the quotient of the framed one by this residual action
(`TauCeti.PrincipalBundle.framedFlatModuliQuotientEquiv`).

Over a preconnected base, a gauge transformation fixing a connection and equal to `1` at `x₀` is
the identity, so the based gauge group acts freely on connection forms
(`TauCeti.PrincipalBundle.IsConnectionForm.stabilizer_basedGaugeGroup_eq_bot`). The framed moduli
space therefore carries no isotropy, and all the isotropy of the unbased one is in the residual
action: the stabilizer of the framed class of a flat connection `A` in `𝒢 / 𝒢_{x₀}` is isomorphic
to the stabilizer of `A` in `𝒢` (`TauCeti.PrincipalBundle.framedFlatModuliStabilizerEquiv`).
This is the comparison of stabilizers between the framed and unbased moduli spaces; evaluation at
`x₀` embeds the stabilizer of `A` in `G`
(`TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`). No compactness of `B`
or `G`, no irreducibility of `A`, and no topology on the moduli spaces is involved.

## Main definitions

* `TauCeti.PrincipalBundle.curvatureModuli`: connection forms with a prescribed gauge-invariant
  curvature modulo the gauge group.
* `TauCeti.PrincipalBundle.flatModuli`: flat connection forms modulo the gauge group.
* `TauCeti.PrincipalBundle.framedFlatModuli x₀`: flat connection forms modulo the based gauge group.
* `TauCeti.PrincipalBundle.framedFlatModuliQuotientEquiv`: the unbased moduli space is the framed
  one modulo the residual action.
* `TauCeti.PrincipalBundle.framedFlatModuliStabilizerEquiv`: the residual stabilizer of a framed
  flat connection is its stabilizer in the gauge group.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.stabilizer_basedGaugeGroup_eq_bot`: over a preconnected
  base, the based gauge group acts freely on connection forms.
* `TauCeti.PrincipalBundle.stabilizer_quotientGroup_framedFlatModuli_mk`: the
  residual stabilizer of a framed flat connection is the image of its stabilizer in the gauge
  group.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006v1, §2 (the based gauge group
  and its free action on connections).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (the framed and unbased moduli spaces of flat connections and their stabilizers).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J.
  80 (1995), 737–756, §1 (the gauge group and the stabilizers of connections).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Sections 2 and 6 (flat connections modulo gauge,
  the based gauge group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LieGroup IG ∞ G]

variable [PrincipalBundle G P] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Free action of the based gauge group -/

namespace IsConnectionForm

variable [CompleteSpace EG] [PreconnectedSpace B]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The based gauge group acts freely on connection forms**: over a preconnected base, a gauge
transformation fixing a connection form and equal to `1` at `x₀` is the identity. See Huebschmann,
*The singularities of Yang–Mills connections for bundles on a surface. I*, §2. -/
theorem stabilizer_basedGaugeGroup_eq_bot (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    MulAction.stabilizer (basedGaugeGroup IB IG x₀) A = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun u hu ↦ Subtype.ext ?_
  have hstab : (u : gaugeGroup G P IB IG) ∈ gaugeStabilizer A := by
    rw [← stabilizer_eq_gaugeStabilizer, MulAction.mem_stabilizer_iff, ← Subgroup.smul_def]
    exact MulAction.mem_stabilizer_iff.mp hu
  exact hA.eq_one_of_mem_gaugeStabilizer_of_apply_eq_one hstab
    (mem_basedGaugeGroup_iff.mp u.property)

end IsConnectionForm

/-! ### The moduli spaces -/

variable (G P IB IG) in
/-- The **moduli space of connections with curvature `ζ`** on `P`, for a two-form `ζ` fixed by the
gauge group: the connection forms `A` with `gaugeCurvature β A = ζ` modulo the gauge group, where
the quadratic term of `gaugeCurvature β A` is formed with the bilinear map `β`. When `β` is the Lie
bracket of `𝔤`, this is the curvature of `A`, and over a surface `ζ` can be the harmonic
representative of the central curvature class of `P`. -/
abbrev curvatureModuli (β : EG →L[ℝ] EG →L[ℝ] EG)
    {ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2}
    (hζ : ∀ u : gaugeGroup G P IB IG, u • ζ = ζ) :=
  MulAction.orbitRel.Quotient (gaugeGroup G P IB IG) (curvatureLevel G P IB IG β hζ)

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

variable (G P IB IG) in
/-- The **moduli space of flat connections** on `P`: the flat connection forms modulo the gauge
group. Here `β` is the bracket of `𝔤`, through which flatness `dA + ½ [A ∧ A] = 0` is defined. -/
abbrev flatModuli (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :=
  MulAction.orbitRel.Quotient (gaugeGroup G P IB IG) (flatConnectionForms G P IB IG hβ)

variable (IB IG) in
/-- The **framed moduli space of flat connections** on `P` at `x₀`: the flat connection forms
modulo the based gauge group of the gauge functions with `u(x₀) = 1`. The residual group
`𝒢 / 𝒢_{x₀}` acts on it (`MulAction.orbitRel.Quotient.instMulActionQuotientGroup`). -/
abbrev framedFlatModuli (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) :=
  MulAction.orbitRel.Quotient (basedGaugeGroup IB IG x₀) (flatConnectionForms G P IB IG hβ)

variable (IB IG) in
/-- **The unbased moduli space is the framed one modulo the residual group**: the orbits of
`𝒢 / 𝒢_{x₀}` on the framed moduli space are the points of the moduli space of flat connections. -/
def framedFlatModuliQuotientEquiv (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) :
    MulAction.orbitRel.Quotient (gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀)
        (framedFlatModuli IB IG hβ x₀) ≃
      flatModuli G P IB IG hβ :=
  Subgroup.orbitRelQuotientEquiv _

/-- The class of the framed class of `A` is the class of `A`. -/
@[simp]
theorem framedFlatModuliQuotientEquiv_mk (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) (A : flatConnectionForms G P IB IG hβ) :
    framedFlatModuliQuotientEquiv IB IG hβ x₀
        (Quotient.mk'' (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀)) =
      (Quotient.mk'' A : flatModuli G P IB IG hβ) :=
  Subgroup.orbitRelQuotientEquiv_mk _ A

/-- The inverse of `framedFlatModuliQuotientEquiv` sends the class of `A` to the class of the
framed class of `A`. -/
@[simp]
theorem framedFlatModuliQuotientEquiv_symm_mk
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (x₀ : ManifoldTotalSpace G P)
    (A : flatConnectionForms G P IB IG hβ) :
    (framedFlatModuliQuotientEquiv IB IG hβ x₀).symm (Quotient.mk'' A : flatModuli G P IB IG hβ) =
      Quotient.mk'' (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) :=
  Subgroup.orbitRelQuotientEquiv_symm_mk _ A

/-! ### Stabilizers of the framed and unbased moduli spaces -/

/-- **The residual stabilizer of a framed flat connection** is the image in `𝒢 / 𝒢_{x₀}` of the
stabilizer of the connection in the gauge group. -/
theorem stabilizer_quotientGroup_framedFlatModuli_mk
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (x₀ : ManifoldTotalSpace G P)
    (A : flatConnectionForms G P IB IG hβ) :
    MulAction.stabilizer (gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀)
        (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) =
      (gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)).map
        (QuotientGroup.mk' _) := by
  rw [Subgroup.stabilizer_quotientGroup_orbitRelQuotient_mk, SubMulAction.stabilizer_of_subMul,
    stabilizer_eq_gaugeStabilizer]

variable [PreconnectedSpace B]

omit [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] in
/-- The quotient map `𝒢 → 𝒢 / 𝒢_{x₀}` is injective on the stabilizer of a connection form, since
the based gauge group acts freely. -/
private theorem injective_mk'_comp_subtype [CompleteSpace EG]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) :
    Injective
      ((QuotientGroup.mk' (basedGaugeGroup IB IG x₀)).comp (gaugeStabilizer A).subtype) := by
  intro u v huv
  refine Subtype.ext (hA.eq_of_mem_gaugeStabilizer_of_apply_eq u.property v.property (x₀ := x₀) ?_)
  simpa [inv_mul_eq_one] using QuotientGroup.eq.mp huv

/-- **The stabilizers of the framed and unbased moduli spaces agree.** Over a preconnected base,
the stabilizer of the framed class of a flat connection `A` under the residual group
`𝒢 / 𝒢_{x₀}` is isomorphic, by the quotient map, to the stabilizer of `A` in the gauge group.
This is the comparison of stabilizers in Huebschmann, *The singularities of Yang–Mills connections
for bundles on a surface. II*, Theorem 2.3 and Lemma 2.4. -/
def framedFlatModuliStabilizerEquiv (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) (A : flatConnectionForms G P IB IG hβ) :
    gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) ≃*
      MulAction.stabilizer (gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀)
        (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) :=
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  (MonoidHom.ofInjective
      (injective_mk'_comp_subtype ((mem_flatConnectionForms_iff hβ).mp A.property).1 x₀)).trans
    (MulEquiv.subgroupCongr (by
      rw [stabilizer_quotientGroup_framedFlatModuli_mk, MonoidHom.range_comp,
        Subgroup.range_subtype]))

@[simp]
theorem coe_framedFlatModuliStabilizerEquiv_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (x₀ : ManifoldTotalSpace G P)
    (A : flatConnectionForms G P IB IG hβ)
    (u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) :
    (framedFlatModuliStabilizerEquiv hβ x₀ A u : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀) =
      ((u : gaugeGroup G P IB IG) : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀) := by
  simp [framedFlatModuliStabilizerEquiv, MonoidHom.ofInjective_apply]

end TauCeti.PrincipalBundle
