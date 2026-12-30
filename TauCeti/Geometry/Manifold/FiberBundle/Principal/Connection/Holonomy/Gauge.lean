/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Holonomy
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Holonomy

/-!
# Gauge covariance of the holonomy of flat connections and the holonomy of the flat moduli

Let `P → B` be a smooth principal `G`-bundle with gauge group `𝒢`
(`TauCeti.PrincipalBundle.gaugeGroup`), acting on the total space by `Φ_u(x) = x · u(x)` and on
forms by `u • A = (Φ_{u⁻¹})^* A`. This file proves that the holonomy representation
`hol_(x₀) : π₁(B, b) →* G` of a flat connection, defined on based homotopy classes of loops
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`), is gauge covariant, and descends
it to the moduli spaces of flat connections. We use the holonomy representation when the
projection from the total space with its horizontal leaf topology is a quotient covering map
for the right action of `G`.

**The leaf topologies.** A gauge transformation `Φ_u` sends the horizontal local sections of `A`
to those of `u • A` (`TauCeti.PrincipalBundle.IsHorizontalSectionOn.gaugeMap_comp`). Hence it is a
homeomorphism between the total space with the leaf topology of `A` and with the leaf topology of
`u • A` (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.gaugeHomeomorph`), commuting with the
projections to the base and with the right action of `G`. So it carries lifts of paths for `A` to
lifts of paths for `u • A`.

**Gauge covariance.** Consequently the holonomy of `u • A` based at `Φ_u(x₀)` is that of `A` based
at `x₀` (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_gaugeMap`). Since
`Φ_u(x₀) = x₀ · u(x₀)`, the change of the point of the fibre
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_op_smul`) turns this into

`hol^{u • A}_(x₀)(γ) = u(x₀) hol^A_(x₀)(γ) u(x₀)⁻¹`

(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_smul`). For `C²` loops this is the
gauge covariance `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback_gaugeMap` of the
holonomy of horizontal lifts; here it holds for all based homotopy classes of continuous loops.

For the moduli maps and their injectivity we assume finite-dimensional boundaryless base and
group models, so flatness gives this covering.

**The moduli spaces.** Fix a point `x₀` over `b`. The holonomy of flat connection forms at `x₀`
(`TauCeti.PrincipalBundle.flatHolonomy`) is invariant under the based gauge group of the gauge
functions with `u(x₀) = 1`, so it descends to the framed moduli space
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomy`):

`framedFlatModuli x₀ → Hom(π₁(B, b), G)`.

It intertwines the residual action of `𝒢 / 𝒢_{x₀}` with conjugation by the values `u(x₀)`
(`TauCeti.PrincipalBundle.framedFlatModuliHolonomy_smul`). Taking conjugacy classes, the holonomy
descends to the unbased moduli space (`TauCeti.PrincipalBundle.flatModuliHolonomy`):

`flatModuli → Hom(π₁(B, b), G) / G`,

the conjugacy class of the framed holonomy of any framed lift
(`TauCeti.PrincipalBundle.flatModuliHolonomy_framedFlatModuliQuotientEquiv`). This map does not
depend on the point `x₀` of the fibre over `b`
(`TauCeti.PrincipalBundle.flatModuliHolonomy_op_smul`). These are the holonomy maps of the flat
moduli spaces whose images are compared with `Hom(π₁Σ, K)/K` in Huebschmann's description of the
moduli of flat connections.

**Injectivity.** Over a connected finite-dimensional base without boundary both holonomy maps are
injective (`TauCeti.PrincipalBundle.framedFlatModuliHolonomy_injective`,
`TauCeti.PrincipalBundle.flatModuliHolonomy_injective`): two flat connections define the same
framed point exactly when their holonomy representations at `x₀` are equal, and the same unbased
point exactly when they are conjugate
(`TauCeti.PrincipalBundle.framedFlatModuli_mk_eq_mk_iff_flatHolonomy`,
`TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_iff_conjugacyClass_flatHolonomy_eq`). Connections are
determined up to gauge by their holonomies along `C²` loops
(`TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_iff`). For a flat connection, the holonomy of a
differentiable loop is the value of its holonomy representation at the class of the affine
reparametrization (`TauCeti.PrincipalBundle.flatHolonomy_ofCurve`), so equal or conjugate
representations give equal or conjugate holonomies on differentiable loops.

**Stabilizers.** Assume the leaf projection is a quotient covering for the right action of `G`,
the group model is complete and the base is a connected Banach manifold without boundary.
The holonomies along `C²` loops and the holonomy representation have the same
centralizer in `G`
(`TauCeti.PrincipalBundle.IsConnectionForm.centralizer_holonomySet_eq_centralizer_range_holonomy`):
an element commuting with the `C²` holonomies is the value at `x₀` of a gauge transformation fixing
`A`, and the representation is gauge covariant. So evaluation at `x₀` identifies the stabilizer of
`A` in the gauge group with the centralizer of the image of its holonomy representation
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizerRangeHolonomy`), the
stabilizer of that representation under conjugation. The holonomy maps thus match the stabilizers
of the two sides, including those of the reducible connections. For a connected structure group
and a base of positive dimension, the gauge transformations acting trivially on all connections
form the group `I_P` of the constant central ones, so this identification descends to an
isomorphism of `Stab(A) / I_P` with `C(ρ) / Z(G)`, where `C(ρ)` is the centralizer of the image
of the holonomy `ρ` (`TauCeti.PrincipalBundle.residualStabilizerEquiv`). If the flat bundle of a
representation receives a smooth equivariant fibre-preserving map from the given bundle, then the
representation lies in the image of the framed holonomy map at every point that the map sends to
the class `[e₀, 1]` of the identity over the constant path `e₀` of the universal cover
(`MonoidHom.mem_range_framedFlatModuliHolonomy`), and its conjugacy class lies in the
image of the unbased holonomy map (`MonoidHom.conjugacyClass_mem_range_flatModuliHolonomy`; both in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Range`). The continuity of the
holonomy maps is proved in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge.Continuity`.

## Main definitions

* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.gaugeHomeomorph`: a gauge transformation as
  a homeomorphism between leaf topologies.
* `TauCeti.PrincipalBundle.flatHolonomy`: the holonomy representation of a flat connection form.
* `TauCeti.PrincipalBundle.framedFlatModuliHolonomy`: the holonomy map of the framed moduli space.
* `TauCeti.PrincipalBundle.flatModuliHolonomy`: the holonomy map of the unbased moduli space, to
  conjugacy classes of representations.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizerRangeHolonomy`: the
  stabilizer identification under the completeness and base hypotheses above.
* `TauCeti.PrincipalBundle.gaugeStabilizerEquivCentralizerRangeFlatHolonomy`: the same
  identification for a flat connection form over a connected finite-dimensional base.
* `TauCeti.PrincipalBundle.residualStabilizerEquiv`: for a connected structure group and a base of
  positive dimension, the induced isomorphism of the stabilizer modulo the ineffective kernel of the
  gauge action with the centralizer of the holonomy modulo the centre of `G`.

## Main results

* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_gaugeMap`: the holonomy of `u • A`
  at `Φ_u(x₀)` is the holonomy of `A` at `x₀`.
* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_smul`: gauge covariance,
  `hol^{u • A}_(x₀) = u(x₀) hol^A_(x₀) u(x₀)⁻¹`.
* `TauCeti.PrincipalBundle.framedFlatModuliHolonomy_smul`: the framed holonomy map intertwines the
  residual action with conjugation.
* `TauCeti.PrincipalBundle.framedFlatModuliHolonomy_injective`,
  `TauCeti.PrincipalBundle.flatModuliHolonomy_injective`: the holonomy maps of the framed and of
  the unbased moduli space are injective over a connected base.
* `IsConnectionForm.range_evalGaugeStabilizer_eq_centralizer_range_holonomy`, in the namespace
  `TauCeti.PrincipalBundle`: under the stabilizer hypotheses above, evaluation maps the stabilizer
  onto the centralizer of the holonomy representation.
* `TauCeti.PrincipalBundle.range_evalGaugeStabilizer_eq_centralizer_range_flatHolonomy`: the same
  for a flat connection over a connected base and its holonomy representation `flatHolonomy`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections and their holonomy representations).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (flat connections modulo gauge and
  representations of the fundamental group modulo conjugation).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (the framed and unbased moduli spaces of flat connections and their holonomy).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology unitInterval

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Gauge transformations of horizontal local sections -/

namespace IsHorizontalSectionOn

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {s : B → ManifoldTotalSpace G P} {U : Set B}

/-- **Gauge transformations of horizontal local sections.** If `s` is a horizontal local section
of `A` over an open set `U`, then `Φ_u ∘ s` is a horizontal local section of the gauge transform
`u • A` over `U`. -/
theorem gaugeMap_comp (hs : IsHorizontalSectionOn A s U) (hU : IsOpen U)
    (u : gaugeGroup G P IB IG) :
    IsHorizontalSectionOn (u • A) (gaugeMap (u : ManifoldTotalSpace G P → G) ∘ s) U := by
  have h : A = SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) (u • A) := by
    rw [← inv_smul_eq_mpullback, inv_smul_smul]
  rw [h] at hs
  exact hs.comp_of_mpullback _ (proj_gaugeMap _) hU

end IsHorizontalSectionOn

/-! ### Gauge transformations of the leaf topologies -/

namespace WithHorizontalLeafTopology

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Gauge transformations are continuous for the leaf topologies.** For a gauge function `u` and
`A' = u • A`, the gauge transformation `Φ_u` is continuous from the leaf topology of `A` to the
leaf topology of `A'`: the preimage of the image of a horizontal local section `t` of `A'` is the
image of the horizontal local section `Φ_{u⁻¹} ∘ t` of `A`. -/
theorem continuous_mk_gaugeMap (u : gaugeGroup G P IB IG) (h : u • A = A') :
    Continuous fun x : WithHorizontalLeafTopology A ↦
      (⟨gaugeMap (u : ManifoldTotalSpace G P → G) x.toTotalSpace⟩ :
        WithHorizontalLeafTopology A') := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨t, V, hV, ht, rfl⟩
  have ht' : IsHorizontalSectionOn A
      (gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) ∘ t) V := by
    have := ht.gaugeMap_comp hV u⁻¹
    rwa [← h, inv_smul_smul] at this
  convert isOpen_image_mk ht' hV using 1
  ext ⟨x⟩
  simp only [mem_preimage, mem_image, comp_apply, WithHorizontalLeafTopology.mk.injEq]
  refine exists_congr fun b ↦ and_congr_right fun _ ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · rw [hb]
    exact gaugeMap_inv_gaugeMap u x
  · rw [← hb]
    exact (gaugeMap_gaugeMap_inv u (t b)).symm

variable (A) in
/-- **A gauge transformation as a homeomorphism of leaf topologies**: `Φ_u : x ↦ x · u(x)` from
the total space with the leaf topology of `A` to the total space with the leaf topology of the gauge
transform `u • A`, with inverse `Φ_{u⁻¹}`. -/
def gaugeHomeomorph (u : gaugeGroup G P IB IG) :
    WithHorizontalLeafTopology A ≃ₜ WithHorizontalLeafTopology (u • A) where
  toFun x := ⟨gaugeMap (u : ManifoldTotalSpace G P → G) x.toTotalSpace⟩
  invFun y := ⟨gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) y.toTotalSpace⟩
  left_inv x := WithHorizontalLeafTopology.ext (gaugeMap_inv_gaugeMap u x.toTotalSpace)
  right_inv y := WithHorizontalLeafTopology.ext (gaugeMap_gaugeMap_inv u y.toTotalSpace)
  continuous_toFun := continuous_mk_gaugeMap u rfl
  continuous_invFun := continuous_mk_gaugeMap u⁻¹ (inv_smul_smul u A)

@[simp]
theorem toTotalSpace_gaugeHomeomorph (u : gaugeGroup G P IB IG) (x : WithHorizontalLeafTopology A) :
    (gaugeHomeomorph A u x).toTotalSpace =
      gaugeMap (u : ManifoldTotalSpace G P → G) x.toTotalSpace :=
  (rfl)

@[simp]
theorem gaugeHomeomorph_mk (u : gaugeGroup G P IB IG) (x : ManifoldTotalSpace G P) :
    gaugeHomeomorph A u ⟨x⟩ = ⟨gaugeMap (u : ManifoldTotalSpace G P → G) x⟩ :=
  (rfl)

@[simp]
theorem toTotalSpace_gaugeHomeomorph_symm (u : gaugeGroup G P IB IG)
    (y : WithHorizontalLeafTopology (u • A)) :
    ((gaugeHomeomorph A u).symm y).toTotalSpace =
      gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) y.toTotalSpace :=
  (rfl)

/-- The gauge homeomorphism covers the identity of the base. -/
@[simp]
theorem proj_gaugeHomeomorph (u : gaugeGroup G P IB IG) (x : WithHorizontalLeafTopology A) :
    proj (gaugeHomeomorph A u x) = proj x := by
  rw [proj_def, proj_def, toTotalSpace_gaugeHomeomorph, proj_gaugeMap]

/-- The gauge homeomorphism commutes with the right action of the structure group. -/
theorem gaugeHomeomorph_smul (u : gaugeGroup G P IB IG) (g : Gᵐᵒᵖ)
    (x : WithHorizontalLeafTopology A) :
    gaugeHomeomorph A u (g • x) = g • gaugeHomeomorph A u x := by
  ext
  rw [toTotalSpace_gaugeHomeomorph, toTotalSpace_smul, toTotalSpace_smul,
    toTotalSpace_gaugeHomeomorph]
  exact gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup u.property) g.unop x.toTotalSpace

/-! ### Gauge covariance of the holonomy representation -/

/-- **The holonomy of a gauge transform, at the transformed point.** The holonomy representation of
`u • A` based at `Φ_u(x₀) = x₀ · u(x₀)` is the holonomy representation of `A` based at `x₀`:
the gauge homeomorphism carries lifts of loops for `A` to lifts of loops for `u • A`. Both leaf
projections are assumed to be quotient covering maps for the right action of `G`. -/
theorem holonomy_gaugeMap
    (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    (u : gaugeGroup G P IB IG)
    (hp' : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology (u • A) → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomy hp' (gaugeMap (u : ManifoldTotalSpace G P → G) x₀)
        ((proj_gaugeMap _ x₀).trans hx₀) =
      holonomy hp x₀ hx₀ := by
  ext γ
  rw [holonomy_eq_iff_coe_monodromyPerm_eq, IsCoveringMap.coe_monodromyPerm]
  have h := IsCoveringMap.fiberMap_monodromy hp.isCoveringMap hp'.isCoveringMap
    (gaugeHomeomorph A u).toContinuousMap (funext (proj_gaugeHomeomorph u)) γ.asHom
    ⟨⟨x₀⟩, (proj_mk x₀).trans hx₀⟩
  have he : Function.fiberMap (gaugeHomeomorph A u).toContinuousMap
      (funext (proj_gaugeHomeomorph u)) b ⟨⟨x₀⟩, (proj_mk x₀).trans hx₀⟩ =
        ⟨⟨gaugeMap (u : ManifoldTotalSpace G P → G) x₀⟩,
          (proj_mk _).trans ((proj_gaugeMap _ x₀).trans hx₀)⟩ :=
    Subtype.ext (Function.fiberMap_apply_coe _ _ _ _)
  have h₁ := coe_monodromyPerm_eq_op_holonomy_smul hp x₀ hx₀ γ
  rw [IsCoveringMap.coe_monodromyPerm] at h₁
  rw [he, Subtype.ext_iff, Function.fiberMap_apply_coe, h₁] at h
  rw [← h, ← smul_mk]
  exact (gaugeHomeomorph_smul u _ _).trans (by rw [gaugeHomeomorph_mk, smul_mk])

/-- **Gauge covariance of the holonomy representation.** For a gauge function `u`, the holonomy
representation of the gauge transform `u • A` based at `x₀` is the conjugate of that of `A` by
`u(x₀)`: `hol^{u • A}_(x₀)(γ) = u(x₀) hol^A_(x₀)(γ) u(x₀)⁻¹`. Both leaf projections are assumed
to be quotient covering maps for the right action of `G`. -/
theorem holonomy_smul
    (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    (u : gaugeGroup G P IB IG)
    (hp' : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology (u • A) → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (γ : FundamentalGroup B b) :
    holonomy hp' x₀ hx₀ γ =
      (u : ManifoldTotalSpace G P → G) x₀ * holonomy hp x₀ hx₀ γ *
        ((u : ManifoldTotalSpace G P → G) x₀)⁻¹ := by
  have h := congrArg (· γ) (holonomy_gaugeMap hp u hp' hx₀)
  simp only [gaugeMap_apply] at h
  rw [holonomy_op_smul hp' hx₀] at h
  rw [← h]
  group

end WithHorizontalLeafTopology

/-! ### The holonomy maps of the moduli spaces of flat connections -/

section Moduli

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- The **holonomy representation of a flat connection form** `A`, based at a point `x₀` over
`b`: the homomorphism `π₁(B, b) →* G` read off from the covering of the base by the total space with
the leaf topology of `A` (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`). Here `β`
is the bracket of `𝔤`, through which flatness is defined. -/
def flatHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (A : flatConnectionForms G P IB IG hβ) : FundamentalGroup B b →* G :=
  WithHorizontalLeafTopology.holonomy
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj
      ((mem_flatConnectionForms_iff hβ).1 A.property).1
      ((mem_flatConnectionForms_iff hβ).1 A.property).2) x₀ hx₀

/-- The holonomy representation of a flat connection form is the holonomy representation of its
leaf covering, for any proof that the projection is a covering. -/
theorem flatHolonomy_eq_holonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (A : flatConnectionForms G P IB IG hβ)
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj :
        WithHorizontalLeafTopology (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) →
          B) Gᵐᵒᵖ) :
    flatHolonomy hβ x₀ hx₀ A = WithHorizontalLeafTopology.holonomy hp x₀ hx₀ :=
  (rfl)

/-- **Gauge covariance of the holonomy of flat connections**: the holonomy representation of
`u • A` at `x₀` is that of `A` conjugated by `u(x₀)`. -/
theorem flatHolonomy_smul (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (u : gaugeGroup G P IB IG) (A : flatConnectionForms G P IB IG hβ) :
    flatHolonomy hβ x₀ hx₀ (u • A) =
      ConjAct.toConjAct ((u : ManifoldTotalSpace G P → G) x₀) • flatHolonomy hβ x₀ hx₀ A := by
  ext γ
  rw [MonoidHom.conjAct_smul_def, ConjAct.ofConjAct_toConjAct, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact WithHorizontalLeafTopology.holonomy_smul _ u _ hx₀ γ

variable (IB IG) in
/-- The **holonomy map of the framed moduli space** of flat connections at `x₀`: the holonomy
representation `π₁(B, b) →* G` based at `x₀`, which is invariant under the based gauge group of the
gauge functions with `u(x₀) = 1`. -/
def framedFlatModuliHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    framedFlatModuli IB IG hβ x₀ → (FundamentalGroup B b →* G) :=
  MulAction.orbitRelQuotientLift (flatHolonomy hβ x₀ hx₀) fun u A ↦ by
    rw [Subgroup.smul_def, flatHolonomy_smul, mem_basedGaugeGroup_iff.1 u.property, map_one,
      one_smul]

/-- The holonomy map of the framed moduli space sends the class of `A` to the holonomy of `A`. -/
@[simp]
theorem framedFlatModuliHolonomy_mk (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (A : flatConnectionForms G P IB IG hβ) :
    framedFlatModuliHolonomy IB IG hβ x₀ hx₀ (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) =
      flatHolonomy hβ x₀ hx₀ A :=
  MulAction.orbitRelQuotientLift_mk A

/-- **The framed holonomy map intertwines the residual action with conjugation.** The class `q` of
a gauge function `u` modulo the based gauge group acts on the framed moduli space, and the holonomy
changes by conjugation with `u(x₀)`, the value of `q` under
`TauCeti.PrincipalBundle.quotientBasedGaugeGroupEquivRange`. -/
theorem framedFlatModuliHolonomy_smul (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (q : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀) (c : framedFlatModuli IB IG hβ x₀) :
    framedFlatModuliHolonomy IB IG hβ x₀ hx₀ (q • c) =
      ConjAct.toConjAct (quotientBasedGaugeGroupEquivRange IB IG x₀ q : G) •
        framedFlatModuliHolonomy IB IG hβ x₀ hx₀ c := by
  induction q using QuotientGroup.induction_on with | H u =>
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  rw [MulAction.orbitRel.Quotient.mk_smul_mk, framedFlatModuliHolonomy_mk,
    framedFlatModuliHolonomy_mk, quotientBasedGaugeGroupEquivRange_mk, flatHolonomy_smul]

/-- The framed holonomy map intertwines the action of the class of a gauge function `u` modulo the
based gauge group with conjugation by `u(x₀)`. -/
theorem framedFlatModuliHolonomy_mk_smul (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (u : gaugeGroup G P IB IG) (c : framedFlatModuli IB IG hβ x₀) :
    framedFlatModuliHolonomy IB IG hβ x₀ hx₀
        ((QuotientGroup.mk u : gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀) • c) =
      ConjAct.toConjAct ((u : ManifoldTotalSpace G P → G) x₀) •
        framedFlatModuliHolonomy IB IG hβ x₀ hx₀ c := by
  rw [framedFlatModuliHolonomy_smul, quotientBasedGaugeGroupEquivRange_mk]

variable (IB IG) in
/-- The **holonomy map of the moduli space** of flat connections: the conjugacy class of the
holonomy representation `π₁(B, b) →* G` based at a point `x₀` over `b`, which is invariant under
the gauge group by gauge covariance. It does not depend on the choice of `x₀` in the fibre over `b`
(`TauCeti.PrincipalBundle.flatModuliHolonomy_op_smul`). -/
def flatModuliHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    flatModuli G P IB IG hβ → MonoidHom.ConjugacyClass (FundamentalGroup B b) G :=
  MulAction.orbitRelQuotientLift (fun A ↦ (flatHolonomy hβ x₀ hx₀ A).conjugacyClass) fun u A ↦ by
    rw [flatHolonomy_smul, ← MonoidHom.quotient_mk_eq_conjugacyClass,
      ← MonoidHom.quotient_mk_eq_conjugacyClass]
    exact Quotient.sound (MulAction.mem_orbit _ _)

/-- The holonomy map of the moduli space sends the class of `A` to the conjugacy class of the
holonomy of `A`. -/
@[simp]
theorem flatModuliHolonomy_mk (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (A : flatConnectionForms G P IB IG hβ) :
    flatModuliHolonomy IB IG hβ x₀ hx₀ (Quotient.mk'' A : flatModuli G P IB IG hβ) =
      (flatHolonomy hβ x₀ hx₀ A).conjugacyClass :=
  MulAction.orbitRelQuotientLift_mk A

/-- **The unbased holonomy is the class of the framed holonomy**: the holonomy map of the moduli
space, applied to the image of a framed class `c`, is the conjugacy class of the framed holonomy
of `c`. -/
theorem flatModuliHolonomy_framedFlatModuliQuotientEquiv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (c : framedFlatModuli IB IG hβ x₀) :
    flatModuliHolonomy IB IG hβ x₀ hx₀
        (framedFlatModuliQuotientEquiv IB IG hβ x₀ (Quotient.mk'' c)) =
      (framedFlatModuliHolonomy IB IG hβ x₀ hx₀ c).conjugacyClass := by
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  rw [framedFlatModuliQuotientEquiv_mk, flatModuliHolonomy_mk, framedFlatModuliHolonomy_mk]

/-- **The unbased holonomy does not depend on the point of the fibre**: replacing `x₀` by `x₀ · g`
conjugates the holonomy representation by `g`, which does not change its conjugacy class. -/
theorem flatModuliHolonomy_op_smul (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) (g : G) :
    flatModuliHolonomy IB IG hβ (op g • x₀) ((ManifoldTotalSpace.proj_smul _ x₀).trans hx₀) =
      flatModuliHolonomy IB IG hβ x₀ hx₀ := by
  funext c
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  rw [flatModuliHolonomy_mk, flatModuliHolonomy_mk, MonoidHom.conjugacyClass_eq_iff]
  refine ⟨g⁻¹, MonoidHom.ext fun γ ↦ ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  exact WithHorizontalLeafTopology.holonomy_op_smul _ hx₀ g γ


/-! ### Injectivity of the holonomy maps -/

section Injective

/-- **The holonomy representation of a flat connection on differentiable loops.** For a
differentiable curve `γ` with `γ s = b` and `γ t = b`, the representation of a flat connection
form `A` based at `x₀` sends the loop class of `γ` from time `s` to time `t` to the holonomy of `γ`
from time `s` to time `t`. -/
theorem flatHolonomy_ofCurve (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (A : flatConnectionForms G P IB IG hβ) {γ : ℝ → B} (hγ : MDifferentiable 𝓘(ℝ, ℝ) IB γ) {s t : ℝ}
    (hs : γ s = b) (ht : γ t = b) :
    flatHolonomy hβ x₀ hx₀ A (FundamentalGroup.ofCurve hγ.continuous hs ht) =
      holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ := by
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  rw [flatHolonomy_eq_holonomy hβ hx₀ A
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2)]
  exact hA.1.holonomy_ofCurve_of_gaugeCurvature_eq_zero hA.2 hx₀ hγ hs ht

variable [PreconnectedSpace B]

/-- **Points of the framed moduli space are determined by their holonomy representation.** Over a
connected finite-dimensional base without boundary, two flat connections define the same point of
the framed moduli space at `x₀` exactly when their holonomy representations
`π₁(B, b) →* G` based at `x₀` are equal. -/
theorem framedFlatModuli_mk_eq_mk_iff_flatHolonomy
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) (A A' : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) = Quotient.mk'' A' ↔
      flatHolonomy hβ x₀ hx₀ A = flatHolonomy hβ x₀ hx₀ A' := by
  refine ⟨fun h ↦ by simpa using congrArg (framedFlatModuliHolonomy IB IG hβ x₀ hx₀) h,
    fun h ↦ (framedFlatModuli_mk_eq_mk_iff hβ x₀ A A').2 fun γ s t hγ hs hts ↦ ?_⟩
  have hs' := hs.trans hx₀
  have hd := hγ.mdifferentiable two_ne_zero
  rw [← flatHolonomy_ofCurve hβ hx₀ A hd hs' (hts.trans hs'),
    ← flatHolonomy_ofCurve hβ hx₀ A' hd hs' (hts.trans hs'), h]

/-- **The holonomy map of the framed moduli space is injective**: a point of the framed moduli
space of flat connections at `x₀` is determined by its holonomy representation `π₁(B, b) →* G`. -/
theorem framedFlatModuliHolonomy_injective
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Injective (framedFlatModuliHolonomy IB IG hβ x₀ hx₀) := by
  intro c c' h
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  obtain ⟨A', rfl⟩ := Quotient.mk''_surjective c'
  rw [framedFlatModuliHolonomy_mk, framedFlatModuliHolonomy_mk] at h
  exact (framedFlatModuli_mk_eq_mk_iff_flatHolonomy hβ hx₀ A A').2 h

/-- **Points of the moduli space are determined by the conjugacy class of their holonomy
representation.** Over a connected finite-dimensional base without boundary, two flat connections
define the same point of the moduli space of flat connections exactly when their holonomy
representations `π₁(B, b) →* G` based at a point `x₀` over `b` are conjugate. -/
theorem flatModuli_mk_eq_mk_iff_conjugacyClass_flatHolonomy_eq
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) (A A' : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) = Quotient.mk'' A' ↔
      (flatHolonomy hβ x₀ hx₀ A).conjugacyClass = (flatHolonomy hβ x₀ hx₀ A').conjugacyClass := by
  refine ⟨fun h ↦ by simpa using congrArg (flatModuliHolonomy IB IG hβ x₀ hx₀) h, fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := MonoidHom.conjugacyClass_eq_iff.1 h
  refine (flatModuli_mk_eq_mk_iff hβ x₀ A A').2 ⟨k, fun γ s t hγ hs hts ↦ ?_⟩
  have hs' := hs.trans hx₀
  have hd := hγ.mdifferentiable two_ne_zero
  rw [← flatHolonomy_ofCurve hβ hx₀ A hd hs' (hts.trans hs'),
    ← flatHolonomy_ofCurve hβ hx₀ A' hd hs' (hts.trans hs'), hk]
  simp [mul_assoc]

/-- **The holonomy map of the moduli space is injective**: a point of the moduli space of flat
connections is determined by the conjugacy class of its holonomy representation
`π₁(B, b) →* G`. -/
theorem flatModuliHolonomy_injective (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Injective (flatModuliHolonomy IB IG hβ x₀ hx₀) := by
  intro c c' h
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  obtain ⟨A', rfl⟩ := Quotient.mk''_surjective c'
  rw [flatModuliHolonomy_mk, flatModuliHolonomy_mk] at h
  exact (flatModuli_mk_eq_mk_iff_conjugacyClass_flatHolonomy_eq hβ hx₀ A A').2 h

end Injective

end Moduli

/-! ### The stabilizer and the centralizer of the holonomy representation -/

namespace IsConnectionForm

variable [CompleteSpace EG] [PreconnectedSpace B]
  [BoundarylessManifold IB B] [CompleteSpace EB]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The holonomies of `C²` loops and the holonomy representation have the same centralizer.**
Let `B` be a connected Banach manifold without boundary and let the group model be complete.
Suppose the projection with the horizontal leaf topology of `A` is a quotient covering map for
the right action of `G`. Then an element of `G` commutes with the holonomy of `A` along every `C²`
loop at `b`, computed from `x₀`, exactly when it commutes with every value of the holonomy
representation `π₁(B, b) →* G` based at `x₀`. -/
theorem centralizer_holonomySet_eq_centralizer_range_holonomy (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Subgroup.centralizer (holonomySet A x₀) =
      Subgroup.centralizer (range (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.centralizer_le
    (WithHorizontalLeafTopology.holonomySet_subset_range_holonomy hA hp x₀ hx₀))
  rw [← hA.range_evalGaugeStabilizer x₀] at hg
  obtain ⟨u, rfl⟩ := hg
  have hu : (u : gaugeGroup G P IB IG) • A = A :=
    MulAction.mem_stabilizer_iff.1 ((stabilizer_eq_gaugeStabilizer A).ge u.property)
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨γ, rfl⟩
  have h := WithHorizontalLeafTopology.holonomy_smul hp u (by rwa [hu]) hx₀ γ
  rw [WithHorizontalLeafTopology.holonomy_congr hu _ hp] at h
  rw [evalGaugeStabilizer_apply]
  exact eq_mul_inv_iff_mul_eq.1 h

/-- **The stabilizer evaluates onto the centralizer of the holonomy representation.**
Let `B` be a connected Banach manifold without boundary and let the group model be complete.
Suppose the projection with the horizontal leaf topology of `A` is a quotient covering map for the
right action of `G`. Then the values at `x₀` of gauge transformations fixing `A` are exactly the
elements of `G` commuting with the image of the holonomy representation `π₁(B, b) →* G` at `x₀`. -/
theorem range_evalGaugeStabilizer_eq_centralizer_range_holonomy (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    (evalGaugeStabilizer A x₀).range =
      Subgroup.centralizer (range (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  rw [hA.range_evalGaugeStabilizer x₀,
    hA.centralizer_holonomySet_eq_centralizer_range_holonomy hp hx₀]

/-- **Evaluation at `x₀` identifies the stabilizer of `A` with the centralizer of its holonomy
representation.** The base is a connected Banach manifold without boundary, the group model is
complete and the projection with the horizontal leaf topology of `A` is a quotient covering map for
the right action of `G`. -/
def gaugeStabilizerEquivCentralizerRangeHolonomy (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    gaugeStabilizer A ≃*
      Subgroup.centralizer (range (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) :=
  (hA.gaugeStabilizerEquivCentralizer x₀).trans
    (MulEquiv.subgroupCongr (hA.centralizer_holonomySet_eq_centralizer_range_holonomy hp hx₀))

/-- The isomorphism of the stabilizer with the centralizer of the holonomy representation is
evaluation at `x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizerRangeHolonomy_apply (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (u : gaugeStabilizer A) :
    (hA.gaugeStabilizerEquivCentralizerRangeHolonomy hp hx₀ u : G) =
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ := by
  simp [gaugeStabilizerEquivCentralizerRangeHolonomy]

/-- The gauge transformation fixing `A` attached to an element `g` of the centralizer of the
holonomy representation takes the value `g` at `x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizerRangeHolonomy_symm_apply_apply (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (g : Subgroup.centralizer (range (WithHorizontalLeafTopology.holonomy hp x₀ hx₀))) :
    ((((hA.gaugeStabilizerEquivCentralizerRangeHolonomy hp hx₀).symm g : gaugeStabilizer A) :
      gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ = g := by
  rw [← gaugeStabilizerEquivCentralizerRangeHolonomy_apply hA hp hx₀, MulEquiv.apply_symm_apply]

end IsConnectionForm

section Flat

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [PreconnectedSpace B] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **The values at `x₀` of the stabilizer of a flat connection form the centralizer of its holonomy
representation** based at `x₀`, over a connected base. -/
theorem range_evalGaugeStabilizer_eq_centralizer_range_flatHolonomy
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) (A : flatConnectionForms G P IB IG hβ) :
    (evalGaugeStabilizer A.val x₀).range =
      Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A)) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  obtain ⟨hA, hF⟩ := (mem_flatConnectionForms_iff hβ).1 A.property
  rw [flatHolonomy_eq_holonomy hβ hx₀ A
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hF)]
  exact hA.range_evalGaugeStabilizer_eq_centralizer_range_holonomy _ hx₀

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {b : B} {x₀ : ManifoldTotalSpace G P}
  (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) (A : flatConnectionForms G P IB IG hβ)

/-- Evaluation at `x₀` identifies the stabilizer of a flat connection `A` in the gauge group with
the centralizer of the image of the holonomy representation of `A` at `x₀`. -/
def gaugeStabilizerEquivCentralizerRangeFlatHolonomy :
    gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) ≃*
      Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A)) :=
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2
  (hA.1.gaugeStabilizerEquivCentralizerRangeHolonomy hp hx₀).trans
    (MulEquiv.subgroupCongr (by rw [flatHolonomy_eq_holonomy hβ hx₀ A hp]))

/-- The identification of the stabilizer with the centralizer is evaluation at `x₀`. -/
@[simp]
theorem coe_gaugeStabilizerEquivCentralizerRangeFlatHolonomy_apply
    (u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) :
    (gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hx₀ A u : G) =
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ := by
  rw [gaugeStabilizerEquivCentralizerRangeFlatHolonomy, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply,
    IsConnectionForm.gaugeStabilizerEquivCentralizerRangeHolonomy_apply]

/-- The gauge transformation fixing the flat connection `A` attached to an element `g` of the
centralizer of the holonomy representation takes the value `g` at `x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizerRangeFlatHolonomy_symm_apply_apply
    (g : Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A))) :
    ((((gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hx₀ A).symm g :
      gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) :
        gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ = g := by
  rw [← coe_gaugeStabilizerEquivCentralizerRangeFlatHolonomy_apply hβ hx₀ A,
    MulEquiv.apply_symm_apply]

variable [Nontrivial EB] [PreconnectedSpace G] [T2Space B]

/-- **The residual stabilizer of a flat connection is that of its holonomy**: for a connected
structure group and a base of positive dimension, evaluation at `x₀` identifies `Stab(A) / I_P`,
where `I_P` is the ineffective kernel of the gauge action, with `C(ρ) / Z(G)`, where `C(ρ)` is the
centralizer of the image of the holonomy `ρ` of `A` at `x₀`. -/
def residualStabilizerEquiv :
    gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) ⧸
        (gaugeIneffectiveKernel G P IB IG).subgroupOf (gaugeStabilizer _) ≃*
      Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A)) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer (range (flatHolonomy hβ x₀ hx₀ A))) :=
  QuotientGroup.congr _ _ (gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hx₀ A) (by
    ext g
    obtain ⟨u, rfl⟩ := (gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hx₀ A).surjective g
    rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      coe_gaugeStabilizerEquivCentralizerRangeFlatHolonomy_apply]
    have hA := ((mem_flatConnectionForms_iff hβ).1 A.property).1
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · -- `u` fixes `A` and its translates, so `Ad (u x₀)⁻¹` is the identity and `u x₀` is central.
      have : T2Space G := IG.t2Space_of_lieGroup ∞
      have hc := (Lie.adjointContinuousLinearMap_eq_id_iff_mem_centralizer_connectedComponent_one
        _).1 <| ContinuousLinearMap.ext <|
          adjointContinuousLinearMap_inv_apply_eq_self_of_mpullback_gaugeMap_eq_self hA
            (u : gaugeGroup G P IB IG).property (fun a ha ↦ mem_gaugeIneffectiveKernel_iff.1 h _
              (hA.add_isAdTensorialForm (mem_adTensorialForms.1 ha))) x₀
      rw [PreconnectedSpace.connectedComponent_eq_univ, Subgroup.centralizer_univ] at hc
      exact inv_mem_iff.1 hc
    · -- The locally constant gauge function with value `u x₀` is in `I_P`, so it fixes `A`, and
      -- elements of the stabilizer of `A` are determined by their value at `x₀`.
      have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
      obtain ⟨v, hv, hlc, hvx⟩ := exists_mem_gaugeGroup_isLocallyConstant_apply_eq (IB := IB)
        (IG := IG) (P := P) (Subgroup.center_le_centralizer (componentStabilizer G x₀ : Set G) h)
      have hvK := mem_gaugeIneffectiveKernel_of_isLocallyConstant (u := ⟨v, hv⟩) hlc
      exact hA.eq_of_mem_gaugeStabilizer_of_apply_eq (gaugeIneffectiveKernel_le_gaugeStabilizer hA
        hvK) u.property hvx ▸ hvK)

/-- The class of `u` in the residual stabilizer corresponds to the class of `u(x₀)`. -/
@[simp]
theorem residualStabilizerEquiv_mk
    (u : gaugeStabilizer (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) :
    residualStabilizerEquiv hβ hx₀ A (QuotientGroup.mk u) =
      QuotientGroup.mk (gaugeStabilizerEquivCentralizerRangeFlatHolonomy hβ hx₀ A u) :=
  QuotientGroup.congr_mk _ _ _ _ _

end Flat

end TauCeti.PrincipalBundle
