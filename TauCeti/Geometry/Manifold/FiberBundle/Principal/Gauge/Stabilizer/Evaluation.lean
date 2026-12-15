/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# The stabilizer of a connection embeds in the structure group

Let `P → B` be a smooth principal `G`-bundle and `A` a connection form on `P`. Its stabilizer in
the gauge group (`TauCeti.PrincipalBundle.gaugeStabilizer A`) consists of the gauge functions
`u : P → G`, `u(x · g) = g⁻¹ u(x) g`, with `Φ_u^* A = A` for `Φ_u(x) = x · u(x)`. This file shows
that such a `u` is determined by its value at a single point of `P` when the base is connected.

**Parallel gauge functions.** Since `Φ_u^* A = Ad(u⁻¹) A + u^* θ`, a gauge function fixing `A` has
`θ(du v) = 0`, hence `du v = 0`, on every horizontal vector `v` (one with `A(v) = 0`). Conversely,
`Φ_u^* A` and `A` are both connection forms, so they always agree on vertical vectors, and if
`du` kills the horizontal vectors they agree on those as well. So the stabilizer of `A` is the
group of gauge functions whose derivative vanishes on the horizontal distribution
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeStabilizer_iff_forall_mfderiv_apply_eq_zero`).
Such a function is constant along every horizontal curve
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_of_mem_gaugeStabilizer_of_isHorizontalMap`),
in particular along the horizontal lift of a `C²` path: `u` is invariant under parallel transport
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_mem_gaugeStabilizer`).

**Based gauge transformations.** Over a preconnected base, every point `y` of `P` is the right
translate `y = z · g` of the parallel transport `z` of a fixed point `x₀` along a smooth path
from the base point of `x₀` to that of `y` (`TauCeti.exists_contMDiff_curve`). If `u` fixes `A`
then `u(z) = u(x₀)`, so `u(y) = g⁻¹ u(x₀) g`. Hence a gauge transformation fixing a connection
and a point, `u(x₀) = 1`, is the identity
(`TauCeti.PrincipalBundle.IsConnectionForm.eq_one_of_mem_gaugeStabilizer_of_apply_eq_one`), and
evaluation at `x₀`, a homomorphism from the stabilizer to `G`
(`TauCeti.PrincipalBundle.evalGaugeStabilizer`), is injective
(`TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`). This is the
statement that the based gauge group acts freely on connections, and it identifies the
stabilizer of `A` with a subgroup of `G`. No flatness or irreducibility of `A` and no compactness
of `G` or of the base is needed; as for the existence of horizontal lifts, `G` is modelled on a
complete space and has no boundary. For the trivial bundle whose gauge group is the group of units
of the smooth functions into a normed algebra, the same statement is
`TauCeti.eq_one_of_mgaugeAction_eq_self`, proved there by uniqueness for linear differential
equations; here the bundle may be nontrivial and `G` is an arbitrary Lie group.

## Main definitions

* `TauCeti.PrincipalBundle.evalGaugeStabilizer`: evaluation of the stabilizer of a connection
  form at a point of the total space, a homomorphism to the structure group.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeStabilizer_iff_forall_mfderiv_apply_eq_zero`: a
  gauge function fixes a connection form exactly when its derivative vanishes on horizontal
  vectors.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_horizontalLift_of_mem_gaugeStabilizer`: a gauge
  function fixing `A` is invariant under parallel transport.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_one_of_mem_gaugeStabilizer_of_apply_eq_one`: over a
  preconnected base, a gauge transformation fixing `A` and equal to `1` at one point is the
  identity.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_mem_gaugeStabilizer_of_apply_eq`,
  `TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`: over a preconnected
  base, elements of the stabilizer are determined by their value at one point.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 and §2 (the stabilizer of
  a connection and the based gauge group).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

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

/-! ### Evaluation at a point -/

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) in
/-- **Evaluation of the stabilizer of a form at a point** `x₀` of the total space, a homomorphism
to the structure group: the restriction of `TauCeti.PrincipalBundle.evalGauge x₀`. For a
connection form over a preconnected base it is injective
(`TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`). -/
def evalGaugeStabilizer (x₀ : ManifoldTotalSpace G P) : gaugeStabilizer A →* G :=
  (evalGauge G P IB IG x₀).comp (gaugeStabilizer A).subtype

/-- Evaluation of the stabilizer at `x₀` is the value of the gauge function at `x₀`. -/
@[simp]
theorem evalGaugeStabilizer_apply (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x₀ : ManifoldTotalSpace G P) (u : gaugeStabilizer A) :
    evalGaugeStabilizer A x₀ u = ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ :=
  evalGauge_apply x₀ (u : gaugeGroup G P IB IG)

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### Parallel gauge functions -/

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The adjoint action of any element of `G` vanishes on the value of a form at a horizontal
vector. The value lies in the model space `EG`, which is the Lie algebra by definition, and `Ad` is
linear on the Lie algebra; the zero is stated in `EG`, where the forms take their values. -/
private theorem adjointContinuousLinearMap_apply_eq_zero_of_mem_horizontalDistribution (g : G)
    {x : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) x}
    (hv : v ∈ horizontalDistribution A x) :
    (Lie.adjointContinuousLinearMap (I := IG) g (A.val x ![v]) : EG) = 0 := by
  rw [show A.val x ![v] = (0 : GroupLieAlgebra IG G) from mem_horizontalDistribution.mp hv]
  exact map_zero _

/-- **A gauge function fixing a connection form has zero derivative on horizontal vectors**: the
gauge transformation formula `Φ_u^* A = Ad(u⁻¹) A + u^* θ` reduces to `θ(du v) = 0` on a vector
`v` with `A(v) = 0`, and the Maurer–Cartan form is injective. -/
theorem mfderiv_apply_eq_zero_of_mem_gaugeStabilizer (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) IG (u : ManifoldTotalSpace G P → G) x v = 0 := by
  have h := hA.mpullback_gaugeMap_apply_sub_mpullback_apply
    (contMDiff_of_mem_gaugeGroup u.property) x v
  rw [mem_gaugeStabilizer_iff.mp hu,
    adjointContinuousLinearMap_apply_eq_zero_of_mem_horizontalDistribution _ hv,
    mem_horizontalDistribution.mp hv, zero_sub, SmoothForm.mpullback_apply_one] at h
  -- `h` reads `-θ(du v) = 0`, with the zero of the Lie algebra, which is the model space `EG`.
  exact leftMaurerCartanForm_apply_eq_zero_iff.mp (neg_eq_zero.mp h)

/-- **The stabilizer of a connection form is the group of horizontally constant gauge
functions**: a gauge function `u` fixes `A` exactly when its derivative vanishes on every
horizontal vector. Both `Φ_u^* A` and `A` are connection forms, so they agree on vertical vectors,
and on a horizontal vector `Φ_u^* A` takes the value `θ(du v)`. -/
theorem mem_gaugeStabilizer_iff_forall_mfderiv_apply_eq_zero (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer A ↔ ∀ (x : ManifoldTotalSpace G P),
      ∀ v ∈ horizontalDistribution A x,
        mfderiv (IB.prod IG) IG (u : ManifoldTotalSpace G P → G) x v = 0 := by
  refine ⟨fun hu x v hv ↦ hA.mfderiv_apply_eq_zero_of_mem_gaugeStabilizer hu hv, fun h ↦ ?_⟩
  have hus := contMDiff_of_mem_gaugeGroup u.property
  have hA' := hA.mpullback_gaugeMap u.property
  rw [mem_gaugeStabilizer_iff]
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  -- Split `v` into its horizontal part `w` and the fundamental vector field of `ξ = A(v)`.
  set ξ : GroupLieAlgebra IG G := A.val x ![v]
  set w := v - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) ξ x
  have hw : w ∈ horizontalDistribution A x :=
    mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x v)
  have hv : v = w + rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) ξ x :=
    (sub_add_cancel _ _).symm
  -- On the horizontal part `Φ_u^* A` takes the value `θ(du w) = 0`.
  have hhor : (SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
      (contMDiff_gaugeMap hus) A).val x ![w] = (0 : EG) := by
    have hgauge := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hus x w
    rwa [SmoothForm.mpullback_apply_one _ hus, leftMaurerCartanForm_apply_eq_zero_iff.2 (h x w hw),
      adjointContinuousLinearMap_apply_eq_zero_of_mem_horizontalDistribution _ hw,
      sub_zero] at hgauge
  -- On the vertical part the two connection forms agree.
  have hver := hA'.sub_apply_rightFundamentalVectorField_eq_zero hA x ξ
  rw [Submodule.coe_sub, Pi.sub_apply, _root_.sub_apply, sub_eq_zero] at hver
  have hadd (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
      (a b : TangentSpace (IB.prod IG) x) : φ.val x ![a + b] = φ.val x ![a] + φ.val x ![b] :=
    (φ.val x).toAlternatingMap.map_vecCons_add ![] a b
  rw [hv, hadd, hhor, hver, hA.apply_rightFundamentalVectorField, zero_add]

/-- **A gauge function fixing a connection form is constant along horizontal curves**: if
`c : N → P` is a differentiable map from a preconnected real manifold all of whose tangent
vectors are horizontal for `A`, then `u ∘ c` is constant. -/
theorem apply_eq_of_mem_gaugeStabilizer_of_isHorizontalMap (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A)
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J 1 N] [PreconnectedSpace N]
    {c : N → ManifoldTotalSpace G P} (hc : MDifferentiable J (IB.prod IG) c)
    (hch : IsHorizontalMap J (horizontalDistribution A) c) (y y' : N) :
    (u : ManifoldTotalSpace G P → G) (c y) = (u : ManifoldTotalSpace G P → G) (c y') := by
  have hud : MDifferentiable (IB.prod IG) IG (u : ManifoldTotalSpace G P → G) :=
    (contMDiff_of_mem_gaugeGroup u.property).mdifferentiable (by simp)
  refine (hud.comp hc).apply_eq_of_mfderiv_eq_zero (fun z ↦ ?_) y y'
  ext w
  rw [mfderiv_comp z (hud (c z)) (hc z), ContinuousLinearMap.comp_apply,
    zero_apply]
  exact hA.mfderiv_apply_eq_zero_of_mem_gaugeStabilizer hu (hch.range_mfderiv_le z ⟨w, rfl⟩)

end IsConnectionForm

/-! ### Invariance under parallel transport and based gauge transformations -/

variable [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **A gauge function fixing a connection form is invariant under parallel transport**: its
value at the horizontal lift through `p₀` of a `C²` path is its value at `p₀`. -/
theorem apply_horizontalLift_of_mem_gaugeStabilizer (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ} {p₀ : ManifoldTotalSpace G P}
    (hp₀ : proj G P p₀ = γ s) (t : ℝ) :
    (u : ManifoldTotalSpace G P → G) (horizontalLift A γ s p₀ t) =
      (u : ManifoldTotalSpace G P → G) p₀ := by
  have h := hA.apply_eq_of_mem_gaugeStabilizer_of_isHorizontalMap hu
    (hA.mdifferentiable_horizontalLift hγ hp₀) (hA.isHorizontalMap_horizontalLift hγ hp₀) t s
  rwa [hA.horizontalLift_self hγ hp₀] at h

/-- **A based gauge transformation fixing a connection is the identity.** Over a preconnected
base, a gauge function which fixes the connection form `A` and takes the value `1` at one point of
the total space is the identity: the based gauge group acts freely on connections. -/
theorem eq_one_of_mem_gaugeStabilizer_of_apply_eq_one [PreconnectedSpace B]
    (hA : IsConnectionForm A) {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A)
    {x₀ : ManifoldTotalSpace G P} (h : (u : ManifoldTotalSpace G P → G) x₀ = 1) : u = 1 := by
  refine Subtype.ext (funext fun y ↦ ?_)
  -- Transport `x₀` along a smooth path to the fibre of `y`, and compare in that fibre.
  obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := exists_contMDiff_curve (I := IB) (n := 2) (proj G P x₀) (proj G P y)
  have hp₀ : proj G P x₀ = γ 0 := (hγ₀ 0 le_rfl).symm
  obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (x := horizontalLift A γ 0 x₀ 1) (y := y)
    (by rw [hA.proj_horizontalLift hγ hp₀, hγ₁ 1 le_rfl])
  rw [← hg, apply_op_smul_of_mem_gaugeGroup u.property,
    hA.apply_horizontalLift_of_mem_gaugeStabilizer hu hγ hp₀, h]
  simp

/-- **Elements of the stabilizer of a connection form are determined by one value**, over a
preconnected base. -/
theorem eq_of_mem_gaugeStabilizer_of_apply_eq [PreconnectedSpace B] (hA : IsConnectionForm A)
    {u v : gaugeGroup G P IB IG} (hu : u ∈ gaugeStabilizer A) (hv : v ∈ gaugeStabilizer A)
    {x₀ : ManifoldTotalSpace G P}
    (h : (u : ManifoldTotalSpace G P → G) x₀ = (v : ManifoldTotalSpace G P → G) x₀) : u = v := by
  refine (inv_mul_eq_one.mp (hA.eq_one_of_mem_gaugeStabilizer_of_apply_eq_one
    (mul_mem (inv_mem hv) hu) (x₀ := x₀) ?_)).symm
  simp [h]

/-- **Evaluation at a point is injective on the stabilizer of a connection form**, over a
preconnected base: the stabilizer is isomorphic to a subgroup of the structure group. -/
theorem evalGaugeStabilizer_injective [PreconnectedSpace B] (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) : Injective (evalGaugeStabilizer A x₀) := fun u v h ↦
  Subtype.ext (hA.eq_of_mem_gaugeStabilizer_of_apply_eq u.property v.property (by simpa using h))

end IsConnectionForm

end TauCeti.PrincipalBundle
