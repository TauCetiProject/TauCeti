/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
public import TauCeti.Topology.FiberBundle.Principal.Equiv
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Topology.Algebra.ConstMulAction.ComponentStabilizer
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The gauge group of a principal bundle

Let `P → B` be a smooth principal `G`-bundle, with charted total space
`TauCeti.ManifoldTotalSpace G P` on which `G` acts on the right, `x ↦ x · g`. Its **gauge group**
(`TauCeti.PrincipalBundle.gaugeGroup`) is the group of smooth maps `u : P → G` which are
equivariant for the conjugation action,

`u (x · g) = g⁻¹ u(x) g`,

under pointwise multiplication. A gauge function `u` acts on the total space by
`Φ_u (x) = x · u(x)` (`TauCeti.PrincipalBundle.gaugeMap`). This map covers the identity of the base
(`TauCeti.PrincipalBundle.proj_gaugeMap`), commutes with the right action
(`TauCeti.PrincipalBundle.gaugeMap_op_smul`), and turns products into composites,
`Φ_u ∘ Φ_v = Φ_{u v}` (`TauCeti.PrincipalBundle.gaugeMap_comp_gaugeMap`): indeed
`Φ_u (x · v(x)) = x · v(x) · v(x)⁻¹ u(x) v(x) = x · u(x) v(x)`. So `Φ_u` is a diffeomorphism with
inverse `Φ_{u⁻¹}` (`TauCeti.PrincipalBundle.gaugeDiffeomorph`). Conversely every smooth fibrewise
equivariant map of `P` to itself is `Φ_u` for the gauge function `u(x) = x⁻¹ f(x)`, the division of
`f(x)` by `x` (`TauCeti.PrincipalBundle.gaugeOfEquivariant`), and `u` is determined by `Φ_u`
(`TauCeti.PrincipalBundle.gaugeMap_injective`): gauge functions are the automorphisms of the
principal bundle covering the identity. Fibre by fibre, `Φ_u` is the equivalence of principal
bundles `p ↦ p · u(p)` (`TauCeti.PrincipalBundle.gaugeEquiv`), and `u ↦ Φ_u` turns products into
composites and inverses into inverse equivalences; through this equivalence the gauge group acts on
every associated bundle. A smooth map from the base to the centre of `G`, composed
with the projection, is a gauge function (`TauCeti.PrincipalBundle.comp_proj_mem_gaugeGroup`); for
the circle these are the gauge transformations `u : B → U(1)` of a Hermitian line bundle. The
exponential `x ↦ exp(ξ(x))` of a tensorial zero-form `ξ`, a section of the adjoint bundle, is a
gauge function (`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`).

**The based gauge group.** Evaluation at a point `x₀` of the total space is a homomorphism
`TauCeti.PrincipalBundle.evalGauge x₀` from the gauge group to `G`. Its kernel is the based gauge
group `TauCeti.PrincipalBundle.basedGaugeGroup x₀` of the gauge functions with `u(x₀) = 1`, a
normal subgroup. Since `u(x₀ · g) = g⁻¹ u(x₀) g`, it only depends on the fibre of `x₀`
(`TauCeti.PrincipalBundle.basedGaugeGroup_op_smul`), and evaluation identifies the quotient by it
with the image of `evalGauge x₀` (`TauCeti.PrincipalBundle.quotientBasedGaugeGroupEquivRange`).

**Action on connections.** Since `Φ_u` is equivariant, the pullback `Φ_u^* A` of a connection form
is a connection form (`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap`). The
derivative of `Φ_u` at `x` in the direction `v` is that of the action `(y, h) ↦ y · h` at
`(x, u x)` in the direction `(v, du_x v)`
(`TauCeti.PrincipalBundle.mfderiv_gaugeMap_eq_mfderiv_op_smul`), which is the right translate by
`u(x)` plus the fundamental vector field of the left Maurer–Cartan form `θ (du)`
(`TauCeti.PrincipalBundle.mfderiv_gaugeMap_apply`), so

`Φ_u^* A = Ad(u⁻¹) A + u^* θ`

(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_apply_sub_mpullback_apply`); for a
matrix group `u^* θ` is `u⁻¹ du`. For a commutative group this reads `Φ_u^* A = A + u^* θ`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_of_isMulCommutative`). Since
`Φ_u ∘ Φ_v = Φ_{u v}`, pullback is a right action of the gauge group,
`Φ_{u v}^* A = Φ_v^* (Φ_u^* A)` (`TauCeti.PrincipalBundle.mpullback_gaugeMap_mul`). The curvature
transforms by the adjoint action, `F_{Φ_u^* A} = Ad(u⁻¹) F_A`
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_apply`): the vertical
part of the derivative of `Φ_u` is killed by the horizontality of the curvature, and right
translation by `u(x)` acts by `Ad(u(x)⁻¹)` by equivariance. For a commutative group the curvature
is gauge invariant
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_of_isMulCommutative`),
and so it is for every gauge transformation with central values
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_of_forall_mem_center`).

**Action on tensorial forms.** The pullback `Φ_u^* η` of a tensorial form of type `Ad` is
tensorial (`TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_gaugeMap`): `Φ_u` covers the
identity of `B`, so it maps vertical vectors to vertical vectors, and it commutes with the right
action. At each point it is the adjoint action, `(Φ_u^* η)_x = Ad(u(x)⁻¹) η_x`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_gaugeMap_apply`). This gives the linear
map `TauCeti.PrincipalBundle.gaugePullback u`, again a right action, and a linear automorphism
`TauCeti.PrincipalBundle.gaugePullbackEquiv u` with inverse the pullback by `u⁻¹`. Since
`π ∘ Φ_u = π`, it commutes with products by forms on the base,
`Φ_u^* ((π^* c) ξ) = (π^* c) Φ_u^* ξ` (`TauCeti.PrincipalBundle.gaugePullback_baseFormSMul`).

This is the pullback action, a right action. Applied to `u⁻¹`, these formulas describe the left
action `u · A = (Φ_{u⁻¹})^* A = Ad(u) A + (u⁻¹)^* θ`, which for a matrix group is
`Ad(u) A - (du) u⁻¹`, with curvature `Ad(u) F_A`.

**Stabilizers.** A constant gauge function `c` in the centre of `G` fixes every connection form,
`Φ_c^* A = A`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_const_eq_self_of_mem_center`):
`Ad(c⁻¹)` is the identity and `c^* θ = 0`. More generally, a locally constant gauge function `u`
takes at each point `x` its values in the centralizer of the component stabilizer of `x`
(`TauCeti.PrincipalBundle.apply_mem_centralizer_componentStabilizer_of_isLocallyConstant`), hence
in the centralizer `C_G(G⁰)` of the identity component
(`TauCeti.PrincipalBundle.apply_mem_centralizer_connectedComponent_one_of_isLocallyConstant`), on
which the adjoint action is trivial, so it fixes every connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_of_isLocallyConstant`).
Conversely, if `Ad(u(x))` is the identity at every point, then `Φ_u^* A = A + u^* θ`, so
`Φ_u^* A = A` exactly when `u` is locally constant
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_isLocallyConstant`).
Over a preconnected base, a locally constant gauge function is determined by its value at one point
(`TauCeti.PrincipalBundle.eq_of_isLocallyConstant_of_apply_eq`). For a commutative group,
`Φ_u^* A = A + u^* θ`, and `u^* θ` vanishes exactly when `u` is locally constant
(`TauCeti.mpullback_leftMaurerCartanForm_eq_zero_iff`), so the gauge functions fixing a connection
are the locally constant ones
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff`). Such a gauge function
has central values, so it is constant along the fibres
(`TauCeti.PrincipalBundle.apply_op_smul_of_mem_gaugeGroup_of_isMulCommutative`), and over a
preconnected base it is constant
(`TauCeti.PrincipalBundle.exists_eq_const_of_mem_gaugeGroup_of_isLocallyConstant`). Hence the
stabilizer of every connection is the group of constant gauge functions, a copy of `G`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_exists_eq_const`), and
the based gauge functions, those equal to `1` at a point, act freely on connections
(`TauCeti.PrincipalBundle.IsConnectionForm.eq_one_of_mpullback_gaugeMap_eq_self`). For the circle
this is the stabilizer of the connection of a reducible Seiberg–Witten configuration `(A, 0)`.

## Main definitions

* `TauCeti.PrincipalBundle.gaugeGroup`: the gauge group, as a subgroup of the maps `P → G`.
* `TauCeti.PrincipalBundle.gaugeMap`: the map `x ↦ x · u(x)` of the total space.
* `TauCeti.PrincipalBundle.evalGauge x₀`: evaluation of gauge functions at `x₀`, a homomorphism to
  `G`.
* `TauCeti.PrincipalBundle.basedGaugeGroup x₀`: the based gauge group, its kernel.
* `TauCeti.PrincipalBundle.quotientBasedGaugeGroupEquivRange`: the quotient by the based gauge
  group is the image of evaluation at `x₀`.
* `TauCeti.PrincipalBundle.gaugeDiffeomorph`: the diffeomorphism `Φ_u` of a gauge function.
* `TauCeti.PrincipalBundle.gaugeDiffeomorphHom`: `u ↦ Φ_u` as a homomorphism to the
  diffeomorphism group of the total space.
* `TauCeti.PrincipalBundle.gaugeEquiv`: `Φ_u` as an equivalence of principal bundles.
* `TauCeti.PrincipalBundle.gaugeOfEquivariant`: the gauge function of an equivariant
  fibrewise map.
* `TauCeti.PrincipalBundle.gaugePullback u`: the pullback of tensorial forms of type `Ad` along
  `Φ_u`, a linear map.
* `TauCeti.PrincipalBundle.gaugePullbackEquiv u`: the same pullback as a linear automorphism.

## Main results

* `TauCeti.PrincipalBundle.gaugeMap_comp_gaugeMap`: `Φ_u ∘ Φ_v = Φ_{u v}`.
* `TauCeti.PrincipalBundle.mfderiv_proj_mfderiv_gaugeMap`: `dπ (dΦ_u v) = dπ v`.
* `TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`: exponentials of tensorial zero-forms
  are gauge functions.
* `TauCeti.PrincipalBundle.basedGaugeGroup_op_smul`: the based gauge group only depends on the
  fibre of the base point.
* `TauCeti.PrincipalBundle.gaugeMap_gaugeOfEquivariant`, `gaugeMap_injective`: gauge functions
  correspond to the equivariant automorphisms covering the identity.
* `TauCeti.PrincipalBundle.exists_gaugeMap_eq`: a smooth equivariant self-map of the total space
  covering the identity of the base is the map of a gauge function.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap`: the gauge group acts on
  connection forms.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_apply_sub_mpullback_apply`:
  `Φ_u^* A = Ad(u⁻¹) A + u^* θ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_apply`:
  `F_{Φ_u^* A} = Ad(u⁻¹) F_A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_of_forall_mem_center`:
  `F_{Φ_u^* A} = F_A` when `u` takes central values.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_gaugeMap`: gauge transformations pull
  tensorial forms of type `Ad` back to tensorial forms.
* `TauCeti.PrincipalBundle.mpullback_gaugeMap_one`, `TauCeti.PrincipalBundle.mpullback_gaugeMap_mul`
  and `TauCeti.PrincipalBundle.mpullback_gaugeMap_inv_mpullback_gaugeMap`: pullback of forms is a
  right action of the gauge group.
* `TauCeti.PrincipalBundle.gaugePullback_one`, `TauCeti.PrincipalBundle.gaugePullback_mul`: the
  pullback of tensorial forms is a right action of the gauge group.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_const_eq_self_of_mem_center`:
  constant central gauge functions fix every connection form.
* `TauCeti.PrincipalBundle.apply_mem_centralizer_componentStabilizer_of_isLocallyConstant`: a
  locally constant gauge function takes values in the centralizer of the component stabilizer.
* `TauCeti.PrincipalBundle.apply_mem_centralizer_connectedComponent_one_of_isLocallyConstant` and
  `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_of_isLocallyConstant`:
  locally constant gauge functions take values in `C_G(G⁰)` and fix every connection form.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_isLocallyConstant`:
  a gauge function acting trivially on the Lie algebra fixes a connection form exactly when it is
  locally constant.
* `TauCeti.PrincipalBundle.eq_of_isLocallyConstant_of_apply_eq`: over a preconnected base, a
  locally constant gauge function is determined by its value at one point.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_exists_eq_const`: for
  a commutative group over a preconnected base, the stabilizer of a connection form is the group of
  constant gauge functions.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_one_of_mpullback_gaugeMap_eq_self`: the based gauge
  functions act freely on connection forms.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 (the gauge group as equivariant maps into the structure group).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections and curvature).
* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981, §3.2.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-! ### The action on the total space -/

section GaugeMap

/-- The map `x ↦ x · u(x)` of the total space defined by a map `u` into the structure group. For a
gauge function `u` (`TauCeti.PrincipalBundle.gaugeGroup`) this is the automorphism `Φ_u` of the
principal bundle. -/
def gaugeMap (u : ManifoldTotalSpace G P → G) (x : ManifoldTotalSpace G P) :
    ManifoldTotalSpace G P :=
  op (u x) • x

/-- The map of `u` sends `x` to `x · u(x)`. -/
@[simp]
theorem gaugeMap_apply (u : ManifoldTotalSpace G P → G) (x : ManifoldTotalSpace G P) :
    gaugeMap u x = op (u x) • x :=
  (rfl)

/-- The map of `u` as the function `x ↦ x · u(x)`. -/
theorem gaugeMap_def (u : ManifoldTotalSpace G P → G) : gaugeMap u = fun x ↦ op (u x) • x :=
  (rfl)

/-- The map `x ↦ x · u(x)` covers the identity of the base. -/
theorem proj_gaugeMap (u : ManifoldTotalSpace G P → G) (x : ManifoldTotalSpace G P) :
    ManifoldTotalSpace.proj G P (gaugeMap u x) = ManifoldTotalSpace.proj G P x :=
  ManifoldTotalSpace.proj_smul _ x

/-- The constant map `1` gives the identity of the total space. -/
@[simp]
theorem gaugeMap_one : gaugeMap (1 : ManifoldTotalSpace G P → G) = id := by
  funext x
  simp

/-- The map `x ↦ x · u(x)` of a map `u` equivariant for the conjugation action commutes with the
right action of `G`. -/
theorem gaugeMap_op_smul {u : ManifoldTotalSpace G P → G}
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g) (g : G)
    (x : ManifoldTotalSpace G P) :
    gaugeMap u (op g • x) = op g • gaugeMap u x := by
  simp only [gaugeMap_apply, hu, smul_smul, ← op_mul]
  group

/-- **Composition of gauge transformations**: `Φ_u ∘ Φ_v = Φ_{u v}` for `u` equivariant for the
conjugation action. -/
theorem gaugeMap_comp_gaugeMap {u : ManifoldTotalSpace G P → G}
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g)
    (v : ManifoldTotalSpace G P → G) :
    gaugeMap u ∘ gaugeMap v = gaugeMap (u * v) := by
  funext x
  simp only [comp_apply, gaugeMap_apply, hu, smul_smul, ← op_mul, Pi.mul_apply]
  group

/-- The fibrewise form of `x ↦ x · u(x)`: on the fibre over `b`, `p ↦ p · u(p)`. -/
private def gaugeFiberMap (u : ManifoldTotalSpace G P → G) (b : B) (p : P b) : P b :=
  op (u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) • p

private theorem homeomorph_gaugeFiberMap (u : ManifoldTotalSpace G P → G) (b : B) (p : P b) :
    ManifoldTotalSpace.homeomorph G P ⟨b, gaugeFiberMap u b p⟩ =
      gaugeMap u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) := by
  rw [gaugeMap_apply, ManifoldTotalSpace.smul_homeomorph]
  rfl

private theorem gaugeFiberMap_gaugeFiberMap {u : ManifoldTotalSpace G P → G}
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g)
    (v : ManifoldTotalSpace G P → G) (b : B) (p : P b) :
    gaugeFiberMap u b (gaugeFiberMap v b p) = gaugeFiberMap (u * v) b p := by
  have h := congrFun (gaugeMap_comp_gaugeMap hu v) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)
  rw [comp_apply, ← homeomorph_gaugeFiberMap, ← homeomorph_gaugeFiberMap,
    ← homeomorph_gaugeFiberMap] at h
  exact TotalSpace.mk_injective b ((ManifoldTotalSpace.homeomorph G P).injective h)

end GaugeMap

variable [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]

/-- The map `u ↦ Φ_u` is injective: the action of `G` on the fibres is free. -/
theorem gaugeMap_injective [PrincipalBundle G P] :
    Injective (gaugeMap : (ManifoldTotalSpace G P → G) → _) := by
  intro u v h
  funext x
  have h' := congrFun h x
  rwa [gaugeMap_apply, gaugeMap_apply, op_smul_eq_op_smul_iff] at h'

/-- The map `Φ_u : x ↦ x · u(x)` covers the identity of the base also on tangent vectors:
`dπ (dΦ_u v) = dπ v`. -/
theorem mfderiv_proj_mfderiv_gaugeMap {u : ManifoldTotalSpace G P → G} {x : ManifoldTotalSpace G P}
    (hu : MDifferentiableAt (IB.prod IG) (IB.prod IG) (gaugeMap u) x)
    (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) (gaugeMap u x)
        (mfderiv (IB.prod IG) (IB.prod IG) (gaugeMap u) x v) =
      mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) x v := by
  -- `Φ_u` is the fibrewise map `p ↦ p · u(p)`.
  have h : ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) (gaugeFiberMap u) = gaugeMap u := by
    funext y
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
    rw [ManifoldTotalSpace.fiberwiseMap_homeomorph, homeomorph_gaugeFiberMap]
  rw [← h] at hu ⊢
  exact ManifoldTotalSpace.mfderiv_proj_mfderiv_fiberwiseMap hu v

/-! ### The gauge group -/

section GaugeGroup

variable [LieGroup IG ∞ G]

variable (G P IB IG) in
/-- The **gauge group** of a smooth principal `G`-bundle `P`: the smooth maps `u` from the total
space to `G` which are equivariant for the conjugation action, `u (x · g) = g⁻¹ u(x) g`, with
pointwise multiplication. Each acts on the total space by `x ↦ x · u(x)`
(`TauCeti.PrincipalBundle.gaugeMap`). -/
def gaugeGroup : Subgroup (ManifoldTotalSpace G P → G) where
  carrier := {u | ContMDiff (IB.prod IG) IG ∞ u ∧
    ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g}
  mul_mem' {u v} hu hv := ⟨hu.1.mul hv.1, fun g x ↦ by
    simp only [Pi.mul_apply, hu.2, hv.2]
    group⟩
  one_mem' := ⟨contMDiff_const, fun g x ↦ by simp⟩
  inv_mem' {u} hu := ⟨hu.1.inv, fun g x ↦ by
    simp only [Pi.inv_apply, hu.2]
    group⟩

/-- Membership in the gauge group: smoothness and equivariance for the conjugation action. -/
theorem mem_gaugeGroup_iff {u : ManifoldTotalSpace G P → G} :
    u ∈ gaugeGroup G P IB IG ↔ ContMDiff (IB.prod IG) IG ∞ u ∧
      ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g :=
  Iff.rfl

/-- A gauge function is smooth. -/
theorem contMDiff_of_mem_gaugeGroup {u : ManifoldTotalSpace G P → G}
    (hu : u ∈ gaugeGroup G P IB IG) : ContMDiff (IB.prod IG) IG ∞ u :=
  hu.1

/-- A gauge function is equivariant for the conjugation action, `u (x · g) = g⁻¹ u(x) g`. -/
theorem apply_op_smul_of_mem_gaugeGroup {u : ManifoldTotalSpace G P → G}
    (hu : u ∈ gaugeGroup G P IB IG) (g : G) (x : ManifoldTotalSpace G P) :
    u (op g • x) = g⁻¹ * u x * g :=
  hu.2 g x

/-- A gauge function of a commutative structure group is constant along the fibres:
`u (x · g) = g⁻¹ u(x) g = u(x)`. -/
theorem apply_op_smul_of_mem_gaugeGroup_of_isMulCommutative [IsMulCommutative G]
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) (g : G)
    (x : ManifoldTotalSpace G P) : u (op g • x) = u x := by
  rw [apply_op_smul_of_mem_gaugeGroup hu, mul_comm' g⁻¹ (u x), inv_mul_cancel_right]

/-- **Gauge functions from central functions on the base.** A smooth map from the base to the
centre of `G`, composed with the projection, is a gauge function. -/
theorem comp_proj_mem_gaugeGroup {f : B → G} (hf : ContMDiff IB IG ∞ f)
    (hc : ∀ b, f b ∈ Subgroup.center G) :
    f ∘ ManifoldTotalSpace.proj G P ∈ gaugeGroup G P IB IG := by
  refine ⟨hf.comp (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG), fun g x ↦ ?_⟩
  simp only [comp_apply, ManifoldTotalSpace.proj_smul]
  rw [mul_assoc, ← (Subgroup.mem_center_iff.mp (hc _) g), inv_mul_cancel_left]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EG]
  [IG.Boundaryless] [T2Space G] in
/-- **Exponentials of sections of the adjoint bundle are gauge functions**: for a tensorial
zero-form `ξ`, an equivariant map `ξ : P → 𝔤`, `ξ(x · g) = Ad(g⁻¹) ξ(x)`, the map
`x ↦ exp(ξ(x))` is a gauge function, since `exp(Ad(g⁻¹) X) = g⁻¹ exp(X) g`. Applied to the
tensorial forms `t • ξ` (`TauCeti.PrincipalBundle.IsAdTensorialForm.smul`), the maps
`x ↦ exp(t ξ(x))` are gauge functions. -/
theorem mulInvariantExp_mem_gaugeGroup
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ) :
    (fun x ↦ mulInvariantExp (I := IG) (G := G) (ξ.val x 0 : GroupLieAlgebra IG G)) ∈
      gaugeGroup G P IB IG := by
  refine mem_gaugeGroup_iff.2 ⟨ξ.contMDiff_apply_zero.mulInvariantExp, fun g x ↦ ?_⟩
  have h := hξ.apply_op_smul_zero g x
  -- `exp(Ad(g⁻¹) X) = g⁻¹ exp(X) g`, stated in the Lie algebra rather than in the fibres of the
  -- trivial bundle where the values of `ξ` live.
  have key : ∀ X Y : GroupLieAlgebra IG G, Y = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X →
      mulInvariantExp (I := IG) (G := G) Y = g⁻¹ * mulInvariantExp X * g := by
    rintro X _ rfl
    rw [← Lie.tangentAd_apply, ← Lie.conj_mulInvariantExp, inv_inv]
  exact key _ _ h

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EG]
  [IG.Boundaryless] [T2Space G] in
/-- The exponential of the zero section of the adjoint bundle is the unit of the gauge group. -/
theorem mk_mulInvariantExp_eq_one_of_eq_zero
    {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ)
    (h0 : ξ = 0) : (⟨_, mulInvariantExp_mem_gaugeGroup hξ⟩ : gaugeGroup G P IB IG) = 1 := by
  have := FiniteDimensional.completeSpace ℝ EG
  subst h0
  refine Subtype.ext (funext fun y ↦ ?_)
  rw [OneMemClass.coe_one, Pi.one_apply]
  -- The values of the form are read in the Lie algebra, as in
  -- `TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`.
  exact (congrArg (mulInvariantExp (I := IG) (G := G))
    (SmoothBundleForm.val_zero_apply y 0)).trans mulInvariantExp_zero

/-! ### The based gauge group -/

variable (G P IB IG) in
/-- **Evaluation of gauge functions at a point** `x₀` of the total space, a homomorphism to the
structure group, as multiplication of gauge functions is pointwise. -/
def evalGauge (x₀ : ManifoldTotalSpace G P) : gaugeGroup G P IB IG →* G :=
  (Pi.evalMonoidHom (fun _ ↦ G) x₀).comp (gaugeGroup G P IB IG).subtype

@[simp]
theorem evalGauge_apply (x₀ : ManifoldTotalSpace G P) (u : gaugeGroup G P IB IG) :
    evalGauge G P IB IG x₀ u = (u : ManifoldTotalSpace G P → G) x₀ :=
  (rfl)

variable (IB IG) in
/-- The **based gauge group** at `x₀`: the gauge functions with `u(x₀) = 1`, the kernel of
evaluation at `x₀`. It acts on the total space by gauge transformations fixing `x₀`, and it only
depends on the fibre of `x₀` (`TauCeti.PrincipalBundle.basedGaugeGroup_op_smul`). -/
def basedGaugeGroup (x₀ : ManifoldTotalSpace G P) : Subgroup (gaugeGroup G P IB IG) :=
  (evalGauge G P IB IG x₀).ker

@[simp]
theorem mem_basedGaugeGroup_iff {x₀ : ManifoldTotalSpace G P} {u : gaugeGroup G P IB IG} :
    u ∈ basedGaugeGroup IB IG x₀ ↔ (u : ManifoldTotalSpace G P → G) x₀ = 1 :=
  MonoidHom.mem_ker

/-- The based gauge group is normal, as the kernel of evaluation. -/
instance basedGaugeGroup_normal (x₀ : ManifoldTotalSpace G P) :
    (basedGaugeGroup IB IG x₀).Normal :=
  MonoidHom.normal_ker _

/-- **The based gauge group only depends on the fibre**: a gauge function is `1` at `x₀ · g`
exactly when it is `1` at `x₀`, since `u(x₀ · g) = g⁻¹ u(x₀) g`. -/
theorem basedGaugeGroup_op_smul (g : G) (x₀ : ManifoldTotalSpace G P) :
    basedGaugeGroup IB IG (op g • x₀) = basedGaugeGroup IB IG x₀ := by
  ext u
  simp [apply_op_smul_of_mem_gaugeGroup u.property, mul_assoc, inv_mul_eq_one]

variable (IB IG) in
/-- **The residual group of the framed moduli space**: evaluation at `x₀` identifies the quotient
of the gauge group by the based gauge group with the subgroup of `G` of the values of gauge
functions at `x₀`. -/
def quotientBasedGaugeGroupEquivRange (x₀ : ManifoldTotalSpace G P) :
    gaugeGroup G P IB IG ⧸ basedGaugeGroup IB IG x₀ ≃* (evalGauge G P IB IG x₀).range :=
  QuotientGroup.quotientKerEquivRange _

@[simp]
theorem quotientBasedGaugeGroupEquivRange_mk (x₀ : ManifoldTotalSpace G P)
    (u : gaugeGroup G P IB IG) :
    (quotientBasedGaugeGroupEquivRange IB IG x₀ u : G) = (u : ManifoldTotalSpace G P → G) x₀ :=
  (rfl)

end GaugeGroup

/-! ### Gauge transformations as automorphisms -/

section Automorphism

variable [PrincipalBundle G P]

/-- The map `x ↦ x · u(x)` of a `C^n` map `u` into the structure group is `C^n`. -/
theorem contMDiff_gaugeMap {n : ℕ∞ω} [ContMDiffMul IG n G] {u : ManifoldTotalSpace G P → G}
    (hu : ContMDiff (IB.prod IG) IG n u) :
    ContMDiff (IB.prod IG) (IB.prod IG) n (gaugeMap u) :=
  contMDiff_op_smul.comp (contMDiff_id.prodMk hu)

variable [LieGroup IG ∞ G]

/-- The **automorphism of a gauge transformation** `u`: the diffeomorphism `Φ_u : x ↦ x · u(x)` of
the total space, with inverse `Φ_{u⁻¹}`. -/
def gaugeDiffeomorph (u : gaugeGroup G P IB IG) :
    ManifoldTotalSpace G P ≃ₘ^∞⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P where
  toFun := gaugeMap u
  invFun := gaugeMap ↑u⁻¹
  left_inv x := by
    simpa using
      congrFun (gaugeMap_comp_gaugeMap (apply_op_smul_of_mem_gaugeGroup u⁻¹.property) u) x
  right_inv x := by
    simpa using
      congrFun (gaugeMap_comp_gaugeMap (apply_op_smul_of_mem_gaugeGroup u.property) ↑u⁻¹) x
  contMDiff_toFun := contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)
  contMDiff_invFun := contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)

@[simp]
theorem coe_gaugeDiffeomorph (u : gaugeGroup G P IB IG) : ⇑(gaugeDiffeomorph u) = gaugeMap u :=
  (rfl)

/-- The inverse of the automorphism of `u` is the automorphism of `u⁻¹`. -/
@[simp]
theorem gaugeDiffeomorph_symm (u : gaugeGroup G P IB IG) :
    (gaugeDiffeomorph u).symm = gaugeDiffeomorph u⁻¹ :=
  -- Both are `x ↦ x · u⁻¹(x)` by construction.
  Diffeomorph.ext fun _ ↦ rfl

/-- `Φ_{u⁻¹}` is a left inverse of `Φ_u`: `Φ_{u⁻¹}(Φ_u x) = x`. -/
theorem gaugeMap_inv_gaugeMap (u : gaugeGroup G P IB IG) (x : ManifoldTotalSpace G P) :
    gaugeMap (u : ManifoldTotalSpace G P → G)⁻¹ (gaugeMap u x) = x := by
  have h := (gaugeDiffeomorph u).symm_apply_apply x
  rwa [gaugeDiffeomorph_symm, coe_gaugeDiffeomorph, coe_gaugeDiffeomorph,
    InvMemClass.coe_inv] at h

/-- `Φ_{u⁻¹}` is a right inverse of `Φ_u`: `Φ_u(Φ_{u⁻¹} x) = x`. -/
theorem gaugeMap_gaugeMap_inv (u : gaugeGroup G P IB IG) (x : ManifoldTotalSpace G P) :
    gaugeMap u (gaugeMap (u : ManifoldTotalSpace G P → G)⁻¹ x) = x := by
  have h := (gaugeDiffeomorph u).apply_symm_apply x
  rwa [gaugeDiffeomorph_symm, coe_gaugeDiffeomorph, coe_gaugeDiffeomorph,
    InvMemClass.coe_inv] at h

@[simp]
theorem gaugeDiffeomorph_one :
    gaugeDiffeomorph (1 : gaugeGroup G P IB IG) = Diffeomorph.refl _ _ _ :=
  Diffeomorph.ext fun x ↦ by simp

/-- The automorphism of a product of gauge transformations is the composite of their
automorphisms, `Φ_{u v} = Φ_u ∘ Φ_v`. -/
@[simp]
theorem gaugeDiffeomorph_mul (u v : gaugeGroup G P IB IG) :
    gaugeDiffeomorph (u * v) = (gaugeDiffeomorph v).trans (gaugeDiffeomorph u) :=
  Diffeomorph.ext fun x ↦
    (congrFun (gaugeMap_comp_gaugeMap (apply_op_smul_of_mem_gaugeGroup u.property) v) x).symm

variable (G P IB IG) in
/-- The automorphisms of gauge transformations as a **homomorphism from the gauge group to the
diffeomorphism group** of the total space, `u ↦ Φ_u`. -/
def gaugeDiffeomorphHom : gaugeGroup G P IB IG →*
    (ManifoldTotalSpace G P ≃ₘ^∞⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P) where
  toFun := gaugeDiffeomorph
  map_one' := by rw [gaugeDiffeomorph_one, Diffeomorph.one_def]
  map_mul' u v := by rw [gaugeDiffeomorph_mul, Diffeomorph.mul_def]

@[simp]
theorem gaugeDiffeomorphHom_apply (u : gaugeGroup G P IB IG) :
    gaugeDiffeomorphHom G P IB IG u = gaugeDiffeomorph u :=
  (rfl)

private theorem continuous_gaugeFiberMap {u : ManifoldTotalSpace G P → G}
    (hu : ContMDiff (IB.prod IG) IG ∞ u) :
    Continuous fun q : TotalSpace G P ↦
      (⟨q.proj, gaugeFiberMap u q.proj q.snd⟩ : TotalSpace G P) := by
  have h : (fun q : TotalSpace G P ↦ (⟨q.proj, gaugeFiberMap u q.proj q.snd⟩ : TotalSpace G P)) =
      (ManifoldTotalSpace.homeomorph G P).symm ∘ gaugeMap u ∘
        ManifoldTotalSpace.homeomorph G P := by
    funext q
    rw [comp_apply, comp_apply, ← homeomorph_gaugeFiberMap, Homeomorph.symm_apply_apply]
  rw [h]
  exact (ManifoldTotalSpace.homeomorph G P).symm.continuous.comp
    ((contMDiff_gaugeMap hu).continuous.comp (ManifoldTotalSpace.homeomorph G P).continuous)

/-- The **equivalence of principal bundles of a gauge transformation** `u`: on the fibre over `b`,
the bijection `p ↦ p · u(p)`, with inverse `p ↦ p · u⁻¹(p)`. On the charted total space it is the
automorphism `Φ_u` (`TauCeti.PrincipalBundle.homeomorph_gaugeEquiv_toEquiv`). Through it the gauge
group acts on the bundles associated with `P`. -/
def gaugeEquiv (u : gaugeGroup G P IB IG) : PrincipalBundle.Equiv G P P where
  toEquiv b :=
    { toFun := gaugeFiberMap (u : ManifoldTotalSpace G P → G) b
      invFun := gaugeFiberMap (↑u⁻¹ : ManifoldTotalSpace G P → G) b
      left_inv p := by
        rw [gaugeFiberMap_gaugeFiberMap (apply_op_smul_of_mem_gaugeGroup u⁻¹.property),
          ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one]
        simp [gaugeFiberMap]
      right_inv p := by
        rw [gaugeFiberMap_gaugeFiberMap (apply_op_smul_of_mem_gaugeGroup u.property),
          ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one]
        simp [gaugeFiberMap] }
  continuous_toFun := continuous_gaugeFiberMap (contMDiff_of_mem_gaugeGroup u.property)
  continuous_invFun := continuous_gaugeFiberMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)
  map_smul b p g := by
    have h := gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup u.property) g
      (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)
    rw [ManifoldTotalSpace.smul_homeomorph, ← homeomorph_gaugeFiberMap,
      ← homeomorph_gaugeFiberMap, ManifoldTotalSpace.smul_homeomorph] at h
    exact TotalSpace.mk_injective b ((ManifoldTotalSpace.homeomorph G P).injective h)

/-- On the fibre over `b`, the equivalence of `u` is `p ↦ p · u(p)`. -/
@[simp]
theorem gaugeEquiv_toEquiv_apply (u : gaugeGroup G P IB IG) (b : B) (p : P b) :
    (gaugeEquiv u).toEquiv b p =
      op ((u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) • p :=
  (rfl)

/-- On the charted total space, the equivalence of `u` is the automorphism `Φ_u : x ↦ x · u(x)`. -/
theorem homeomorph_gaugeEquiv_toEquiv (u : gaugeGroup G P IB IG) (b : B) (p : P b) :
    ManifoldTotalSpace.homeomorph G P ⟨b, (gaugeEquiv u).toEquiv b p⟩ =
      gaugeMap u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) :=
  homeomorph_gaugeFiberMap _ b p

/-- The fibrewise map of the equivalence of `u` is the automorphism `Φ_u : x ↦ x · u(x)` of the
charted total space. -/
theorem fiberwiseMap_gaugeEquiv_toEquiv (u : gaugeGroup G P IB IG) :
    ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) (fun b ↦ (gaugeEquiv u).toEquiv b) =
      gaugeMap u := by
  funext x
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [ManifoldTotalSpace.fiberwiseMap_homeomorph, homeomorph_gaugeEquiv_toEquiv]

/-- The equivalence of the identity gauge transformation is the identity. -/
@[simp]
theorem gaugeEquiv_one :
    gaugeEquiv (1 : gaugeGroup G P IB IG) = PrincipalBundle.Equiv.refl G P :=
  PrincipalBundle.Equiv.ext fun b p ↦ by simp

/-- The equivalence of a product of gauge transformations is the composite of their equivalences,
`Φ_{u v} = Φ_u ∘ Φ_v`. -/
@[simp]
theorem gaugeEquiv_mul (u v : gaugeGroup G P IB IG) :
    gaugeEquiv (u * v) = (gaugeEquiv v).trans (gaugeEquiv u) :=
  PrincipalBundle.Equiv.ext fun b p ↦
    (gaugeFiberMap_gaugeFiberMap (apply_op_smul_of_mem_gaugeGroup u.property) v b p).symm

/-- The equivalence of the inverse of a gauge transformation is the inverse equivalence. -/
@[simp]
theorem gaugeEquiv_inv (u : gaugeGroup G P IB IG) : gaugeEquiv u⁻¹ = (gaugeEquiv u).symm :=
  -- Both are `p ↦ p · u⁻¹(p)` by construction.
  PrincipalBundle.Equiv.ext fun _ _ ↦ rfl

/-- On the fibre over `b`, the inverse of the equivalence of `u` is `p ↦ p · u⁻¹(p)`. -/
@[simp]
theorem gaugeEquiv_toEquiv_symm_apply (u : gaugeGroup G P IB IG) (b : B) (p : P b) :
    ((gaugeEquiv u).toEquiv b).symm p =
      op ((↑u⁻¹ : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) • p :=
  (rfl)

/-- **The gauge transformation of an equivariant automorphism.** A smooth fibrewise map `f` of the
principal bundle to itself which is equivariant, `f (p · g) = f(p) · g`, is the map
`x ↦ x · u(x)` of the gauge function `u(x)`, the division of `f(x)` by `x`
(`TauCeti.PrincipalBundle.gaugeMap_gaugeOfEquivariant`). -/
def gaugeOfEquivariant (f : ∀ b, P b → P b)
    (hf : ∀ b (g : G) (p : P b), f b (op g • p) = op g • f b p)
    (hfs : ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) f)) :
    gaugeGroup G P IB IG where
  val x := division G ((ManifoldTotalSpace.homeomorph G P).symm x).snd
    (f _ ((ManifoldTotalSpace.homeomorph G P).symm x).snd)
  property := by
    refine ⟨ContMDiff.division (contMDiff_id.congr fun x ↦ ?_)
      (hfs.congr fun x ↦ ?_), fun g x ↦ ?_⟩
    · simp only [TotalSpace.eta, Homeomorph.apply_symm_apply, id]
    · rw [ManifoldTotalSpace.fiberwiseMap_eq]
    · obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
      dsimp only
      rw [ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply,
        Homeomorph.symm_apply_apply]
      simp only [hf, division_smul_left, division_smul_right, mul_assoc]

/-- The gauge function of an equivariant map `f` at `p` is the division of `f p` by `p`. -/
@[simp]
theorem gaugeOfEquivariant_apply_homeomorph (f : ∀ b, P b → P b)
    (hf : ∀ b (g : G) (p : P b), f b (op g • p) = op g • f b p)
    (hfs : ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) f)) {b : B} (p : P b) :
    (gaugeOfEquivariant f hf hfs : ManifoldTotalSpace G P → G)
        (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) = division G p (f b p) := by
  simp only [gaugeOfEquivariant]
  rw [Homeomorph.symm_apply_apply]

/-- **Equivariant automorphisms are gauge transformations**: a smooth equivariant fibrewise map `f`
of the principal bundle is `x ↦ x · u(x)` for the gauge function `u = gaugeOfEquivariant f`. -/
theorem gaugeMap_gaugeOfEquivariant (f : ∀ b, P b → P b)
    (hf : ∀ b (g : G) (p : P b), f b (op g • p) = op g • f b p)
    (hfs : ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) f)) :
    gaugeMap (gaugeOfEquivariant f hf hfs : ManifoldTotalSpace G P → G) =
      ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) f := by
  funext x
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [gaugeMap_apply, gaugeOfEquivariant_apply_homeomorph, ManifoldTotalSpace.smul_homeomorph,
    ManifoldTotalSpace.fiberwiseMap_homeomorph, division_eq_iff.mp rfl]

/-- **Equivariant self-maps over the base are gauge transformations**: a smooth map `Φ` of the
charted total space covering the identity of the base, with `Φ (x · g) = Φ(x) · g`, is
`x ↦ x · u(x)` for a gauge function `u`. -/
theorem exists_gaugeMap_eq {Φ : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hΦ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Φ)
    (hproj : ∀ x, ManifoldTotalSpace.proj G P (Φ x) = ManifoldTotalSpace.proj G P x)
    (hΦg : ∀ (g : G) x, Φ (op g • x) = op g • Φ x) :
    ∃ u : gaugeGroup G P IB IG, gaugeMap (u : ManifoldTotalSpace G P → G) = Φ := by
  -- Read `Φ` as a fibrewise map `f`; it is equivariant, so `Φ` is the map of
  -- `gaugeOfEquivariant f`.
  have (p : TotalSpace G P) : Nonempty (P p.proj) := ⟨p.snd⟩
  obtain ⟨f, hf⟩ := ManifoldTotalSpace.exists_eqOn_homeomorph_mk (F := G) (f := TotalSpace.proj)
    (q := fun p ↦ Φ (ManifoldTotalSpace.homeomorph G P p)) (s := Set.univ)
    fun p _ ↦ (hproj _).trans (congrArg TotalSpace.proj (Homeomorph.symm_apply_apply _ p))
  have hfΦ : ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) (fun b p ↦ f ⟨b, p⟩) = Φ := by
    funext y
    obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective y
    rw [ManifoldTotalSpace.fiberwiseMap_homeomorph]
    exact hf (Set.mem_univ p)
  have hfg (b : B) (h : G) (p : P b) : f ⟨b, op h • p⟩ = op h • f ⟨b, p⟩ := by
    refine TotalSpace.mk_inj.1 ((ManifoldTotalSpace.homeomorph G P).injective ?_)
    calc ManifoldTotalSpace.homeomorph G P ⟨b, f ⟨b, op h • p⟩⟩
        = Φ (ManifoldTotalSpace.homeomorph G P ⟨b, op h • p⟩) := hf (Set.mem_univ ⟨b, op h • p⟩)
      _ = op h • Φ (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) := by
        rw [← hΦg, ManifoldTotalSpace.smul_homeomorph]
      _ = op h • ManifoldTotalSpace.homeomorph G P ⟨b, f ⟨b, p⟩⟩ :=
        congrArg (op h • ·) (hf (Set.mem_univ ⟨b, p⟩)).symm
      _ = ManifoldTotalSpace.homeomorph G P ⟨b, op h • f ⟨b, p⟩⟩ :=
        ManifoldTotalSpace.smul_homeomorph _ _
  exact ⟨gaugeOfEquivariant (fun b p ↦ f ⟨b, p⟩) hfg (hfΦ ▸ hΦ),
    (gaugeMap_gaugeOfEquivariant _ _ _).trans hfΦ⟩

end Automorphism

/-! ### The action on connections -/

section Connection

variable [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG]

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The derivative of `Φ_u(x) = x · u(x)` is the derivative of the action `(y, h) ↦ y · h` at
`(x, u x)` in the direction `(v, du_x v)`. Only `C¹` multiplication on `G` is used. -/
theorem mfderiv_gaugeMap_eq_mfderiv_op_smul [ContMDiffMul IG 1 G] {u : ManifoldTotalSpace G P → G}
    {x : ManifoldTotalSpace G P} (hu : MDifferentiableAt (IB.prod IG) IG u x)
    (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IG) (IB.prod IG) (gaugeMap u) x v =
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) (x, u x)
          (v, mfderiv (IB.prod IG) IG u x v) := by
  have hact : MDifferentiableAt ((IB.prod IG).prod IG) (IB.prod IG)
      (fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) (x, u x) :=
    (contMDiff_op_smul (n := 1) _).mdifferentiableAt one_ne_zero
  have hpair := MDifferentiableAt.mfderiv_prodMk_apply
    (mdifferentiableAt_id (I := IB.prod IG) (x := x)) hu v
  rw [mfderiv_id, ContinuousLinearMap.id_apply] at hpair
  rw [gaugeMap_def]
  exact (mfderiv_comp_apply_of_eq (f := fun y ↦ (y, u y))
    (g := fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) x hact
      (mdifferentiableAt_id.prodMk hu) rfl v).trans (congrArg _ hpair)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **The derivative of a gauge transformation.** The derivative of `x ↦ x · u(x)` is the right
translate by `u(x)` of a tangent vector `v` plus the fundamental vector field of the left
Maurer–Cartan form `θ (du v) = u⁻¹ du (v)`. -/
theorem mfderiv_gaugeMap_apply {u : ManifoldTotalSpace G P → G} {x : ManifoldTotalSpace G P}
    (hu : MDifferentiableAt (IB.prod IG) IG u x) (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IG) (IB.prod IG) (gaugeMap u) x v =
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op (u x) • y) x v +
        rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG)
          ((leftMaurerCartanForm IG G).val (u x) ![mfderiv (IB.prod IG) IG u x v])
          (op (u x) • x) := by
  have hact : MDifferentiableAt ((IB.prod IG).prod IG) (IB.prod IG)
      (fun p : ManifoldTotalSpace G P × G ↦ op p.2 • p.1) (x, u x) :=
    (contMDiff_op_smul (n := 1) _).mdifferentiableAt one_ne_zero
  rw [leftMaurerCartanForm_apply, gaugeMap_def]
  simpa only [id, mfderiv_id, ContinuousLinearMap.id_apply] using
    mfderiv_op_smul_apply (s := id) hact mdifferentiableAt_id hu v

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The gauge group acts on connection forms**: for a gauge function `u`, the pullback `Φ_u^* A`
of a connection form along `x ↦ x · u(x)` is a connection form. -/
theorem mpullback_gaugeMap (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G}
    (hu : u ∈ gaugeGroup G P IB IG) :
    IsConnectionForm
      (SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) A) :=
  hA.mpullback _ (gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup hu))

/-- **The gauge transformation of a connection form**: `Φ_u^* A - u^* θ = Ad(u⁻¹) A`, that is
`Φ_u^* A = Ad(u⁻¹) A + u^* θ`, where `θ` is the left Maurer–Cartan form, so that `u^* θ = u⁻¹ du`
for a matrix group. Only the smoothness of `u` is used. -/
theorem mpullback_gaugeMap_apply_sub_mpullback_apply (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G}
    (hu : ContMDiff (IB.prod IG) IG ∞ u) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A).val x ![v] -
        (SmoothForm.mpullback u hu (leftMaurerCartanForm IG G)).val x ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ (A.val x ![v]) := by
  have h := hA.mpullback_op_smul_apply_sub_mpullback_apply (s := id)
    mdifferentiableAt_id ((hu x).mdifferentiableAt (by simp)) v
  simp only [id, TauCeti.mpullback_id] at h
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, gaugeMap_def]
  exact h

/-- **The gauge transformation of a connection form for a commutative group**:
`Φ_u^* A = A + u^* θ`. -/
theorem mpullback_gaugeMap_of_isMulCommutative [IsMulCommutative G] (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : ContMDiff (IB.prod IG) IG ∞ u) :
    SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A =
      A + SmoothForm.mpullback u hu (leftMaurerCartanForm IG G) := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  have h := hA.mpullback_op_smul_apply_of_isMulCommutative (s := id)
    mdifferentiableAt_id ((hu x).mdifferentiableAt (by simp)) v
  simp only [id, TauCeti.mpullback_id] at h
  rw [Submodule.coe_add, Pi.add_apply, _root_.add_apply,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, gaugeMap_def]
  exact h

end IsConnectionForm

/-- **The gauge group acts on the right by pullback**: `Φ_{u v}^* φ = Φ_v^* (Φ_u^* φ)` for every
form `φ` on the total space. -/
theorem mpullback_gaugeMap_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {u v : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG)
    (hv : ContMDiff (IB.prod IG) IG ∞ v)
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    SmoothForm.mpullback (gaugeMap (u * v))
        (contMDiff_gaugeMap ((contMDiff_of_mem_gaugeGroup hu).mul hv)) φ =
      SmoothForm.mpullback (gaugeMap v) (contMDiff_gaugeMap hv)
        (SmoothForm.mpullback (gaugeMap u)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) φ) := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _
    (gaugeMap_comp_gaugeMap (apply_op_smul_of_mem_gaugeGroup hu) v).symm φ

/-- The identity gauge transformation fixes every form on the total space. -/
theorem mpullback_gaugeMap_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    SmoothForm.mpullback (gaugeMap ((1 : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup (1 : gaugeGroup G P IB IG).property)) φ =
      φ := by
  rw [SmoothForm.mpullback_congr _ contMDiff_id (by rw [OneMemClass.coe_one, gaugeMap_one]),
    SmoothForm.mpullback_id, LinearMap.id_apply]

/-- **Pullbacks along the gauge transformations of `u` and of `u⁻¹` cancel**:
`Φ_{u⁻¹}^* (Φ_u^* φ) = φ` for every form `φ` on the total space. -/
theorem mpullback_gaugeMap_inv_mpullback_gaugeMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (u : gaugeGroup G P IB IG)
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    SmoothForm.mpullback (gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property))
        (SmoothForm.mpullback (gaugeMap u)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ) = φ := by
  refine (mpullback_gaugeMap_mul u.property (contMDiff_of_mem_gaugeGroup u⁻¹.property)
    φ).symm.trans ?_
  rw [SmoothForm.mpullback_congr _ contMDiff_id
      (by rw [Subgroup.coe_inv, mul_inv_cancel, gaugeMap_one]),
    SmoothForm.mpullback_id, LinearMap.id_apply]

namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **The gauge transformation of the curvature**: `F_{Φ_u^* A} = Ad(u⁻¹) F_A`. -/
theorem gaugeCurvature_mpullback_gaugeMap_apply
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : ContMDiff (IB.prod IG) IG ∞ u)
    (x : ManifoldTotalSpace G P) (v w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β (SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A)).val x
        ![v, w] =
      Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ ((gaugeCurvature β A).val x ![v, w]) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have hux : MDifferentiableAt (IB.prod IG) IG u x := (hu x).mdifferentiableAt (by simp)
  -- Pull the curvature back along `Φ_u`, whose derivative is a right translate plus a vertical
  -- vector, and the curvature vanishes on vertical vectors.
  rw [← mpullback_gaugeCurvature, SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair,
    mfderiv_gaugeMap_apply hux v, mfderiv_gaugeMap_apply hux w, gaugeMap_apply]
  -- Read the vertical parts as generators in the Lie algebra.
  set ξ : GroupLieAlgebra IG G :=
    (leftMaurerCartanForm IG G).val (u x) ![mfderiv (IB.prod IG) IG u x v]
  set η : GroupLieAlgebra IG G :=
    (leftMaurerCartanForm IG G).val (u x) ![mfderiv (IB.prod IG) IG u x w]
  rw [ContinuousAlternatingMap.vecCons_add,
    gaugeCurvature_apply_rightFundamentalVectorField_eq_zero hβ hA, add_zero,
    ContinuousAlternatingMap.apply_vecCons_add_right,
    gaugeCurvature_apply_rightFundamentalVectorField_right_eq_zero hβ hA, add_zero]
  -- Right translation by `u(x)` transforms the curvature by `Ad(u(x)⁻¹)`.
  have h := congrArg (fun φ ↦ φ.val x ![v, w]) (hA.mpullback_op_smul_gaugeCurvature hβ (u x))
  simp only [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair] at h
  rw [h, SmoothForm.coe_mapCoeff (F := EG) (G := EG)
    (Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹)]
  exact RoughForm.mapCoeff_apply (F := EG) (G := EG)
    (Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹) _ x ![v, w]

/-- **The curvature is invariant under a gauge transformation with central values**: if `u` takes
its values in the centre of `G`, then `F_{Φ_u^* A} = F_A`. -/
theorem gaugeCurvature_mpullback_gaugeMap_of_forall_mem_center
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : ContMDiff (IB.prod IG) IG ∞ u)
    (hcenter : ∀ x, u x ∈ Subgroup.center G) :
    gaugeCurvature β (SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A) =
      gaugeCurvature β A := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
    hA.gaugeCurvature_mpullback_gaugeMap_apply hβ hu,
    Lie.adjointContinuousLinearMap_eq_id_of_mem_center (Subgroup.inv_mem _ (hcenter x))]
  -- The identity of the Lie algebra, applied to a value in the model space `EG`.
  rfl

/-- **The curvature is gauge invariant for a commutative group**: `F_{Φ_u^* A} = F_A`. -/
theorem gaugeCurvature_mpullback_gaugeMap_of_isMulCommutative [IsMulCommutative G]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : ContMDiff (IB.prod IG) IG ∞ u) :
    gaugeCurvature β (SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A) =
      gaugeCurvature β A :=
  hA.gaugeCurvature_mpullback_gaugeMap_of_forall_mem_center hβ hu fun x ↦
    Subgroup.mem_center_iff.mpr fun g ↦ mul_comm' g (u x)

end IsConnectionForm

/-! ### The action on tensorial forms -/

variable {k : ℕ}

namespace IsAdTensorialForm

variable {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **Gauge transformations act on tensorial forms.** For a gauge function `u`, the pullback of a
tensorial form along `Φ_u : x ↦ x · u(x)` is tensorial: `Φ_u` covers the identity of the base, so
it maps vertical vectors to vertical vectors, and it commutes with the right action. -/
theorem mpullback_gaugeMap (hη : IsAdTensorialForm η) {u : ManifoldTotalSpace G P → G}
    (hu : u ∈ gaugeGroup G P IB IG) :
    IsAdTensorialForm (SmoothForm.mpullback (gaugeMap u)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) η) := by
  have hΦ := contMDiff_gaugeMap (n := ∞) (contMDiff_of_mem_gaugeGroup hu)
  refine .of_mpullback_op_smul (fun x v i ξ ↦ ?_) fun g ↦ ?_
  · -- `Φ_u` covers the identity, so it maps the vertical vector `ξ♯` to a vertical vector.
    rw [SmoothForm.mpullback_apply]
    refine hη.apply_eq_zero_of_mfderiv_proj_eq_zero _ (j := i) ?_
    rw [update_self, mfderiv_proj_mfderiv_gaugeMap ((hΦ x).mdifferentiableAt (by simp))]
    exact mfderiv_proj_rightFundamentalVectorField x ξ
  · -- `Φ_u` commutes with right translations, which transform `η` by `Ad(g⁻¹)`.
    rw [SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ ((contMDiff_const_smul (op g)).comp hΦ)
        (show gaugeMap u ∘ (fun x ↦ op g • x) = (fun x ↦ op g • x) ∘ gaugeMap u from
          funext fun x ↦ gaugeMap_op_smul (apply_op_smul_of_mem_gaugeGroup hu) g x),
      ← SmoothForm.mpullback_mpullback (gaugeMap u) (fun x ↦ op g • x) hΦ
        (contMDiff_const_smul (op g)), hη.mpullback_op_smul,
      SmoothForm.mpullback_mapCoeff (F := EG) (G := EG)
        (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)]

/-- **Gauge transformations act on tensorial forms by the adjoint action.** For a tensorial form
`η` of type `Ad` and a smooth gauge function `u`, `(Φ_u^* η)_x (v) = Ad(u(x)⁻¹) (η_x (v))`. -/
theorem mpullback_gaugeMap_apply (hη : IsAdTensorialForm η) {u : ManifoldTotalSpace G P → G}
    (hu : ContMDiff (IB.prod IG) IG ∞ u) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) η).val x v =
      Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ (η.val x v) := by
  rw [SmoothForm.mpullback_apply]
  exact hη.apply_eq_adjointContinuousLinearMap_apply (u x) (gaugeMap_apply u x).symm v _ fun i ↦
    mfderiv_proj_mfderiv_gaugeMap ((contMDiff_gaugeMap hu).mdifferentiableAt (by simp)) (v i)

end IsAdTensorialForm

/-- The **pullback of tensorial forms by a gauge transformation** `u`, along the automorphism
`Φ_u : x ↦ x · u(x)` of the principal bundle. -/
def gaugePullback (u : gaugeGroup G P IB IG) :
    adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms G P IB IG k :=
  (SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property))).restrict
    fun _ hη ↦ mem_adTensorialForms.2 ((mem_adTensorialForms.1 hη).mpullback_gaugeMap u.property)

@[simp]
theorem coe_gaugePullback (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG k) :
    (gaugePullback u η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
      SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) η :=
  (rfl)

/-- The pullback by gauge transformations is a right action: `Φ_{u v}^* = Φ_v^* ∘ Φ_u^*`. -/
theorem gaugePullback_mul (u v : gaugeGroup G P IB IG) :
    gaugePullback (k := k) (u * v) = (gaugePullback v).comp (gaugePullback u) :=
  LinearMap.ext fun η ↦ Subtype.ext
    (mpullback_gaugeMap_mul u.property (contMDiff_of_mem_gaugeGroup v.property) η.val)

/-- The identity gauge transformation acts trivially on tensorial forms. -/
@[simp]
theorem gaugePullback_one : gaugePullback (k := k) (1 : gaugeGroup G P IB IG) = LinearMap.id :=
  LinearMap.ext fun η ↦ Subtype.ext <| (coe_gaugePullback _ η).trans (mpullback_gaugeMap_one _)

/-- The pullback by a gauge transformation `u` as a linear automorphism of the tensorial forms,
with inverse the pullback by `u⁻¹`. -/
def gaugePullbackEquiv (u : gaugeGroup G P IB IG) :
    adTensorialForms G P IB IG k ≃ₗ[ℝ] adTensorialForms G P IB IG k :=
  .ofLinearMap (gaugePullback u) (gaugePullback u⁻¹)
    (by rw [← gaugePullback_mul, inv_mul_cancel, gaugePullback_one])
    (by rw [← gaugePullback_mul, mul_inv_cancel, gaugePullback_one])

@[simp]
theorem gaugePullbackEquiv_apply (u : gaugeGroup G P IB IG) (η : adTensorialForms G P IB IG k) :
    gaugePullbackEquiv u η = gaugePullback u η :=
  (rfl)

@[simp]
theorem gaugePullbackEquiv_symm_apply (u : gaugeGroup G P IB IG)
    (η : adTensorialForms G P IB IG k) :
    (gaugePullbackEquiv u).symm η = gaugePullback u⁻¹ η :=
  (rfl)

/-- **Gauge transformations commute with products by forms on the base**:
`Φ_u^* ((π^* c) ξ) = (π^* c) Φ_u^* ξ`, since `π ∘ Φ_u = π`. -/
theorem gaugePullback_baseFormSMul (u : gaugeGroup G P IB IG) {l : ℕ} (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) :
    gaugePullback u (baseFormSMul c ξ) = baseFormSMul c (gaugePullback u ξ) := by
  refine Subtype.ext ?_
  rw [coe_gaugePullback, coe_baseFormSMul, coe_baseFormSMul, coe_gaugePullback]
  -- The degree `l + 0` of the paired wedge is the degree `l` of the forms.
  refine (SmoothForm.mpullback_wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
    (gaugeMap (u : ManifoldTotalSpace G P → G))
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property))
    (SmoothForm.mpullback (ManifoldTotalSpace.proj G P)
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c)
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).trans ?_
  rw [SmoothForm.mpullback_mpullback]
  congr 2
  exact SmoothForm.mpullback_congr (I := IB.prod IG) (I' := IB) _ _
    (funext (proj_gaugeMap (u : ManifoldTotalSpace G P → G))) c

end Connection

/-! ### Stabilizers of connections -/

section Stabilizer

variable [LieGroup IG ∞ G]

section

variable [∀ b, MulAction.IsPretransitive Gᵐᵒᵖ (P b)]

/-- **A locally constant gauge function with central values over a preconnected base is
constant.** Since the action is transitive on each fibre, central values give
`u(x · g) = g⁻¹ u(x) g = u(x)`
(`TauCeti.ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq`). For a commutative group
every gauge function has central values. -/
theorem exists_eq_const_of_mem_gaugeGroup_of_isLocallyConstant [PreconnectedSpace B]
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) (hlc : IsLocallyConstant u)
    (hZ : ∀ x, u x ∈ Subgroup.center G) : ∃ c : G, u = fun _ ↦ c := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with hP | ⟨⟨x₀⟩⟩
  · exact ⟨1, funext isEmptyElim⟩
  refine ⟨u x₀, funext fun x ↦
    ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq hlc ?_ x x₀⟩
  -- Two points of a fibre differ by the right action, which does not change `u`.
  intro x y hxy
  obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G hxy
  rw [apply_op_smul_of_mem_gaugeGroup hu, mul_assoc, ← Subgroup.mem_center_iff.mp (hZ x),
    inv_mul_cancel_left]

/-- **Locally constant gauge functions are determined by one value**, over a preconnected base.
Assume the action is transitive on each fibre. Two gauge functions agree at `x · g` exactly when
they agree at `x`, since their values there are conjugate by `g` to their values at `x`
(`TauCeti.ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq`). -/
theorem eq_of_isLocallyConstant_of_apply_eq [PreconnectedSpace B] {u v : gaugeGroup G P IB IG}
    (hu : IsLocallyConstant (u : ManifoldTotalSpace G P → G))
    (hv : IsLocallyConstant (v : ManifoldTotalSpace G P → G)) {x₀ : ManifoldTotalSpace G P}
    (h : (u : ManifoldTotalSpace G P → G) x₀ = (v : ManifoldTotalSpace G P → G) x₀) : u = v := by
  refine Subtype.ext <| funext fun x ↦
    (ManifoldTotalSpace.apply_eq_of_isLocallyConstant_of_proj_eq (hu.comp₂ hv (· = ·))
      (fun x y hxy ↦ ?_) x x₀).mpr h
  obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G hxy
  simp only [apply_op_smul_of_mem_gaugeGroup u.property, apply_op_smul_of_mem_gaugeGroup v.property,
    mul_left_inj, mul_right_inj]

end

variable [PrincipalBundle G P]

/-- **A locally constant gauge function takes values in the centralizer of the component
stabilizer**: if `x · g` lies in the connected component of `x`, then
`g⁻¹ u(x) g = u(x · g) = u(x)`. The component stabilizer is `TauCeti.componentStabilizer`, for the
right action, which is continuous since multiplication of `G` is. -/
theorem apply_mem_centralizer_componentStabilizer_of_isLocallyConstant [ContinuousMul G]
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) (hlc : IsLocallyConstant u)
    (x : ManifoldTotalSpace G P) : u x ∈ Subgroup.centralizer (componentStabilizer G x) := by
  refine Subgroup.mem_centralizer_iff.mpr fun g hg ↦ ?_
  have h := hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (mem_componentStabilizer_iff.1 hg) mem_connectedComponent
  rw [apply_op_smul_of_mem_gaugeGroup hu] at h
  calc g * u x = g * (g⁻¹ * u x * g) := by rw [h]
    _ = u x * g := by group

/-- **A locally constant gauge function takes values in the centralizer of the identity
component.** The component stabilizer of every point contains the identity component `G⁰`
(`TauCeti.connectedComponent_one_subset_componentStabilizer`), so this follows from
`TauCeti.PrincipalBundle.apply_mem_centralizer_componentStabilizer_of_isLocallyConstant`. This
centralizer is the kernel of the adjoint action
(`TauCeti.Lie.adjointContinuousLinearMap_eq_id_iff_mem_centralizer_connectedComponent_one`). -/
theorem apply_mem_centralizer_connectedComponent_one_of_isLocallyConstant
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) (hlc : IsLocallyConstant u)
    (x : ManifoldTotalSpace G P) : u x ∈ Subgroup.centralizer (connectedComponent (1 : G)) :=
  have := continuousMul_of_contMDiffMul IG ∞ (G := G)
  Subgroup.centralizer_le (connectedComponent_one_subset_componentStabilizer x)
    (apply_mem_centralizer_componentStabilizer_of_isLocallyConstant hu hlc x)

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Locally constant gauge functions with trivial adjoint action fix every connection form**: if
`u` is locally constant and `Ad(u(x)⁻¹)` is the identity at every point, then
`Φ_u^* A = Ad(u⁻¹) A + u^* θ = A`, since `u^* θ = 0`. -/
theorem mpullback_gaugeMap_eq_self_of_adjointContinuousLinearMap_eq_id (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : ContMDiff (IB.prod IG) IG ∞ u)
    (hlc : IsLocallyConstant u)
    (hAd : ∀ x, Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IG G)) :
    SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A = A := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  have h := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu x v
  rw [(mpullback_leftMaurerCartanForm_eq_zero_iff hu).2 hlc, hAd x] at h
  -- `Ad(u(x)⁻¹)` is the identity of `GroupLieAlgebra IG G`, whose elements are those of the fibre
  -- `EG` only by definition, so `id_apply` is stated there.
  simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply, sub_zero] using
    h.trans (ContinuousLinearMap.id_apply (A.val x ![v] : GroupLieAlgebra IG G))

/-- **The gauge functions acting trivially on the Lie algebra that fix a connection**: if
`Ad(u(x))` is the identity at every point `x`, then `Φ_u^* A = Ad(u⁻¹) A + u^* θ` is
`A + u^* θ`, so `Φ_u^* A = A` exactly when `u` is locally constant. -/
theorem mpullback_gaugeMap_eq_self_iff_isLocallyConstant
    (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G}
    (hu : ContMDiff (IB.prod IG) IG ∞ u)
    (hAd : ∀ x, Lie.adjointContinuousLinearMap (I := IG) (u x) =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IG G)) :
    SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A = A ↔ IsLocallyConstant u := by
  -- `Ad(u(x)⁻¹) = Ad(u(x)⁻¹) ∘ Ad(u(x)) = Ad(1)` is the identity.
  have hinv (x : ManifoldTotalSpace G P) : Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IG G) := by
    rw [← Lie.adjointContinuousLinearMap_one (I := IG) (G := G), ← inv_mul_cancel (u x),
      Lie.adjointContinuousLinearMap_mul, hAd x, ContinuousLinearMap.comp_id]
  refine ⟨fun hA' ↦ ?_, fun hlc ↦ hA.mpullback_gaugeMap_eq_self_of_adjointContinuousLinearMap_eq_id
    hu hlc hinv⟩
  rw [← mpullback_leftMaurerCartanForm_eq_zero_iff hu]
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  have h := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu x v
  rw [hA', hinv x] at h
  -- The identity of `GroupLieAlgebra IG G`, applied to a value in the model space `EG`.
  exact sub_eq_self.1 (h.trans (ContinuousLinearMap.id_apply (A.val x ![v] : GroupLieAlgebra IG G)))

/-- **Constant central gauge transformations fix every connection form**: for `c` in the centre
of `G`, `Φ_c^* A = Ad(c⁻¹) A + c^* θ = A`, since `Ad(c⁻¹)` is the identity and the constant map has
vanishing differential. -/
theorem mpullback_gaugeMap_const_eq_self_of_mem_center (hA : IsConnectionForm A) {c : G}
    (hc : c ∈ Subgroup.center G) :
    SmoothForm.mpullback (gaugeMap fun _ ↦ c) (contMDiff_gaugeMap contMDiff_const) A = A :=
  hA.mpullback_gaugeMap_eq_self_of_adjointContinuousLinearMap_eq_id contMDiff_const
    (IsLocallyConstant.const c)
    fun _ ↦ Lie.adjointContinuousLinearMap_eq_id_of_mem_center (Subgroup.inv_mem _ hc)

/-- **Locally constant gauge functions fix every connection form.** In
`Φ_u^* A = Ad(u⁻¹) A + u^* θ`, the adjoint action of `u(x)⁻¹` is trivial because `u(x)` centralizes
the identity component of `G`
(`TauCeti.PrincipalBundle.apply_mem_centralizer_connectedComponent_one_of_isLocallyConstant`), and
`u^* θ = 0`. No commutativity of `G` is needed. -/
theorem mpullback_gaugeMap_eq_self_of_isLocallyConstant [FiniteDimensional ℝ EG]
    (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG)
    (hlc : IsLocallyConstant u) :
    SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) A =
      A := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  exact hA.mpullback_gaugeMap_eq_self_of_adjointContinuousLinearMap_eq_id
    (contMDiff_of_mem_gaugeGroup hu) hlc fun x ↦
      (Lie.adjointContinuousLinearMap_eq_id_iff_mem_centralizer_connectedComponent_one _).2
        (inv_mem (apply_mem_centralizer_connectedComponent_one_of_isLocallyConstant hu hlc x))

/-- **The gauge functions fixing a connection, for a commutative group**: `Φ_u^* A = A` exactly
when `u` is locally constant, since `Φ_u^* A = A + u^* θ`. -/
theorem mpullback_gaugeMap_eq_self_iff [IsMulCommutative G] (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : ContMDiff (IB.prod IG) IG ∞ u) :
    SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A = A ↔ IsLocallyConstant u := by
  rw [hA.mpullback_gaugeMap_of_isMulCommutative hu, add_eq_left,
    mpullback_leftMaurerCartanForm_eq_zero_iff]

/-- **The stabilizer of a connection, for a commutative group over a preconnected base**: a gauge
function fixes a connection form exactly when it is constant. So the stabilizer of every
connection is the group `G` of constant gauge functions, the centralizer of its holonomy. -/
theorem mpullback_gaugeMap_eq_self_iff_exists_eq_const [IsMulCommutative G] [PreconnectedSpace B]
    (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) :
    SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) A = A ↔
      ∃ c : G, u = fun _ ↦ c := by
  rw [hA.mpullback_gaugeMap_eq_self_iff (contMDiff_of_mem_gaugeGroup hu)]
  refine ⟨fun hlc ↦ exists_eq_const_of_mem_gaugeGroup_of_isLocallyConstant hu hlc
    fun x ↦ Subgroup.mem_center_iff.mpr fun g ↦ mul_comm' g (u x), ?_⟩
  rintro ⟨c, rfl⟩
  exact IsLocallyConstant.const c

/-- **The based gauge group acts freely on connections**, for a commutative group over a
preconnected base: a gauge function fixing a connection form and equal to `1` at one point is
`1`. -/
theorem eq_one_of_mpullback_gaugeMap_eq_self [IsMulCommutative G] [PreconnectedSpace B]
    (hA : IsConnectionForm A) {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG)
    (h : SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu))
      A = A) {x₀ : ManifoldTotalSpace G P} (hx₀ : u x₀ = 1) : u = 1 := by
  obtain ⟨c, rfl⟩ := (hA.mpullback_gaugeMap_eq_self_iff_exists_eq_const hu).1 h
  exact funext fun _ ↦ hx₀

end IsConnectionForm

end Stabilizer

end TauCeti.PrincipalBundle
