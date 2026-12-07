/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Component
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# The ineffective kernel of the gauge action on connections

Let `P → B` be a smooth principal `G`-bundle. Its gauge group acts on the connection forms of `P`
by pullback, `A ↦ Φ_u^* A = Ad(u⁻¹) A + u^* θ`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_apply_sub_mpullback_apply`). The
**ineffective kernel** of this action (`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`) is the
normal subgroup of the gauge functions fixing every connection form: the intersection of the
**stabilizers** `TauCeti.PrincipalBundle.gaugeStabilizer A` of the connection forms `A`, the
subgroups of gauge functions `u` with `Φ_u^* A = A`. Stabilizers along a gauge orbit are
conjugate (`TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`).

Over a Hausdorff σ-compact finite-dimensional base of positive dimension, it consists exactly of
the locally constant gauge functions
(`TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_isLocallyConstant`). Indeed, if `u` fixes
both `A` and `A + a` for a tensorial one-form `a`, comparing the two gauge transformation formulas
gives `Ad(u⁻¹) a = a`. The forms `a = (π^* df) ξ`, products of an exact one-form on the base with a
section `ξ` of the adjoint bundle, take every value of the Lie algebra on a suitable tangent vector
at every point, so `Ad(u(x)⁻¹)` is the identity for every `x`; the formula for `Φ_u^* A` then says
`u^* θ = 0`, that is, `u` is locally constant. Conversely a locally constant gauge function takes
its values in the centralizer `C_G(G⁰)` of the identity component, which is the kernel of the
adjoint action, so it fixes every connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_of_isLocallyConstant`). In
particular, the values of a gauge function in the ineffective kernel lie in `C_G(G⁰)`
(`apply_mem_centralizer_connectedComponent_one_of_mem_gaugeIneffectiveKernel`, in the namespace
`TauCeti.PrincipalBundle`).

Over a preconnected base, an element of the ineffective kernel is determined by its value at any
single point of the total space
(`TauCeti.PrincipalBundle.eq_of_mem_gaugeIneffectiveKernel_of_apply_eq`), so evaluation at a point
is injective on the ineffective kernel
(`TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel_injective`); evaluation at a point is a
homomorphism to `C_G(G⁰)` (`TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel`).

**The image of evaluation.** Let `S ⊆ G` be the component stabilizer of `x₀`
(`TauCeti.componentStabilizer`): the `g` whose right translation preserves the
connected component of `x₀` in the total space. It contains `G⁰`. A locally constant gauge function
is constant on that component, so `g⁻¹ u(x₀) g = u(x₀ · g) = u(x₀)` for `g ∈ S`: its value at `x₀`
lies in the centralizer `C_G(S) ⊆ C_G(G⁰)`
(`TauCeti.PrincipalBundle.apply_mem_centralizer_componentStabilizer_of_isLocallyConstant`).
Conversely, over a preconnected base every point `y` has a right translate `y · a` in the component
of `x₀`, and for `c ∈ C_G(S)` the function `u(y) = a c a⁻¹` is a well-defined locally constant
gauge function with `u(x₀) = c`
(`TauCeti.PrincipalBundle.exists_mem_gaugeIneffectiveKernel_apply_eq_iff`). So evaluation at `x₀`
is an isomorphism of the ineffective kernel onto `C_G(S)`
(`TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`). For a Hausdorff structure
group its image is closed (`TauCeti.PrincipalBundle.isClosed_range_apply_gaugeIneffectiveKernel`),
and compact when `G` is (`TauCeti.PrincipalBundle.isCompact_range_apply_gaugeIneffectiveKernel`).
The ineffective kernel depends on the topology of the total space and not only on `G`: for the
trivial bundle `B × G` over a connected base, `S = G⁰` and the image is all of `C_G(G⁰)`, while for
a connected total space `S = G` (`TauCeti.componentStabilizer_eq_top`) and the
image is the centre `Z(G)`.

Two extreme cases:

* for a discrete group `G`, every gauge function is locally constant, so the ineffective kernel is
  the whole gauge group (`TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_top`), as it is for any
  structure group with zero Lie algebra, over any base
  (`TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_top_of_subsingleton`);
* for a connected group `G` over a preconnected base of positive dimension, the ineffective kernel
  consists of the constant gauge functions with value in the centre `Z(G)`
  (`TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_exists_mem_center`).

The dimension hypothesis is needed: over a point, `P` is a copy of `G`, its only connection form is
the Maurer–Cartan form, and every gauge function `g ↦ g⁻¹ c g` fixes it, whether or not it is
locally constant.

## Main definitions

* `TauCeti.PrincipalBundle.gaugeStabilizer`: the stabilizer of a form on the total space in the
  gauge group.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel`: the subgroup of gauge functions fixing every
  connection form, the intersection of their stabilizers.
* `TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel`: evaluation of the ineffective kernel at a
  point, a homomorphism to `C_G(G⁰)`.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`: evaluation at a point as an
  isomorphism onto the centralizer of the component stabilizer.

## Main results

* `TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`: stabilizers along a gauge
  orbit are conjugate.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel_normal`: the ineffective kernel is normal.
* `TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_isLocallyConstant`: over a base of
  positive dimension it consists of the locally constant gauge functions.
* `TauCeti.PrincipalBundle.eq_of_mem_gaugeIneffectiveKernel_of_apply_eq`: over a preconnected base
  its elements are determined by their value at one point.
* `TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel_injective`: so over a preconnected base
  evaluation at a point identifies the ineffective kernel with a subgroup of `C_G(G⁰)`.
* `TauCeti.PrincipalBundle.exists_mem_gaugeIneffectiveKernel_apply_eq_iff`: over a preconnected
  base its values at `x₀` are exactly the centralizer of the component stabilizer of `x₀`.
* `TauCeti.PrincipalBundle.range_evalGaugeIneffectiveKernel`: the same for the range of
  `TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel`, as a subgroup of `C_G(G⁰)`.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`: evaluation at `x₀` as an
  isomorphism of the ineffective kernel onto that centralizer; followed by the inclusion into
  `C_G(G⁰)` it is `TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel`
  (`TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel_eq_inclusion_comp`).
* `TauCeti.PrincipalBundle.isClosed_range_apply_gaugeIneffectiveKernel` and
  `TauCeti.PrincipalBundle.isCompact_range_apply_gaugeIneffectiveKernel`: the image of evaluation
  is closed in a Hausdorff structure group, and compact in a compact one.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_top`: for a discrete structure group it is
  the whole gauge group.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_top_of_subsingleton`: the same for a
  structure group with zero Lie algebra.
* `TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_exists_mem_center`: for a connected
  structure group it is the group of constant central gauge functions.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J.
  80 (1995), 737–756, §1 (the gauge group, the stabilizers of connections and the subgroup acting
  trivially).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the gauge group and its action on connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### The stabilizer of a form -/

section Stabilizer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The **stabilizer of a form in the gauge group**: the gauge functions `u` with `Φ_u^* φ = φ`,
for the pullback along `Φ_u(x) = x · u(x)`, the preimage of the stabilizer of `φ` in the
diffeomorphism group under `u ↦ Φ_u`. For a connection form `A` this is the isotropy group of the
gauge action on connections at `A`. -/
def gaugeStabilizer (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    Subgroup (gaugeGroup G P IB IG) :=
  (SmoothForm.diffeomorphStabilizer φ).comap (gaugeDiffeomorphHom G P IB IG)

/-- A gauge function lies in the stabilizer of `φ` exactly when its automorphism `Φ_u` does. -/
theorem mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem
    {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k} {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer φ ↔ gaugeDiffeomorph u ∈ SmoothForm.diffeomorphStabilizer φ := by
  rw [gaugeStabilizer, Subgroup.mem_comap, gaugeDiffeomorphHom_apply]

/-- A gauge function lies in the stabilizer of `φ` exactly when it fixes `φ`. -/
theorem mem_gaugeStabilizer_iff {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k}
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer φ ↔ SmoothForm.mpullback (gaugeMap u)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ = φ := by
  rw [mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem, SmoothForm.mem_diffeomorphStabilizer,
    SmoothForm.mpullback_congr _ (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property))
      (coe_gaugeDiffeomorph u)]

/-- **Stabilizers along a gauge orbit are conjugate**: `u` fixes `Φ_v^* φ` exactly when `v u v⁻¹`
fixes `φ`, since `Φ_v ∘ Φ_u = Φ_{v u v⁻¹} ∘ Φ_v`. -/
theorem mem_gaugeStabilizer_mpullback_gaugeMap_iff
    {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k} {u v : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer (SmoothForm.mpullback (gaugeMap v)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)) φ) ↔
      v * u * v⁻¹ ∈ gaugeStabilizer φ := by
  rw [mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem, mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem]
  -- `Φ_a ∘ Φ_b = Φ_c ∘ Φ_a` whenever `a b = c a`, as `Φ` is a homomorphism.
  have hsemiconj {a b c : gaugeGroup G P IB IG} (h : a * b = c * a) :
      Function.Semiconj (gaugeMap (a : ManifoldTotalSpace G P → G)) (gaugeDiffeomorph b)
        (gaugeDiffeomorph c) := fun x ↦ by
    rw [← coe_gaugeDiffeomorph a, ← Function.comp_apply (f := gaugeDiffeomorph a),
      ← Function.comp_apply (f := gaugeDiffeomorph c), ← Diffeomorph.coe_trans,
      ← Diffeomorph.coe_trans, ← gaugeDiffeomorph_mul, ← gaugeDiffeomorph_mul, h]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← mpullback_gaugeMap_inv_mpullback_gaugeMap v φ]
    exact SmoothForm.mem_diffeomorphStabilizer_mpullback_of_semiconj _ (hsemiconj (by group)) h
  · exact SmoothForm.mem_diffeomorphStabilizer_mpullback_of_semiconj _ (hsemiconj (by group)) h

end Stabilizer

/-! ### The ineffective kernel -/

variable (G P IB IG) in
/-- The **ineffective kernel** of the gauge action on connections: the gauge functions `u` with
`Φ_u^* A = A` for every connection form `A`, the intersection of their stabilizers. -/
def gaugeIneffectiveKernel : Subgroup (gaugeGroup G P IB IG) :=
  ⨅ (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (_ : IsConnectionForm A),
    gaugeStabilizer A

/-- A gauge function lies in the ineffective kernel exactly when it fixes every connection form. -/
theorem mem_gaugeIneffectiveKernel_iff {u : gaugeGroup G P IB IG} :
    u ∈ gaugeIneffectiveKernel G P IB IG ↔
      ∀ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A →
        SmoothForm.mpullback (gaugeMap u)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A = A := by
  simp only [gaugeIneffectiveKernel, Subgroup.mem_iInf, mem_gaugeStabilizer_iff]

/-- The ineffective kernel fixes every connection form. -/
theorem gaugeIneffectiveKernel_le_gaugeStabilizer
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A) :
    gaugeIneffectiveKernel G P IB IG ≤ gaugeStabilizer A :=
  iInf₂_le A hA

/-- **The ineffective kernel is normal**: it is the kernel of an action, since the gauge
transforms `Φ_v^* A` of connection forms are again connection forms, and stabilizers along a
gauge orbit are conjugate. -/
instance gaugeIneffectiveKernel_normal : (gaugeIneffectiveKernel G P IB IG).Normal where
  conj_mem _ hu v := mem_gaugeIneffectiveKernel_iff.2 fun _ hA ↦
    mem_gaugeStabilizer_iff.1 <| mem_gaugeStabilizer_mpullback_gaugeMap_iff.1 <|
      gaugeIneffectiveKernel_le_gaugeStabilizer (hA.mpullback_gaugeMap v.property) hu

/-- **A locally constant gauge function lies in the ineffective kernel.** -/
theorem mem_gaugeIneffectiveKernel_of_isLocallyConstant [FiniteDimensional ℝ EG]
    {u : gaugeGroup G P IB IG} (hu : IsLocallyConstant (u : ManifoldTotalSpace G P → G)) :
    u ∈ gaugeIneffectiveKernel G P IB IG := mem_gaugeIneffectiveKernel_iff.2 fun _ hA ↦
  hA.mpullback_gaugeMap_eq_self_of_isLocallyConstant u.property hu

/-- **The ineffective kernel of a discrete structure group is the whole gauge group**: every
smooth map into a discrete group is locally constant. -/
@[simp]
theorem gaugeIneffectiveKernel_eq_top [FiniteDimensional ℝ EG] [DiscreteTopology G] :
    gaugeIneffectiveKernel G P IB IG = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ mem_gaugeIneffectiveKernel_of_isLocallyConstant
    ((IsLocallyConstant.iff_continuous _).mpr (contMDiff_of_mem_gaugeGroup u.property).continuous)

/-- **For a structure group with zero Lie algebra, every gauge transformation acts trivially on
connections**: the connection forms take values in the zero space. Unlike
`TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_top`, this needs neither a discrete topology on
`G` nor a finite-dimensional model. -/
theorem gaugeIneffectiveKernel_eq_top_of_subsingleton [Subsingleton EG] :
    gaugeIneffectiveKernel G P IB IG = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_gaugeIneffectiveKernel_iff.2 fun _ _ ↦
    SmoothBundleForm.ext_eval₁ fun _ _ ↦ Subsingleton.elim _ _

/-! ### Locally constant gauge functions and the component stabilizer -/

/- `ContinuousMul G` follows from `LieGroup IG ∞ G` (`continuousMul_of_contMDiffMul`), which cannot
supply it as an instance; it is assumed wherever the component stabilizer is stated. -/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **Every element of the centralizer of the component stabilizer of `x₀` is the value at `x₀` of
a locally constant gauge function**, over a preconnected base. Every point `y` of the total space
has a right translate `y · a` in the connected component of `x₀`
(`TauCeti.PrincipalBundle.exists_op_smul_mem_connectedComponent`), and `u(y) = a c a⁻¹` does not
depend on the choice of `a`, because two choices differ by an element of the component
stabilizer, which commutes with `c`. This `u` is constant on the open set of points carried into
the component of `x₀` by the same `a`, and it is equivariant for the conjugation action. -/
theorem exists_mem_gaugeGroup_isLocallyConstant_apply_eq [ContinuousMul G] [PreconnectedSpace B]
    {x₀ : ManifoldTotalSpace G P} {c : G}
    (hc : c ∈ Subgroup.centralizer (componentStabilizer G x₀)) :
    ∃ u ∈ gaugeGroup G P IB IG, IsLocallyConstant u ∧ u x₀ = c := by
  have := ManifoldTotalSpace.locallyConnectedSpace G P IB IG
  -- `b c b⁻¹` only depends on `b` up to right multiplication by the component stabilizer.
  obtain ⟨u, hlc, hu⟩ := exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent
    (F := fun b ↦ b * c * b⁻¹) fun b b' hk ↦ by
      have hcomm := Subgroup.mem_centralizer_iff.mp hc _ hk
      calc b * c * b⁻¹ = b * (b⁻¹ * b' * c * (b⁻¹ * b')⁻¹) * b⁻¹ := by rw [hcomm]; group
        _ = b' * c * b'⁻¹ := by group
  refine ⟨u, mem_gaugeGroup_iff.2 ⟨hlc.contMDiff, fun g y ↦ ?_⟩, hlc, ?_⟩
  · obtain ⟨a, ha⟩ := exists_op_smul_mem_connectedComponent x₀ y
    rw [hu _ (g⁻¹ * a) (by simpa [smul_smul, ← op_mul] using ha), hu y a ha]
    group
  · simpa using hu x₀ 1 (by simpa using mem_connectedComponent)

section PositiveDimension

variable [FiniteDimensional ℝ EB] [T2Space B]

/-- **Fixing a connection and its translates forces trivial adjoint action.** Over a Hausdorff
finite-dimensional base of positive dimension, if a gauge function `u` fixes a connection form `A`
and every translate `A + a` by a tensorial one-form, then `Ad(u(x)⁻¹)` is the identity at every
point: comparing the two gauge transformation formulas gives `Ad(u⁻¹) a = a`, and the forms
`a = (π^* df) ξ` take every value of the Lie algebra. -/
theorem adjointContinuousLinearMap_inv_apply_eq_self_of_mpullback_gaugeMap_eq_self [Nontrivial EB]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG)
    (h : ∀ a ∈ adTensorialForms G P IB IG 1,
      SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu))
        (A + a) = A + a)
    (x : ManifoldTotalSpace G P) (z : GroupLieAlgebra IG G) :
    Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹ z = z := by
  -- A tensorial one-form `a = (π^* df) ξ` and a tangent vector `v` at `x` with `a(v) = z`.
  obtain ⟨a, v, ha⟩ := exists_adTensorialForms_one_apply_eq (IB := IB) (IG := IG) x z
  -- The gauge transformation formulas for `A` and for `A + a` at `(x, v)`.
  have hu' := contMDiff_of_mem_gaugeGroup hu
  have h₀ := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu' x v
  have h₁ := (hA.add_isAdTensorialForm (mem_adTensorialForms.1 a.property)
    ).mpullback_gaugeMap_apply_sub_mpullback_apply hu' x v
  have hA₀ : SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu') A = A := by
    simpa using h 0 (zero_mem _)
  rw [hA₀] at h₀
  rw [h _ a.property] at h₁
  rw [← ha]
  -- Subtracting the two formulas leaves `Ad(u(x)⁻¹) (a(v)) = a(v)`.
  have h₂ := congrArg₂ (· - ·) h₁ h₀
  simp only [Submodule.coe_add, Pi.add_apply, _root_.add_apply] at h₂
  rw [sub_sub_sub_cancel_right, add_sub_cancel_left] at h₂
  exact (h₂.trans (sub_eq_of_eq_add' (map_add (Lie.adjointContinuousLinearMap (I := IG) (u x)⁻¹)
    (A.val x ![v] : GroupLieAlgebra IG G)
    ((a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x ![v])))).symm

variable [SigmaCompactSpace B]

/-- **The ineffective kernel consists of the locally constant gauge functions**, over a Hausdorff
σ-compact finite-dimensional base of positive dimension. A gauge function fixing every connection
form acts trivially on the Lie algebra at every point
(`adjointContinuousLinearMap_inv_apply_eq_self_of_mpullback_gaugeMap_eq_self`),
so `Φ_u^* A = A + u^* θ` and `u^* θ = 0`. -/
theorem mem_gaugeIneffectiveKernel_iff_isLocallyConstant [Nontrivial EB] [FiniteDimensional ℝ EG]
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeIneffectiveKernel G P IB IG ↔ IsLocallyConstant (u : ManifoldTotalSpace G P → G) := by
  refine ⟨fun hu ↦ ?_, mem_gaugeIneffectiveKernel_of_isLocallyConstant⟩
  rw [mem_gaugeIneffectiveKernel_iff] at hu
  obtain ⟨A, hA⟩ := exists_isConnectionForm (IB := IB) (IG := IG) (G := G) (P := P)
  have hu' := contMDiff_of_mem_gaugeGroup u.property
  rw [← mpullback_leftMaurerCartanForm_eq_zero_iff hu']
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  have h := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu' x v
  rw [hu A hA] at h
  have hAd := adjointContinuousLinearMap_inv_apply_eq_self_of_mpullback_gaugeMap_eq_self hA
    u.property (fun a ha ↦ hu _ (hA.add_isAdTensorialForm (mem_adTensorialForms.1 ha))) x
    (A.val x ![v])
  -- `A(v) - (u^* θ)(v) = A(v)`, read in the fibre `EG`.
  simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply, sub_eq_self] using h.trans hAd

/-- **The values of an element of the ineffective kernel centralize the identity component**: they
lie in `C_G(G⁰)`, the kernel of the adjoint action. -/
theorem apply_mem_centralizer_connectedComponent_one_of_mem_gaugeIneffectiveKernel [Nontrivial EB]
    [FiniteDimensional ℝ EG] {u : gaugeGroup G P IB IG} (hu : u ∈ gaugeIneffectiveKernel G P IB IG)
    (x : ManifoldTotalSpace G P) :
    (u : ManifoldTotalSpace G P → G) x ∈ Subgroup.centralizer (connectedComponent (1 : G)) :=
  apply_mem_centralizer_connectedComponent_one_of_isLocallyConstant u.property
    (mem_gaugeIneffectiveKernel_iff_isLocallyConstant.mp hu) x

/-- **The ineffective kernel of a connected structure group consists of the constant central gauge
functions**, over a preconnected Hausdorff σ-compact finite-dimensional base of positive dimension:
for connected `G` the centralizer of `G⁰ = G` is the centre, so a locally constant gauge function
is constant along the fibres, hence constant. -/
theorem mem_gaugeIneffectiveKernel_iff_exists_mem_center [Nontrivial EB] [FiniteDimensional ℝ EG]
    [PreconnectedSpace G] [PreconnectedSpace B] {u : gaugeGroup G P IB IG} :
    u ∈ gaugeIneffectiveKernel G P IB IG ↔
      ∃ c ∈ Subgroup.center G, (u : ManifoldTotalSpace G P → G) = fun _ ↦ c := by
  refine ⟨fun hu ↦ ?_, fun ⟨c, _, hc⟩ ↦
    mem_gaugeIneffectiveKernel_of_isLocallyConstant (hc ▸ IsLocallyConstant.const c)⟩
  have hcen (x : ManifoldTotalSpace G P) :
      (u : ManifoldTotalSpace G P → G) x ∈ Subgroup.center G := by
    have h := apply_mem_centralizer_connectedComponent_one_of_mem_gaugeIneffectiveKernel hu x
    rwa [PreconnectedSpace.connectedComponent_eq_univ, Subgroup.centralizer_univ] at h
  obtain ⟨c, hc⟩ := exists_eq_const_of_mem_gaugeGroup_of_isLocallyConstant u.property
    (mem_gaugeIneffectiveKernel_iff_isLocallyConstant.mp hu) hcen
  rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with hP | ⟨⟨x⟩⟩
  · exact ⟨1, one_mem _, funext isEmptyElim⟩
  · exact ⟨c, congrFun hc x ▸ hcen x, hc⟩

/-- **Elements of the ineffective kernel are determined by one value**, over a preconnected
Hausdorff σ-compact finite-dimensional base of positive dimension: they are locally constant
(`TauCeti.PrincipalBundle.eq_of_isLocallyConstant_of_apply_eq`). -/
theorem eq_of_mem_gaugeIneffectiveKernel_of_apply_eq [Nontrivial EB] [FiniteDimensional ℝ EG]
    [PreconnectedSpace B] {u v : gaugeGroup G P IB IG} (hu : u ∈ gaugeIneffectiveKernel G P IB IG)
    (hv : v ∈ gaugeIneffectiveKernel G P IB IG) {x₀ : ManifoldTotalSpace G P}
    (h : (u : ManifoldTotalSpace G P → G) x₀ = (v : ManifoldTotalSpace G P → G) x₀) : u = v :=
  eq_of_isLocallyConstant_of_apply_eq (mem_gaugeIneffectiveKernel_iff_isLocallyConstant.mp hu)
    (mem_gaugeIneffectiveKernel_iff_isLocallyConstant.mp hv) h

variable (G P IB IG) in
/-- **Evaluation of the ineffective kernel at a point** `x₀` of the total space, a homomorphism to
`C_G(G⁰)`
(`apply_mem_centralizer_connectedComponent_one_of_mem_gaugeIneffectiveKernel`, in the namespace
`TauCeti.PrincipalBundle`),
as multiplication of gauge functions is pointwise. Over a preconnected base it is injective
(`TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel_injective`), so it identifies the ineffective
kernel with a subgroup of `C_G(G⁰)`. -/
def evalGaugeIneffectiveKernel [Nontrivial EB] [FiniteDimensional ℝ EG]
    (x₀ : ManifoldTotalSpace G P) :
    gaugeIneffectiveKernel G P IB IG →* Subgroup.centralizer (connectedComponent (1 : G)) where
  toFun u := ⟨((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀,
    apply_mem_centralizer_connectedComponent_one_of_mem_gaugeIneffectiveKernel u.property x₀⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of the ineffective kernel at `x₀` is the value of the gauge function at `x₀`. -/
@[simp]
theorem coe_evalGaugeIneffectiveKernel_apply [Nontrivial EB] [FiniteDimensional ℝ EG]
    (x₀ : ManifoldTotalSpace G P) (u : gaugeIneffectiveKernel G P IB IG) :
    (evalGaugeIneffectiveKernel G P IB IG x₀ u : G) =
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ :=
  (rfl)

/-- **Evaluation at a point is injective on the ineffective kernel**, over a preconnected
Hausdorff σ-compact finite-dimensional base of positive dimension. -/
theorem evalGaugeIneffectiveKernel_injective [Nontrivial EB] [FiniteDimensional ℝ EG]
    [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P) :
    Injective (evalGaugeIneffectiveKernel G P IB IG x₀) := fun u v h ↦
  Subtype.ext (eq_of_mem_gaugeIneffectiveKernel_of_apply_eq u.property v.property
    (congrArg Subtype.val h))

/-- **The values of an element of the ineffective kernel centralize the component stabilizer**:
at each point `x` they commute with every `g ∈ G` whose right translation preserves the connected
component of `x`. This refines
`apply_mem_centralizer_connectedComponent_one_of_mem_gaugeIneffectiveKernel` (in the namespace
`TauCeti.PrincipalBundle`), since the component stabilizer contains the identity component of
`G`. -/
theorem apply_mem_centralizer_componentStabilizer_of_mem_gaugeIneffectiveKernel [ContinuousMul G]
    [Nontrivial EB] [FiniteDimensional ℝ EG] {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeIneffectiveKernel G P IB IG) (x : ManifoldTotalSpace G P) :
    (u : ManifoldTotalSpace G P → G) x ∈ Subgroup.centralizer (componentStabilizer G x) :=
  apply_mem_centralizer_componentStabilizer_of_isLocallyConstant u.property
    (mem_gaugeIneffectiveKernel_iff_isLocallyConstant.mp hu) x

/-- **The values at `x₀` of the ineffective kernel are exactly the centralizer of the component
stabilizer of `x₀`**, over a preconnected Hausdorff σ-compact finite-dimensional base of positive
dimension. Such values commute with the component stabilizer
(`apply_mem_centralizer_componentStabilizer_of_mem_gaugeIneffectiveKernel`, in the namespace
`TauCeti.PrincipalBundle`), and conversely every element of that centralizer is the value of a
locally constant gauge function
(`TauCeti.PrincipalBundle.exists_mem_gaugeGroup_isLocallyConstant_apply_eq`), which lies in the
ineffective kernel. -/
theorem exists_mem_gaugeIneffectiveKernel_apply_eq_iff [ContinuousMul G] [Nontrivial EB]
    [FiniteDimensional ℝ EG] [PreconnectedSpace B] {x₀ : ManifoldTotalSpace G P} {c : G} :
    (∃ u ∈ gaugeIneffectiveKernel G P IB IG, (u : ManifoldTotalSpace G P → G) x₀ = c) ↔
      c ∈ Subgroup.centralizer (componentStabilizer G x₀) := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact apply_mem_centralizer_componentStabilizer_of_mem_gaugeIneffectiveKernel hu x₀
  obtain ⟨u, hu, hlc, rfl⟩ :=
    exists_mem_gaugeGroup_isLocallyConstant_apply_eq (IB := IB) (IG := IG) hc
  exact ⟨⟨u, hu⟩, mem_gaugeIneffectiveKernel_of_isLocallyConstant hlc, rfl⟩

/-- **The image of the ineffective kernel under evaluation at `x₀`** is the centralizer of the
component stabilizer of `x₀`, over a preconnected Hausdorff σ-compact finite-dimensional base of
positive dimension. -/
theorem range_apply_gaugeIneffectiveKernel [ContinuousMul G] [Nontrivial EB]
    [FiniteDimensional ℝ EG] [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P) :
    Set.range (fun u : gaugeIneffectiveKernel G P IB IG ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀) =
      ((Subgroup.centralizer (componentStabilizer G x₀) : Subgroup G) : Set G) := by
  ext c
  rw [SetLike.mem_coe, ← exists_mem_gaugeIneffectiveKernel_apply_eq_iff (IB := IB) (IG := IG)]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- **The range of evaluation at `x₀` on the ineffective kernel**
(`TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel`) is the centralizer of the component
stabilizer of `x₀`, as a subgroup of `C_G(G⁰)`, over a preconnected Hausdorff σ-compact
finite-dimensional base of positive dimension. -/
theorem range_evalGaugeIneffectiveKernel [ContinuousMul G] [Nontrivial EB]
    [FiniteDimensional ℝ EG] [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P) :
    (evalGaugeIneffectiveKernel G P IB IG x₀).range =
      (Subgroup.centralizer (componentStabilizer G x₀ : Set G)).subgroupOf
        (Subgroup.centralizer (connectedComponent (1 : G))) := by
  ext c
  rw [MonoidHom.mem_range, Subgroup.mem_subgroupOf, ← SetLike.mem_coe,
    ← range_apply_gaugeIneffectiveKernel (IB := IB) (IG := IG)]
  simp only [Subtype.ext_iff, coe_evalGaugeIneffectiveKernel_apply, Set.mem_range]

/-- **Evaluation at a point identifies the ineffective kernel with a closed subgroup of `G`**:
over a preconnected Hausdorff σ-compact finite-dimensional base of positive dimension and for a
Hausdorff structure group, the values at `x₀` of the ineffective kernel form the centralizer of
the component stabilizer of `x₀`, which is closed. -/
theorem isClosed_range_apply_gaugeIneffectiveKernel [ContinuousMul G] [T2Space G] [Nontrivial EB]
    [FiniteDimensional ℝ EG] [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P) :
    IsClosed (Set.range fun u : gaugeIneffectiveKernel G P IB IG ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀) := by
  rw [range_apply_gaugeIneffectiveKernel]
  exact Set.isClosed_centralizer _

/-- For a compact structure group, the values at `x₀` of the ineffective kernel form a compact
subset of `G`, since they form a closed subset
(`TauCeti.PrincipalBundle.isClosed_range_apply_gaugeIneffectiveKernel`). -/
theorem isCompact_range_apply_gaugeIneffectiveKernel [ContinuousMul G] [T2Space G]
    [CompactSpace G] [Nontrivial EB] [FiniteDimensional ℝ EG] [PreconnectedSpace B]
    (x₀ : ManifoldTotalSpace G P) :
    IsCompact (Set.range fun u : gaugeIneffectiveKernel G P IB IG ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀) :=
  (isClosed_range_apply_gaugeIneffectiveKernel x₀).isCompact

variable (G P IB IG) in
/-- **The ineffective kernel is the centralizer of the component stabilizer**: over a
preconnected Hausdorff σ-compact finite-dimensional base of positive dimension, evaluation at a
point `x₀` of the total space is a group isomorphism from the ineffective kernel onto the
centralizer of the component stabilizer of `x₀`. It is injective because elements of the
ineffective kernel are determined by one value
(`TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel_injective`), and surjective by
`TauCeti.PrincipalBundle.exists_mem_gaugeIneffectiveKernel_apply_eq_iff`. -/
def gaugeIneffectiveKernelEquivCentralizer [ContinuousMul G] [Nontrivial EB]
    [FiniteDimensional ℝ EG] [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P) :
    gaugeIneffectiveKernel G P IB IG ≃*
      Subgroup.centralizer (componentStabilizer G x₀ : Set G) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun u : gaugeIneffectiveKernel G P IB IG ↦
      (⟨((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀,
        apply_mem_centralizer_componentStabilizer_of_mem_gaugeIneffectiveKernel u.property x₀⟩ :
          Subgroup.centralizer (componentStabilizer G x₀ : Set G))) fun _ _ ↦ rfl)
    ⟨fun u v h ↦ evalGaugeIneffectiveKernel_injective (IB := IB) (IG := IG) x₀ <| Subtype.ext <| by
      rw [coe_evalGaugeIneffectiveKernel_apply, coe_evalGaugeIneffectiveKernel_apply]
      exact congrArg Subtype.val h,
      fun c ↦ by
        obtain ⟨u, hu, hc⟩ :=
          (exists_mem_gaugeIneffectiveKernel_apply_eq_iff (IB := IB) (IG := IG)).mpr c.property
        exact ⟨⟨u, hu⟩, Subtype.ext hc⟩⟩

/-- The isomorphism of the ineffective kernel with the centralizer of the component stabilizer is
evaluation at `x₀`. -/
@[simp]
theorem coe_gaugeIneffectiveKernelEquivCentralizer_apply [ContinuousMul G] [Nontrivial EB]
    [FiniteDimensional ℝ EG] [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P)
    (u : gaugeIneffectiveKernel G P IB IG) :
    (gaugeIneffectiveKernelEquivCentralizer G P IB IG x₀ u : G) =
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ := by
  rfl

/-- **Evaluation of the ineffective kernel at `x₀` is its isomorphism with the centralizer of the
component stabilizer followed by an inclusion**:
`TauCeti.PrincipalBundle.evalGaugeIneffectiveKernel` is
`TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer` followed by the inclusion of
`C_G(S)` into `C_G(G⁰)`, which holds since `G⁰ ⊆ S`
(`TauCeti.connectedComponent_one_subset_componentStabilizer`). -/
theorem evalGaugeIneffectiveKernel_eq_inclusion_comp [ContinuousMul G] [Nontrivial EB]
    [FiniteDimensional ℝ EG] [PreconnectedSpace B] (x₀ : ManifoldTotalSpace G P) :
    evalGaugeIneffectiveKernel G P IB IG x₀ =
      (Subgroup.inclusion (Subgroup.centralizer_le
        (connectedComponent_one_subset_componentStabilizer x₀))).comp
        (gaugeIneffectiveKernelEquivCentralizer G P IB IG x₀).toMonoidHom :=
  MonoidHom.ext fun _ ↦ rfl

end PositiveDimension

end TauCeti.PrincipalBundle
