/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import TauCeti.Geometry.Manifold.DifferentialForm.ExactValue
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.FiberBundle.Submersion

/-!
# The ineffective kernel of the gauge action on connections

Let `P → B` be a smooth principal `G`-bundle. Its gauge group acts on the connection forms of `P`
by pullback, `A ↦ Φ_u^* A = Ad(u⁻¹) A + u^* θ`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_apply_sub_mpullback_apply`). The
**ineffective kernel** of this action (`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`) is the
normal subgroup of the gauge functions fixing every connection form.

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
is an injective homomorphism from the ineffective kernel to `C_G(G⁰)`. Two extreme cases:

* for a discrete group `G`, every gauge function is locally constant, so the ineffective kernel is
  the whole gauge group (`TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_top`);
* for a connected group `G` over a preconnected base of positive dimension, the ineffective kernel
  consists of the constant gauge functions with value in the centre `Z(G)`
  (`TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_exists_mem_center`).

The dimension hypothesis is needed: over a point, `P` is a copy of `G`, its only connection form is
the Maurer–Cartan form, and every gauge function `g ↦ g⁻¹ c g` fixes it, whether or not it is
locally constant.

## Main definitions

* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel`: the subgroup of gauge functions fixing every
  connection form.

## Main results

* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel_normal`: the ineffective kernel is normal.
* `TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_isLocallyConstant`: over a base of
  positive dimension it consists of the locally constant gauge functions.
* `TauCeti.PrincipalBundle.eq_of_mem_gaugeIneffectiveKernel_of_apply_eq`: over a preconnected base
  its elements are determined by their value at one point.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_top`: for a discrete structure group it is
  the whole gauge group.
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

/-- Pullback along the gauge transformations of `u` and of `u⁻¹` cancel. -/
private theorem mpullback_gaugeMap_coe_inv_mpullback {F : Type*} [NormedAddCommGroup F]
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

variable (G P IB IG) in
/-- The **ineffective kernel** of the gauge action on connections: the gauge functions `u` with
`Φ_u^* A = A` for every connection form `A`. -/
def gaugeIneffectiveKernel : Subgroup (gaugeGroup G P IB IG) where
  carrier := {u | ∀ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A →
    SmoothForm.mpullback (gaugeMap u)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A = A}
  one_mem' {A} _ := by
    rw [SmoothForm.mpullback_congr _ contMDiff_id (by rw [OneMemClass.coe_one, gaugeMap_one]),
      SmoothForm.mpullback_id, LinearMap.id_apply]
  mul_mem' {u v} hu hv A hA :=
    (mpullback_gaugeMap_mul u.property (contMDiff_of_mem_gaugeGroup v.property) A).trans
      (by rw [hu A hA, hv A hA])
  inv_mem' {u} hu A hA := by
    conv_lhs => rw [← hu A hA]
    exact mpullback_gaugeMap_coe_inv_mpullback u A

/-- A gauge function lies in the ineffective kernel exactly when it fixes every connection form. -/
theorem mem_gaugeIneffectiveKernel_iff {u : gaugeGroup G P IB IG} :
    u ∈ gaugeIneffectiveKernel G P IB IG ↔
      ∀ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A →
        SmoothForm.mpullback (gaugeMap u)
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A = A :=
  Iff.rfl

/-- **The ineffective kernel is normal**: it is the kernel of an action, since the gauge
transforms `Φ_v^* A` of connection forms are again connection forms. -/
instance gaugeIneffectiveKernel_normal : (gaugeIneffectiveKernel G P IB IG).Normal where
  conj_mem u hu v A hA :=
    -- `Φ_{v u v⁻¹}^* A = Φ_{v⁻¹}^* (Φ_u^* (Φ_v^* A)) = Φ_{v⁻¹}^* (Φ_v^* A) = A`.
    (mpullback_gaugeMap_mul (v * u).property (contMDiff_of_mem_gaugeGroup v⁻¹.property) A).trans <|
      (congrArg _ ((mpullback_gaugeMap_mul v.property (contMDiff_of_mem_gaugeGroup u.property)
        A).trans (hu _ (hA.mpullback_gaugeMap v.property)))).trans
      (mpullback_gaugeMap_coe_inv_mpullback v A)

/-- **A locally constant gauge function lies in the ineffective kernel.** -/
theorem mem_gaugeIneffectiveKernel_of_isLocallyConstant [FiniteDimensional ℝ EG]
    {u : gaugeGroup G P IB IG} (hu : IsLocallyConstant (u : ManifoldTotalSpace G P → G)) :
    u ∈ gaugeIneffectiveKernel G P IB IG := fun _ hA ↦
  hA.mpullback_gaugeMap_eq_self_of_isLocallyConstant u.property hu

/-- **The ineffective kernel of a discrete structure group is the whole gauge group**: every
smooth map into a discrete group is locally constant. -/
theorem gaugeIneffectiveKernel_eq_top [FiniteDimensional ℝ EG] [DiscreteTopology G] :
    gaugeIneffectiveKernel G P IB IG = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ mem_gaugeIneffectiveKernel_of_isLocallyConstant
    ((IsLocallyConstant.iff_continuous _).mpr (contMDiff_of_mem_gaugeGroup u.property).continuous)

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
  obtain ⟨ξ, -, -, hξ, -⟩ := exists_adTensorialForms_zero_apply_eq (IB := IB) (IG := IG) x z
  obtain ⟨f, w, hfw⟩ := exists_mextDerivₗ_ofFunction_val_eq (I := IB) (proj G P x) (1 : ℝ)
  obtain ⟨v, hv⟩ :=
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x w
  set a := baseFormSMul (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) ξ
  have ha : (a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x ![v] = z := by
    have hvw : (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (![v] i)) = ![w] := by
      ext i
      fin_cases i
      simpa using hv
    rw [baseFormSMul_apply, hξ, hvw, hfw]
    exact one_smul ℝ z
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
Hausdorff σ-compact finite-dimensional base of positive dimension. The set where two of them agree
is open and closed, and it is a union of fibres, because their values on a fibre are conjugate to
their values at one point; its image in the base is therefore open and closed. -/
theorem eq_of_mem_gaugeIneffectiveKernel_of_apply_eq [Nontrivial EB] [FiniteDimensional ℝ EG]
    [PreconnectedSpace B] {u v : gaugeGroup G P IB IG} (hu : u ∈ gaugeIneffectiveKernel G P IB IG)
    (hv : v ∈ gaugeIneffectiveKernel G P IB IG) {x₀ : ManifoldTotalSpace G P}
    (h : (u : ManifoldTotalSpace G P → G) x₀ = (v : ManifoldTotalSpace G P → G) x₀) : u = v := by
  set w : gaugeGroup G P IB IG := u⁻¹ * v
  have hw : IsLocallyConstant (w : ManifoldTotalSpace G P → G) :=
    mem_gaugeIneffectiveKernel_iff_isLocallyConstant.mp (mul_mem (inv_mem hu) hv)
  -- The set `S` where `w = 1` is a union of fibres.
  set S := {x : ManifoldTotalSpace G P | (w : ManifoldTotalSpace G P → G) x = 1}
  have hS : ∀ x y, proj G P x = proj G P y → x ∈ S → y ∈ S := by
    intro x y hxy hx
    obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq hxy
    simp only [S, Set.mem_ofPred_eq, apply_op_smul_of_mem_gaugeGroup w.property] at hx ⊢
    rw [hx, mul_one, inv_mul_cancel]
  -- Its image in the preconnected base is open and closed, and contains `π(x₀)`.
  have hπ : IsOpenMap (proj G P) :=
    (FiberBundle.isOpenMap_proj G P).comp (ManifoldTotalSpace.homeomorph G P).symm.isOpenMap
  have hcompl : (proj G P '' S)ᶜ = proj G P '' Sᶜ := by
    ext b
    obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    exact ⟨fun hb ↦ ⟨x, fun hx ↦ hb ⟨x, hx, rfl⟩, rfl⟩,
      fun ⟨y, hy, hyx⟩ ⟨x', hx', hx'x⟩ ↦ hy (hS x' y (hx'x.trans hyx.symm) hx')⟩
  have hclopen : IsClopen (proj G P '' S) :=
    ⟨⟨by rw [hcompl]; exact hπ _ (hw {1}ᶜ)⟩, hπ _ (hw {1})⟩
  have hx₀ : x₀ ∈ S := by
    simp only [S, w, Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply,
      Pi.inv_apply, h, inv_mul_cancel]
  have huniv := hclopen.eq_univ ⟨_, x₀, hx₀, rfl⟩
  -- So `w = 1` everywhere.
  have hw1 : w = 1 := Subtype.ext <| funext fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := huniv.symm ▸ Set.mem_univ (proj G P x)
    exact hS y x hyx hy
  exact inv_mul_eq_one.mp hw1

end PositiveDimension

end TauCeti.PrincipalBundle
