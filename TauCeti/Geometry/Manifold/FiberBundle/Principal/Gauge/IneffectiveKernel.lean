/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Center
public import TauCeti.Geometry.Manifold.DifferentialForm.Tensoriality
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
public import TauCeti.Geometry.Manifold.FiberBundle.Submersion

/-!
# The ineffective kernel of the gauge action on connections

Let `P → B` be a smooth principal `G`-bundle, and let its gauge group
(`TauCeti.PrincipalBundle.gaugeGroup`) act on connection forms by pullback,
`A ↦ Φ_u^* A = Ad(u⁻¹) A + u^* θ`, where `Φ_u (x) = x · u(x)` and `θ` is the left Maurer–Cartan
form. The **ineffective kernel** `I_P` (`TauCeti.PrincipalBundle.ineffectiveKernel`) is the kernel
of this action: the gauge transformations fixing every connection form. It is a normal subgroup of
the gauge group.

Let `C = ker (Ad : G → Aut 𝔤)`. This kernel is the centralizer `C_G(G⁰)` of the identity component
(`TauCeti.Lie.adjointContinuousLinearMap_eq_id_iff_mem_centralizer`), which is the centre for
connected `G` and all of `G` for discrete `G`. This file identifies `I_P` with the locally
constant gauge functions with values in `C`
(`TauCeti.PrincipalBundle.mem_ineffectiveKernel_iff_isLocallyConstant`):

`u ∈ I_P ↔ u(x) ∈ C_G(G⁰) for every x, and u is locally constant`.

A locally constant gauge function with values in `C`, equivariant for conjugation,
`u (x · g) = g⁻¹ u(x) g`, is a parallel section of the flat group bundle `P ×_conj C`, on which `G`
acts through the component group `π₀ G`, because `G⁰` centralizes `C`.

* **Such gauge functions fix every connection.** If `Ad(u(x))` is the identity, then
  `Φ_u^* A = A + u^* θ`, and `u^* θ = 0` exactly when `u` is locally constant
  (`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_isLocallyConstant`).
* **Varying the connection forces `Ad(u(x)) = id`.** If `u` fixes `A` and `A + η` for a tensorial
  one-form `η`, then `Ad(u(x)⁻¹) η_x = η_x`. Tensorial one-forms take every value `c(dπ v) z` on
  a tangent vector `v`, for any real one-form `c` on the base and `z ∈ 𝔤`, so `Ad(u(x))` is the
  identity (`TauCeti.PrincipalBundle.mem_centralizer_of_mem_ineffectiveKernel`). This uses a
  connection form to start from (`TauCeti.PrincipalBundle.exists_isConnectionForm`, over a
  Hausdorff σ-compact finite-dimensional base) and a base of positive dimension. The latter is
  needed: over a zero-dimensional base every tangent vector of `P` is vertical, so there is only
  one connection form.

Over a preconnected base, evaluation at one point `x₀` of the total space is injective on `I_P`
(`TauCeti.PrincipalBundle.eq_of_mem_ineffectiveKernel_of_apply_eq`), and its values lie in `C`.
So evaluation identifies `I_P` with a subgroup of `C`: the set where two elements of `I_P` agree
is open and closed and invariant under the right action, hence is everything
(`TauCeti.PrincipalBundle.exists_eq_const_of_isLocallyConstant_of_apply_op_smul`). For a connected
structure group `C = Z(G)`, and `I_P` consists of the constant gauge functions with central values
(`TauCeti.PrincipalBundle.mem_ineffectiveKernel_iff_exists_eq_const`). For a discrete structure
group, `𝔤 = 0`, and every gauge transformation acts trivially
(`TauCeti.PrincipalBundle.ineffectiveKernel_eq_top`).

The ineffective kernel is not the stabilizer of a particular connection. For a commutative group
both are the constant gauge functions
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_exists_eq_const`), but
in general the stabilizer of a flat connection is the centralizer of its holonomy.

## Main definitions

* `TauCeti.PrincipalBundle.ineffectiveKernel`: the gauge transformations fixing every connection
  form, a normal subgroup of the gauge group.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_isLocallyConstant`: a
  gauge function with values in `C_G(G⁰)` fixes a connection form exactly when it is locally
  constant.
* `TauCeti.PrincipalBundle.mem_centralizer_of_mem_ineffectiveKernel`: the values of an element of
  the ineffective kernel lie in `C_G(G⁰)`.
* `TauCeti.PrincipalBundle.mem_ineffectiveKernel_iff_isLocallyConstant`: the ineffective kernel
  consists of the locally constant gauge functions with values in `C_G(G⁰)`.
* `TauCeti.PrincipalBundle.eq_of_mem_ineffectiveKernel_of_apply_eq`: over a preconnected base,
  elements of the ineffective kernel are determined by their value at one point.
* `TauCeti.PrincipalBundle.mem_ineffectiveKernel_iff_exists_eq_const`: for a connected structure
  group, the ineffective kernel is the group of constant gauge functions with central values.
* `TauCeti.PrincipalBundle.ineffectiveKernel_eq_top`: for a structure group with zero Lie algebra
  every gauge transformation acts trivially.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces. I*, Duke Math. J. 80
  (1995), 737–756, §§1–2.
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
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]

/-! ### The ineffective kernel -/

variable (G P IB IG) in
/-- The **ineffective kernel** `I_P` of the gauge action on connections: the gauge
transformations `u` whose automorphism `Φ_u : x ↦ x · u(x)` pulls every connection form back to
itself. It is the kernel of the action of the gauge group on the space of connections. -/
def ineffectiveKernel : Subgroup (gaugeGroup G P IB IG) where
  carrier := {u | ∀ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1,
    IsConnectionForm A →
      SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A = A}
  one_mem' A _ := mpullback_gaugeMap_eq_self_of_eq_one
    (contMDiff_of_mem_gaugeGroup (1 : gaugeGroup G P IB IG).property) (OneMemClass.coe_one _) A
  mul_mem' {u v} hu hv A hA :=
    (mpullback_gaugeMap_mul u.property (contMDiff_of_mem_gaugeGroup v.property) A).trans <| by
      rw [hu A hA, hv A hA]
  inv_mem' {u} hu A hA := by
    -- `Φ_u` fixes the connection form `Φ_{u⁻¹}^* A`, so `Φ_{u⁻¹}^* A = Φ_{u⁻¹ u}^* A = A`.
    have hu' := contMDiff_of_mem_gaugeGroup u.property
    refine (hu _ (hA.mpullback_gaugeMap u⁻¹.property)).symm.trans <|
      (mpullback_gaugeMap_mul u⁻¹.property hu' A).symm.trans <|
        mpullback_gaugeMap_eq_self_of_eq_one
          ((contMDiff_of_mem_gaugeGroup u⁻¹.property).mul hu') ?_ A
    rw [← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

/-- Membership in the ineffective kernel: `Φ_u^* A = A` for every connection form `A`. -/
theorem mem_ineffectiveKernel_iff {u : gaugeGroup G P IB IG} :
    u ∈ ineffectiveKernel G P IB IG ↔
      ∀ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A →
        SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A = A :=
  Iff.rfl

/-- The ineffective kernel is a normal subgroup of the gauge group, as the kernel of an action. -/
instance normal_ineffectiveKernel : (ineffectiveKernel G P IB IG).Normal where
  conj_mem u hu g A hA := by
    have hg := contMDiff_of_mem_gaugeGroup g.property
    have hg' := contMDiff_of_mem_gaugeGroup g⁻¹.property
    -- `Φ_{g u g⁻¹}^* A = Φ_{g⁻¹}^* Φ_u^* Φ_g^* A = Φ_{g⁻¹}^* Φ_g^* A = Φ_{g g⁻¹}^* A = A`.
    refine (mpullback_gaugeMap_mul (g * u).property hg' A).trans <|
      (congrArg (SmoothForm.mpullback _ (contMDiff_gaugeMap hg'))
        (mpullback_gaugeMap_mul g.property (contMDiff_of_mem_gaugeGroup u.property) A)).trans <|
      (congrArg (SmoothForm.mpullback _ (contMDiff_gaugeMap hg'))
        (hu _ (hA.mpullback_gaugeMap g.property))).trans <|
      (mpullback_gaugeMap_mul g.property hg' A).symm.trans <|
        mpullback_gaugeMap_eq_self_of_eq_one (hg.mul hg') ?_ A
    rw [← Subgroup.coe_mul, mul_inv_cancel, OneMemClass.coe_one]

/-- **For a structure group with zero Lie algebra, every gauge transformation acts trivially on
connections**: the connection forms take values in the zero space. This is the case of a discrete
structure group, such as a finite group, modelled on the zero space. -/
theorem ineffectiveKernel_eq_top [Subsingleton EG] : ineffectiveKernel G P IB IG = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ ↦ SmoothBundleForm.ext_eval₁ fun _ _ ↦ Subsingleton.elim _ _

/-! ### Locally constant gauge functions with values in the kernel of `Ad` -/

variable [FiniteDimensional ℝ EG]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The gauge functions with values in `C_G(G⁰)` fixing a connection**: for a smooth `u` whose
values centralize the identity component, so that `Ad(u(x))` is the identity,
`Φ_u^* A = A + u^* θ`, and `Φ_u^* A = A` exactly when `u` is locally constant. -/
theorem mpullback_gaugeMap_eq_self_iff_isLocallyConstant (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : ContMDiff (IB.prod IG) IG ∞ u)
    (hC : ∀ x, u x ∈ Subgroup.centralizer (connectedComponent (1 : G))) :
    SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A = A ↔ IsLocallyConstant u := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  rw [← mpullback_leftMaurerCartanForm_eq_zero_iff hu]
  have h (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
      (SmoothForm.mpullback (gaugeMap u) (contMDiff_gaugeMap hu) A).val x ![v] -
          (SmoothForm.mpullback u hu (leftMaurerCartanForm IG G)).val x ![v] =
        A.val x ![v] := by
    rw [hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu x v,
      (Lie.adjointContinuousLinearMap_eq_id_iff_mem_centralizer (I := IG) _).2
        (Subgroup.inv_mem _ (hC x))]
    -- The identity of `GroupLieAlgebra IG G`, applied to a value in the model space `EG`.
    rfl
  refine ⟨fun hA' ↦ SmoothBundleForm.ext_eval₁ fun x v ↦ ?_,
    fun hθ ↦ SmoothBundleForm.ext_eval₁ fun x v ↦ ?_⟩
  · have := h x v
    rw [hA', sub_eq_self] at this
    exact this
  · have := h x v
    rwa [hθ, ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply,
      sub_zero] at this

end IsConnectionForm

/-- **Locally constant gauge functions with values in `C_G(G⁰)` lie in the ineffective kernel.** -/
theorem mem_ineffectiveKernel_of_isLocallyConstant {u : gaugeGroup G P IB IG}
    (hC : ∀ x, (u : ManifoldTotalSpace G P → G) x ∈
      Subgroup.centralizer (connectedComponent (1 : G)))
    (hlc : IsLocallyConstant (u : ManifoldTotalSpace G P → G)) :
    u ∈ ineffectiveKernel G P IB IG := fun _ hA ↦
  (hA.mpullback_gaugeMap_eq_self_iff_isLocallyConstant
    (contMDiff_of_mem_gaugeGroup u.property) hC).2 hlc

/-! ### The ineffective kernel acts trivially on the Lie algebra -/

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [Nontrivial EB]

omit [FiniteDimensional ℝ EG] [SigmaCompactSpace B] in
/-- **Tensorial one-forms take every value.** At a point `x` of the total space of a principal
bundle over a base of positive dimension, for every `z` in the Lie algebra there are a tensorial
one-form `η` and a tangent vector `v` at `x` with `η_x(v) = z`: take `η = (π^* c) ξ` for a section
`ξ` of the adjoint bundle with `ξ(x) = z` and a real one-form `c` on the base with `c(dπ v) = 1`. -/
private theorem exists_adTensorialForms_one_apply_eq (x : ManifoldTotalSpace G P) (z : EG) :
    ∃ (η : adTensorialForms G P IB IG 1) (v : TangentSpace (IB.prod IG) x),
      (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x ![v] = z := by
  set b := ManifoldTotalSpace.proj G P x
  obtain ⟨ξ, -, -, hξ, -⟩ := exists_adTensorialForms_zero_apply_eq (IB := IB) (IG := IG) x z
  obtain ⟨w, hw⟩ := exists_ne (0 : EB)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
  obtain ⟨c, hc⟩ := SmoothForm.exists_val_eq (I := IB) (F := ℝ) b
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB b) ℝ (0 : Fin 1) f)
  obtain ⟨v, hv⟩ :=
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x w
  refine ⟨baseFormSMul c ξ, v, ?_⟩
  rw [baseFormSMul_apply, hc, hξ]
  convert one_smul ℝ z
  -- `ofSubsingleton ℝ _ ℝ 0 f` evaluates a one-element family at its only entry, here `dπ v`.
  exact (congrArg f hv).trans hf

omit [FiniteDimensional ℝ EG] in
/-- **The elements of the ineffective kernel act trivially on the Lie algebra**: if `Φ_u` fixes
every connection form, then `Ad(u(x)⁻¹)` is the identity at every point `x`. Indeed `Φ_u` fixes
both `A` and `A + η` for every connection form `A` and tensorial one-form `η`, so
`Ad(u(x)⁻¹) η_x = η_x`, and tensorial one-forms take every value. -/
private theorem adjointContinuousLinearMap_inv_eq_id_of_mem_ineffectiveKernel
    {u : gaugeGroup G P IB IG} (hu : u ∈ ineffectiveKernel G P IB IG)
    (x : ManifoldTotalSpace G P) :
    Lie.adjointContinuousLinearMap (I := IG) ((u : ManifoldTotalSpace G P → G) x)⁻¹ =
      ContinuousLinearMap.id ℝ (GroupLieAlgebra IG G) := by
  obtain ⟨A, hA⟩ := exists_isConnectionForm (G := G) (P := P) (IB := IB) (IG := IG)
  have hu' := contMDiff_of_mem_gaugeGroup u.property
  refine ContinuousLinearMap.ext fun z ↦ ?_
  obtain ⟨η, v, hη⟩ := exists_adTensorialForms_one_apply_eq (IB := IB) (IG := IG) x z
  have hAη := hA.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  have h₀ := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu' x v
  have h₁ := hAη.mpullback_gaugeMap_apply_sub_mpullback_apply hu' x v
  rw [hu A hA] at h₀
  rw [hu _ hAη, Submodule.coe_add, Pi.add_apply, _root_.add_apply, hη] at h₁
  -- The sum `A_x v + z` is formed in the model space `EG`, while `Ad(u(x)⁻¹)` acts on
  -- `GroupLieAlgebra IG G`, which is `EG` only by definition, so `map_add` needs `erw`.
  erw [map_add] at h₁
  rw [← h₀] at h₁
  rw [ContinuousLinearMap.id_apply]
  -- `h₁` reads `(A_x v + z) - θ = (A_x v - θ) + Ad(u(x)⁻¹) z`.
  exact add_left_cancel (h₁.symm.trans (by abel))

/-- **The values of an element of the ineffective kernel centralize the identity component**: they
lie in `C = ker (Ad) = C_G(G⁰)`. -/
theorem mem_centralizer_of_mem_ineffectiveKernel {u : gaugeGroup G P IB IG}
    (hu : u ∈ ineffectiveKernel G P IB IG) (x : ManifoldTotalSpace G P) :
    (u : ManifoldTotalSpace G P → G) x ∈ Subgroup.centralizer (connectedComponent (1 : G)) :=
  have := IG.t2Space_of_lieGroup (G := G) ∞
  (Subgroup.inv_mem_iff _).1 <|
    (Lie.adjointContinuousLinearMap_eq_id_iff_mem_centralizer (I := IG) _).1
      (adjointContinuousLinearMap_inv_eq_id_of_mem_ineffectiveKernel hu x)

/-- **The ineffective kernel of the gauge action.** Over a Hausdorff σ-compact base of positive
finite dimension, a gauge transformation fixes every connection form exactly when it is locally
constant with values in `C = ker (Ad) = C_G(G⁰)`. Such a gauge function is a parallel section of
the flat group bundle `P ×_conj C`. -/
theorem mem_ineffectiveKernel_iff_isLocallyConstant {u : gaugeGroup G P IB IG} :
    u ∈ ineffectiveKernel G P IB IG ↔
      (∀ x, (u : ManifoldTotalSpace G P → G) x ∈
          Subgroup.centralizer (connectedComponent (1 : G))) ∧
        IsLocallyConstant (u : ManifoldTotalSpace G P → G) := by
  refine ⟨fun hu ↦ ⟨mem_centralizer_of_mem_ineffectiveKernel hu, ?_⟩,
    fun h ↦ mem_ineffectiveKernel_of_isLocallyConstant h.1 h.2⟩
  obtain ⟨A, hA⟩ := exists_isConnectionForm (G := G) (P := P) (IB := IB) (IG := IG)
  exact (hA.mpullback_gaugeMap_eq_self_iff_isLocallyConstant
    (contMDiff_of_mem_gaugeGroup u.property)
    (mem_centralizer_of_mem_ineffectiveKernel hu)).1 (hu A hA)

/-- **Evaluation at a point is injective on the ineffective kernel**, over a preconnected base:
two elements of the ineffective kernel agreeing at one point are equal. The set where they agree is
open and closed, as both are locally constant, and invariant under the right action, as both are
equivariant for conjugation; so it is the whole total space. Hence evaluation at `x₀` identifies
the ineffective kernel with a subgroup of `C_G(G⁰)`
(`TauCeti.PrincipalBundle.mem_centralizer_of_mem_ineffectiveKernel`). -/
theorem eq_of_mem_ineffectiveKernel_of_apply_eq [PreconnectedSpace B] {u v : gaugeGroup G P IB IG}
    (hu : u ∈ ineffectiveKernel G P IB IG) (hv : v ∈ ineffectiveKernel G P IB IG)
    {x₀ : ManifoldTotalSpace G P}
    (h : (u : ManifoldTotalSpace G P → G) x₀ = (v : ManifoldTotalSpace G P → G) x₀) : u = v := by
  have hu' := (mem_ineffectiveKernel_iff_isLocallyConstant.1 hu).2
  have hv' := (mem_ineffectiveKernel_iff_isLocallyConstant.1 hv).2
  -- The agreement predicate is locally constant and invariant under the right action.
  have hinv (g : G) (x : ManifoldTotalSpace G P) :
      ((u : ManifoldTotalSpace G P → G) (op g • x) = (v : ManifoldTotalSpace G P → G) (op g • x)) =
        ((u : ManifoldTotalSpace G P → G) x = (v : ManifoldTotalSpace G P → G) x) := by
    simp only [apply_op_smul_of_mem_gaugeGroup u.property,
      apply_op_smul_of_mem_gaugeGroup v.property, mul_left_inj, mul_right_inj]
  obtain ⟨c, hc⟩ := exists_eq_const_of_isLocallyConstant_of_apply_op_smul
    (f := fun x ↦ (u : ManifoldTotalSpace G P → G) x = (v : ManifoldTotalSpace G P → G) x)
    (hu'.comp₂ hv' (· = ·)) hinv
  refine Subtype.ext (funext fun x ↦ ?_)
  have hx := congrFun hc x
  have hx₀ := congrFun hc x₀
  simp only [eq_iff_iff] at hx hx₀
  exact hx.2 (hx₀.1 h)

/-- **The ineffective kernel for a connected structure group**: over a preconnected base, it is the
group of constant gauge functions whose value lies in the centre of `G`. -/
theorem mem_ineffectiveKernel_iff_exists_eq_const [PreconnectedSpace G] [PreconnectedSpace B]
    {u : gaugeGroup G P IB IG} :
    u ∈ ineffectiveKernel G P IB IG ↔
      ∃ c ∈ Subgroup.center G, (u : ManifoldTotalSpace G P → G) = fun _ ↦ c := by
  have hC : Subgroup.centralizer (connectedComponent (1 : G)) = Subgroup.center G := by
    rw [PreconnectedSpace.connectedComponent_eq_univ, Subgroup.centralizer_univ]
  rw [mem_ineffectiveKernel_iff_isLocallyConstant, hC]
  refine ⟨fun ⟨hc, hlc⟩ ↦ ?_, ?_⟩
  · -- A gauge function with central values is invariant under the right action.
    obtain ⟨c, hc'⟩ := exists_eq_const_of_isLocallyConstant_of_apply_op_smul hlc fun g x ↦ by
      rw [apply_op_smul_of_mem_gaugeGroup u.property, mul_assoc,
        ← Subgroup.mem_center_iff.1 (hc x) g, inv_mul_cancel_left]
    rcases isEmpty_or_nonempty (ManifoldTotalSpace G P) with hP | ⟨⟨x⟩⟩
    · exact ⟨1, Subgroup.one_mem _, funext fun x ↦ isEmptyElim x⟩
    · exact ⟨c, by simpa only [hc'] using hc x, hc'⟩
  · rintro ⟨c, hc, hu⟩
    exact ⟨fun _ ↦ hu ▸ hc, hu ▸ IsLocallyConstant.const c⟩

end TauCeti.PrincipalBundle
