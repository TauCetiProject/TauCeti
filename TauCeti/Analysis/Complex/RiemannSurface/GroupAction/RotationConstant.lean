/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
public import TauCeti.RepresentationTheory.Charpoly
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.GroupAction.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Rotation constants of a holomorphic group action

Let a group `G` act by holomorphic maps on a Riemann surface `X`, and let `x : X`. The tangent
space `T_x X` is a complex line, so an element `g` of the stabilizer of `x` acts on it by
multiplication by a nonzero complex number, the **rotation constant** of `g` at `x`.

If the stabilizer is finite, there is a holomorphic coordinate `e` centred at `x`, with values in a
disc, in which every `g` in the stabilizer is the rotation `z ↦ ζ z` by its rotation constant `ζ`.
For a faithful action on a connected Hausdorff surface the rotation constants embed a finite
stabilizer in `ℂˣ`, so the stabilizer is cyclic, and the rotation constant of `g` is a primitive
root of unity of order the order of `g`.

Holomorphy of the action is the class `ContMDiffConstSMul 𝓘(ℂ) 1 G X`.

## Main definitions

* `TauCeti.RiemannSurface.rotationConstant`: the character of the stabilizer of `x` by which it
  acts on `T_x X`.

## Main results

* `TauCeti.RiemannSurface.mfderiv_smul_apply`: the derivative at `x` of the action of `g` is
  multiplication by its rotation constant.
* `TauCeti.RiemannSurface.rotationConstant_eq_of_eventually_eq_mul`: if `g` is multiplication by
  `c` in some holomorphic coordinate near `x`, then `c` is its rotation constant.
* `TauCeti.RiemannSurface.rotationConstant_stabilizerEquivStabilizer`: the rotation constants
  at `x` and `h • x` correspond under conjugation by `h`.
* `TauCeti.RiemannSurface.exists_linearizingChart`: the linearizing coordinate at `x`.
* `TauCeti.RiemannSurface.rotationConstant_injective`,
  `TauCeti.RiemannSurface.isCyclic_stabilizer`,
  `TauCeti.RiemannSurface.isPrimitiveRoot_rotationConstant`: for a faithful action on a connected
  Hausdorff surface, a finite stabilizer embeds in `ℂˣ`, is cyclic, and has rotation constants of
  exact order.

## References

* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Section III.7.
* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, AMS,
  1995, Chapter III, §3.
-/

public section

open MulAction TauCeti.MulAction Set Filter Topology IsManifold
open scoped Manifold ContDiff

namespace TauCeti.RiemannSurface

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ChartedSpace ℂ X]
  [ContMDiffConstSMul 𝓘(ℂ) 1 G X]

/-- The elements of a stabilizer act by maps differentiable at the fixed point. -/
private theorem mdifferentiableAt_smul (x : X) :
    ∀ g ∈ stabilizer G x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : X ↦ g • y) x := fun g _ ↦
  (ContMDiffConstSMul.mdifferentiable_const_smul one_ne_zero g).mdifferentiableAt

/-- The **rotation constant** at `x` of an element of the stabilizer of `x`, for a holomorphic
action on a Riemann surface: the nonzero complex number by which it acts on the complex line
`T_x X`, see `TauCeti.RiemannSurface.mfderiv_smul_apply`. It is defined as the determinant character
of the tangent representation. -/
noncomputable def rotationConstant (x : X) : stabilizer G x →* ℂˣ :=
  (tangentRepresentation (mdifferentiableAt_smul x)).toRepresentation.detChar

/-- The tangent representation at `x` is multiplication by the rotation constants. -/
private theorem tangentRepresentation_apply_eq_smul (x : X) (g : stabilizer G x)
    (v : TangentSpace 𝓘(ℂ) x) :
    tangentRepresentation (mdifferentiableAt_smul x) g v = (rotationConstant x g : ℂ) • v := by
  -- The tangent space at a point of a manifold modelled on `ℂ` is `ℂ` by definition.
  have h : Module.finrank ℂ (TangentSpace 𝓘(ℂ) x) = 1 := Module.finrank_self ℂ
  rw [rotationConstant, ← ContRepresentation.toRepresentation_apply]
  exact Representation.apply_eq_detChar_smul_of_finrank_le_one _ h.le g v

/-- The derivative at `x` of the action of an element of the stabilizer of `x` is multiplication by
its rotation constant. -/
theorem mfderiv_smul_apply (x : X) (g : stabilizer G x) (v : TangentSpace 𝓘(ℂ) x) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun y : X ↦ (g : G) • y) x v = (rotationConstant x g : ℂ) • v := by
  rw [← tangentRepresentation_apply_eq_smul, tangentRepresentation_apply]
  -- The two sides are vectors of `T_{g • x} X` and of `T_x X`, and `g • x = x`.
  rfl

/-- If the action of `g` is `ℂ`-linear near its fixed point `x` in a holomorphic chart `e`, it is
there multiplication by the rotation constant of `g`. -/
private theorem linear_apply_eq_rotationConstant_mul {x : X} {e : OpenPartialHomeomorph X ℂ}
    (he : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ)) (hxe : x ∈ e.source) (g : stabilizer G x) (σ : ℂ →L[ℂ] ℂ)
    (hσ : ∀ᶠ z in 𝓝 x, e ((g : G) • z) = σ (e z)) (v : ℂ) :
    σ v = rotationConstant x g * v := by
  -- Differentiate `e ∘ g = σ ∘ e` at `x`.
  have hev : e ∘ (fun y : X ↦ (g : G) • y) =ᶠ[𝓝 x] σ ∘ e := hσ
  obtain ⟨w, rfl⟩ := (he.mfderiv_bijective hxe).2 v
  rw [← (mdifferentiableAt_smul x g g.property
    ).mfderiv_apply_mfderiv_of_apply_eq_self_of_eventuallyEq g.property hev w]
  -- `mfderiv_smul_apply` is a statement in `T_{g • x} X`, while `mfderiv e x` is applied in
  -- `T_x X`. The two spaces agree only up to unfolding `g • x = x`, so `rw` cannot be used here.
  exact (congrArg _ (mfderiv_smul_apply x g w)).trans ((map_smul _ _ _).trans (smul_eq_mul _ _))

/-- **Recognizing the rotation constant.** If the action of `g` is multiplication by `c` near its
fixed point `x` in some holomorphic coordinate `e`, then `c` is the rotation constant of `g` at
`x`. -/
theorem rotationConstant_eq_of_eventually_eq_mul {x : X} {e : OpenPartialHomeomorph X ℂ}
    (he : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ)) (hxe : x ∈ e.source) (g : stabilizer G x) {c : ℂ}
    (hc : ∀ᶠ z in 𝓝 x, e ((g : G) • z) = c * e z) : (rotationConstant x g : ℂ) = c := by
  have h := linear_apply_eq_rotationConstant_mul he hxe g (c • ContinuousLinearMap.id ℂ ℂ)
    (by simpa using hc) 1
  simpa using h.symm

/-- **Conjugation of rotation constants along an orbit.** The rotation constant of `g` at `x` is
the rotation constant of `h * g * h⁻¹` at `h • x`. -/
@[simp]
theorem rotationConstant_stabilizerEquivStabilizer (x : X) (h : G) (g : stabilizer G x) :
    rotationConstant (h • x) (stabilizerEquivStabilizer rfl g) = rotationConstant x g := by
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace 𝓘(ℂ) x)
  have h1 := congr($(mfderiv_smul_comp_tangentRepresentation (h := h)
    (mdifferentiableAt_smul x) (mdifferentiableAt_smul (h • x)) g) v)
  simp only [ContinuousLinearMap.comp_apply, tangentRepresentation_apply_eq_smul, map_smul] at h1
  have h0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun y : X ↦ h • y) x v ≠ 0 := fun h0 ↦ hv
    (ContMDiffConstSMul.injective_mfderiv_const_smul (I := 𝓘(ℂ)) (n := 1) one_ne_zero h x
      (h0.trans (map_zero _).symm))
  exact Units.ext (smul_left_injective ℂ h0 h1).symm

section Finite

variable {x : X} [Finite (stabilizer G x)]

/-- If the stabilizer of `x` is finite, the rotation constant of `g` at `x` is `1` exactly when `g`
acts as the identity near `x`. -/
theorem rotationConstant_eq_one_iff (g : stabilizer G x) :
    rotationConstant x g = 1 ↔ (g : G) ∈ germKernel G x := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  rw [← tangentRepresentation_eq_one_iff (I := 𝓘(ℂ)) (fun g _ ↦ contMDiff_const_smul g x) g,
    ← Units.val_inj, Units.val_one]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ ?_⟩
  · rw [tangentRepresentation_apply_eq_smul, h, one_smul, one_apply_eq_self]
  · obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace 𝓘(ℂ) x)
    refine smul_left_injective ℂ hv ?_
    simp only [← tangentRepresentation_apply_eq_smul, h, one_apply_eq_self, one_smul]

/-- If the stabilizer of `x` is finite, the kernel of the rotation constants at `x` consists of the
elements acting as the identity near `x`. -/
theorem ker_rotationConstant :
    (rotationConstant x : stabilizer G x →* ℂˣ).ker =
      (germKernel G x).subgroupOf (stabilizer G x) := by
  ext g
  rw [MonoidHom.mem_ker, rotationConstant_eq_one_iff, Subgroup.mem_subgroupOf]

/-- If the stabilizer of `x` is finite, the number of rotation constants at `x`, times the number of
elements acting as the identity near `x`, is the order of the stabilizer. -/
theorem card_range_rotationConstant_mul_card_germKernel :
    Nat.card (rotationConstant x : stabilizer G x →* ℂˣ).range * Nat.card (germKernel G x) =
      Nat.card (stabilizer G x) := by
  rw [← Subgroup.card_ker_mul_card_range (rotationConstant x), ker_rotationConstant, mul_comm,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (germKernel_le_stabilizer x)).toEquiv]

/-- **The linearizing coordinate.** For a holomorphic action on a Riemann surface with finite
stabilizer at `x`, every neighbourhood `s` of `x` contains the domain of a holomorphic chart `e`
centred at `x`, with image a disc, whose domain is invariant under the stabilizer and in which every
element of the stabilizer is the rotation by its rotation constant. -/
theorem exists_linearizingChart [IsManifold 𝓘(ℂ) 1 X] {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ e ∈ maximalAtlas 𝓘(ℂ) 1 X, ∃ r : ℝ, 0 < r ∧ x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ s ∧
      e.target = Metric.ball 0 r ∧ ∀ g : stabilizer G x, ∀ z ∈ e.source,
        (g : G) • z ∈ e.source ∧ e ((g : G) • z) = rotationConstant x g * e z := by
  have hC1 (g : stabilizer G x) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 fun y : X ↦ g • y :=
    contMDiff_const_smul (g : G)
  obtain ⟨σ, e, hxe, hex, he, hes, hσ, -⟩ :=
    exists_equivariant_contMDiff_chart hC1 le_rfl fun g ↦ g.property
  have heA : e ∈ maximalAtlas 𝓘(ℂ) 1 X := e.mem_maximalAtlas_of_contMDiffOn he hes
  have hx0 : e.symm 0 = x := hex ▸ e.left_inv hxe
  have h0 : (0 : ℂ) ∈ e.target := hex ▸ e.map_source hxe
  have hrot (g : stabilizer G x) (v : ℂ) : σ g v = rotationConstant x g * v :=
    linear_apply_eq_rotationConstant_mul
      ⟨he.mdifferentiableOn one_ne_zero, hes.mdifferentiableOn one_ne_zero⟩ hxe g (σ g)
      (mem_of_superset (e.open_source.mem_nhds hxe) fun z hz ↦ (hσ g z hz).2) v
  -- Shrink the target of `e` to a disc.
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds h0)
    ((e.continuousAt_symm h0).preimage_mem_nhds (hx0.symm ▸ hs)))
  have hopen : IsOpen (e.source ∩ e ⁻¹' Metric.ball 0 r) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  have hsource : (e.restr (e.source ∩ e ⁻¹' Metric.ball 0 r)).source =
      e.source ∩ e ⁻¹' Metric.ball 0 r := by
    rw [e.restr_source' _ hopen, inter_eq_right.2 inter_subset_left]
  refine ⟨e.restr (e.source ∩ e ⁻¹' Metric.ball 0 r),
    restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ)) heA hopen, r, hr, ?_, hex, ?_, ?_, ?_⟩
  · rw [hsource]
    exact ⟨hxe, by simpa [hex] using hr⟩
  · rintro z hz
    rw [hsource] at hz
    simpa [e.left_inv hz.1] using (hball hz.2).2
  · rw [← OpenPartialHomeomorph.image_source_eq_target, hsource]
    exact (e.image_source_inter_eq' _).trans <| (e.target_inter_inv_preimage_preimage _).trans <|
      inter_eq_right.2 fun w hw ↦ (hball hw).1
  · intro g z hz
    rw [hsource] at hz ⊢
    obtain ⟨h1, h2⟩ := hσ g z hz.1
    have hnorm : ‖(rotationConstant x g : ℂ)‖ = 1 :=
      (((Units.coeHom ℂ).comp (rotationConstant x)).isOfFinOrder
        (isOfFinOrder_of_finite g)).norm_eq_one
    have h3 := h2.trans (hrot g _)
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [mem_preimage, mem_ball_zero_iff]
    exact (congrArg norm h3).trans_lt (by simpa [hnorm] using hz.2)

end Finite

section Faithful

variable [T2Space X] [PreconnectedSpace X] [FaithfulSMul G X]

/-- For a faithful holomorphic action on a connected Hausdorff Riemann surface, a finite
stabilizer embeds in `ℂˣ` through its rotation constants. -/
theorem rotationConstant_injective (x : X) [Finite (stabilizer G x)] :
    Function.Injective (rotationConstant x : stabilizer G x →* ℂˣ) := by
  have := ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) (Γ := G) (M := X) 1
  refine fun g g' h ↦ injective_tangentRepresentation (I := 𝓘(ℂ))
    (fun g _ ↦ contMDiff_const_smul g) (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [tangentRepresentation_apply_eq_smul, tangentRepresentation_apply_eq_smul, h]

/-- **Stabilizers are cyclic.** For a faithful holomorphic action on a connected Hausdorff Riemann
surface, every finite stabilizer is cyclic. -/
theorem isCyclic_stabilizer (x : X) [Finite (stabilizer G x)] : IsCyclic (stabilizer G x) :=
  isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp (rotationConstant x))
    (Units.val_injective.comp (rotationConstant_injective x))

/-- For a faithful holomorphic action on a connected Hausdorff Riemann surface, the rotation
constant of an element `g` of a finite stabilizer is a primitive root of unity of order the order of
`g`. In particular, the rotation constant of a generator is a primitive `m`-th root of unity for the
order `m` of the stabilizer. -/
theorem isPrimitiveRoot_rotationConstant (x : X) [Finite (stabilizer G x)] (g : stabilizer G x) :
    IsPrimitiveRoot (rotationConstant x g : ℂ) (orderOf g) := by
  rw [IsPrimitiveRoot.coe_units_iff, ← orderOf_injective _ (rotationConstant_injective x) g]
  exact IsPrimitiveRoot.orderOf _

end Faithful

end TauCeti.RiemannSurface
