/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Associated.Equiv
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# The gauge group acting on an associated vector bundle

Let `P → B` be a smooth principal `G`-bundle and let `G` act continuously and linearly on a normed
space `F`. A gauge transformation, a smooth map `u : P → G` with `u (p · g) = g⁻¹ u(p) g`
(`TauCeti.PrincipalBundle.gaugeGroup`), is the automorphism `Φ_u : p ↦ p · u(p)` of `P`
(`TauCeti.PrincipalBundle.gaugeEquiv`). Like every equivalence of principal bundles it induces a
fibrewise continuous linear automorphism of the associated vector bundle `V = P ×_G F`,

`ρ(u) [p, v] = [p · u(p), v] = [p, u(p) v]`

(`TauCeti.AssociatedBundle.gaugeAction`, `TauCeti.AssociatedBundle.gaugeAction_mk`). It is well
defined because `u(p · g) g⁻¹ v = g⁻¹ u(p) v`. Since `Φ_{u v} = Φ_u ∘ Φ_v`, this is a left action:
`u ↦ ρ(u)` is a group homomorphism into the automorphisms of each fibre. Read on the equivariant
function `f : P → F` of a section, `f(p · g) = g⁻¹ f(p)`, it is
`ρ(u) f = u f = f ∘ Φ_{u⁻¹} = (Φ_{u⁻¹})^* f`, the left action by inverse pullback
(`TauCeti.AssociatedBundle.sectionFunction_gaugeAction`,
`TauCeti.AssociatedBundle.sectionFunction_gaugeAction_eq_sectionFunction_gaugeEquiv_inv`).

The action preserves the regularity of sections: in the preferred chart at `x` the gauge transform
of a section with coordinate `w` has coordinate `y ↦ u(s₀ y) • w y`, with `s₀` the preferred
local section of `P` at `x`, so differentiable sections and `C^n` sections are carried to sections
of the same kind (`MDifferentiableAt.associatedBundleGaugeAction`,
`ContMDiff.associatedBundleGaugeAction`). Its compatibility with the covariant derivatives induced
by connection forms is proved in
`TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge.Basic`.

If `G` acts freely on the nonzero vectors of `F`, a gauge transformation fixing a nonzero vector
`[p, v]` has `u(p) = 1` (`TauCeti.AssociatedBundle.apply_eq_one_of_gaugeAction_eq_self`). For a
commutative `G` over a preconnected base, the gauge transformations fixing a connection form are
the constant ones, so a gauge transformation fixing a connection form and a nonzero vector is `1`
(`TauCeti.AssociatedBundle.eq_one_of_mpullback_gaugeMap_eq_self_of_gaugeAction_eq_self`): this is
the triviality of the stabilizer of an irreducible configuration `(A, ψ)`, `ψ ≢ 0`, of abelian
gauge theory.

## Main definitions

* `TauCeti.AssociatedBundle.gaugeAction`: the action `ρ(u)` of the gauge group on the fibres of
  `P ×_G F`, as a group homomorphism into their continuous linear automorphisms.

## Main results

* `TauCeti.AssociatedBundle.gaugeAction_mk`: `ρ(u) [p, v] = [p, u(p) v]`.
* `TauCeti.AssociatedBundle.sectionFunction_gaugeAction_eq_sectionFunction_gaugeEquiv_inv`: on
  equivariant functions the action is the inverse pullback `f ↦ f ∘ Φ_{u⁻¹}`.
* `TauCeti.AssociatedBundle.eq_one_of_mpullback_gaugeMap_eq_self_of_gaugeAction_eq_self`: for a
  commutative group acting freely on the nonzero vectors of `F`, over a preconnected base, a gauge
  transformation fixing a connection form and a nonzero vector of `P ×_G F` is `1`.
* `MDifferentiableAt.associatedBundleGaugeAction`, `ContMDiffAt.associatedBundleGaugeAction`,
  `ContMDiff.associatedBundleGaugeAction`: the action preserves differentiable and `C^n` sections.
* `TauCeti.AssociatedBundle.contMDiff_gaugeAction`: `ρ(u)` is a `C^n` bundle endomorphism.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 (the gauge group and its action on associated bundles).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equation (1.8).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-! ### The action on the fibres -/

section Action

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [DistribMulAction G F] [SMulCommClass G 𝕜 F]
  [ContinuousSMul G F]

variable (𝕜 F) in
/-- The **gauge action on an associated vector bundle**: a gauge transformation `u` acts on the
fibre of `P ×_G F` over `b` by the continuous linear automorphism `ρ(u) [p, v] = [p · u(p), v]`
induced by the automorphism `Φ_u` of `P`, which is `[p, v] ↦ [p, u(p) v]`
(`TauCeti.AssociatedBundle.gaugeAction_mk`). This is a left action of the gauge group. -/
def gaugeAction (b : B) :
    gaugeGroup G P IB IG →* (AssociatedBundle G P F b ≃L[𝕜] AssociatedBundle G P F b) where
  toFun u := (gaugeEquiv u).associatedContinuousLinearEquiv 𝕜 F b
  map_one' := by
    rw [gaugeEquiv_one, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_refl]
    rfl
  map_mul' u v := by
    rw [gaugeEquiv_mul, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_trans]
    rfl

/-- The gauge action of `u` is the automorphism of the associated bundle induced by the
equivalence `Φ_u` of principal bundles. -/
theorem gaugeAction_apply (b : B) (u : gaugeGroup G P IB IG) :
    gaugeAction 𝕜 F b u = (gaugeEquiv u).associatedContinuousLinearEquiv 𝕜 F b :=
  (rfl)

/-- The gauge action moves the frame: `ρ(u) [p, v] = [p · u(p), v]`. -/
theorem gaugeAction_mk_eq_mk_op_smul (u : gaugeGroup G P IB IG) {b : B} (p : P b) (v : F) :
    gaugeAction 𝕜 F b u (mk G p v) =
      mk G (op ((u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)) • p)
        v := by
  rw [gaugeAction_apply, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    gaugeEquiv_toEquiv_apply]

/-- **The gauge action in a frame**: `ρ(u) [p, v] = [p, u(p) v]`. -/
@[simp]
theorem gaugeAction_mk (u : gaugeGroup G P IB IG) {b : B} (p : P b) (v : F) :
    gaugeAction 𝕜 F b u (mk G p v) =
      mk G p ((u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) • v) := by
  rw [gaugeAction_mk_eq_mk_op_smul, mk_smul]

/-- **The gauge action on equivariant functions**: the function of frames of the gauge transform of
a section `σ` is `p ↦ u(p) f(p)`, where `f` is the function of frames of `σ`
(`TauCeti.AssociatedBundle.sectionFunction`). -/
theorem sectionFunction_gaugeAction (u : gaugeGroup G P IB IG) (σ : ∀ b, AssociatedBundle G P F b)
    {b : B} (p : P b) :
    sectionFunction (fun b ↦ gaugeAction 𝕜 F b u (σ b)) ⟨b, p⟩ =
      (u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) •
        sectionFunction σ ⟨b, p⟩ := by
  rw [sectionFunction_eq_iff, ← gaugeAction_mk (𝕜 := 𝕜), mk_sectionFunction]

/-- **The gauge action is the inverse pullback on equivariant functions**: the function of frames
of the gauge transform of `σ` is `f ∘ Φ_{u⁻¹}`, where `f` is the function of frames of `σ` and
`Φ_{u⁻¹} (p) = p · u(p)⁻¹`. -/
theorem sectionFunction_gaugeAction_eq_sectionFunction_gaugeEquiv_inv (u : gaugeGroup G P IB IG)
    (σ : ∀ b, AssociatedBundle G P F b) {b : B} (p : P b) :
    sectionFunction (fun b ↦ gaugeAction 𝕜 F b u (σ b)) ⟨b, p⟩ =
      sectionFunction σ ⟨b, (gaugeEquiv u⁻¹).toEquiv b p⟩ := by
  rw [sectionFunction_gaugeAction, gaugeEquiv_toEquiv_apply, sectionFunction_smul,
    Subgroup.coe_inv, Pi.inv_apply, inv_inv]

/-- **A gauge transformation fixing a nonzero vector.** If `G` acts freely on the nonzero vectors
of `F` and `ρ(u)` fixes a nonzero vector of the fibre over `b`, then `u(p) = 1` at every frame `p`
over `b`: writing the vector as `[p, v]`, the gauge transform is `[p, u(p) v]`, so `u(p) v = v`. -/
theorem apply_eq_one_of_gaugeAction_eq_self (hfree : ∀ (g : G) (v : F), v ≠ 0 → g • v = v → g = 1)
    (u : gaugeGroup G P IB IG) {b : B} {w : AssociatedBundle G P F b} (hw : w ≠ 0)
    (h : gaugeAction 𝕜 F b u w = w) (p : P b) :
    (u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) = 1 := by
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) p).2 w
  refine hfree _ v (fun hv ↦ hw (by rw [hv, mk_zero])) ?_
  rw [gaugeAction_mk] at h
  exact (mk_bijective p).1 h

/-- **The stabilizer of an irreducible configuration is trivial.** Let `G` be commutative, acting
freely on the nonzero vectors of `F`, as the circle acts on a complex vector space, over a
preconnected base. A gauge transformation fixing a connection form `A` is constant
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_eq_self_iff_exists_eq_const`), so if
it also fixes a nonzero vector of `P ×_G F` it is `1`. The constant gauge transformations fix
`A` and the zero section, so the stabilizer of a configuration `(A, 0)` is the group `G` of
constants. -/
theorem eq_one_of_mpullback_gaugeMap_eq_self_of_gaugeAction_eq_self [IsManifold IB ∞ B]
    [ContMDiffFiberBundle ∞ G P IB IG] [IsMulCommutative G] [PreconnectedSpace B]
    (hfree : ∀ (g : G) (v : F), v ≠ 0 → g • v = v → g = 1)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG)
    (hAu : SmoothForm.mpullback (gaugeMap u)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) A = A)
    {b : B} {w : AssociatedBundle G P F b} (hw : w ≠ 0) (h : gaugeAction 𝕜 F b u w = w) :
    u = 1 := by
  obtain ⟨p, -, -⟩ := exists_mk (G := G) w
  exact Subtype.ext (hA.eq_one_of_mpullback_gaugeMap_eq_self u.property hAu
    (apply_eq_one_of_gaugeAction_eq_self hfree u hw h p))

end Action

/-! ### The action on differentiable and smooth sections -/

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DistribMulAction G F]
  [SMulCommClass G ℝ F] [ContinuousSMul G F]

/-- In the preferred chart at `x`, the gauge transform of a section has coordinate
`u(s₀ y) • w y` near `x`, where `w` is the coordinate of the section and `s₀` the preferred section
of `P` at `x`. -/
private theorem eventually_trivializationAt_gaugeAction_snd (u : gaugeGroup G P IB IG)
    (σ : ∀ y, AssociatedBundle G P F y) (x : B) :
    ∀ᶠ y in 𝓝 x, (trivializationAt F (AssociatedBundle G P F) x
        ⟨y, gaugeAction ℝ F y u (σ y)⟩).2 =
      (u : ManifoldTotalSpace G P → G) (preferredSection G P x y) •
        (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2 := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt G P x)] with y hy
  conv_lhs => rw [← mk_symm_one_trivializationAt_snd hy (σ y)]
  rw [gaugeAction_mk, trivializationAt_mk_snd hy, (trivializationAt G P x).apply_mk_symm hy,
    one_smul, preferredSection_def]

/-- **Gauge transformations preserve differentiable sections**: if a section `σ` of `P ×_G F` is
differentiable at `x`, so is its gauge transform `y ↦ ρ(u) (σ y)`. -/
theorem _root_.MDifferentiableAt.associatedBundleGaugeAction [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
    (u : gaugeGroup G P IB IG) {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (gaugeAction ℝ F y u (σ y))) x := by
  have hw : MDifferentiableAt IB 𝓘(ℝ, F)
      (fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2) x :=
    (mdifferentiableAt_section_iff IB σ).1 hσ
  have hact : MDifferentiableAt (IG.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (fun p : G × F ↦ p.1 • p.2)
      ((u : ManifoldTotalSpace G P → G) (preferredSection G P x x),
        (trivializationAt F (AssociatedBundle G P F) x ⟨x, σ x⟩).2) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, F)) (n := 1)).mdifferentiableAt
      one_ne_zero
  have hu : MDifferentiableAt IB IG
      (fun y ↦ (u : ManifoldTotalSpace G P → G) (preferredSection G P x y)) x :=
    ((contMDiff_of_mem_gaugeGroup u.property) _).mdifferentiableAt (by simp) |>.comp x
      (mdifferentiableAt_preferredSection x)
  have h : MDifferentiableAt IB 𝓘(ℝ, F) (fun y ↦ (u : ManifoldTotalSpace G P → G)
      (preferredSection G P x y) • (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2) x :=
    hact.comp x (hu.prodMk hw)
  exact (mdifferentiableAt_section_iff IB _).2
    (h.congr_of_eventuallyEq (eventually_trivializationAt_gaugeAction_snd u σ x))

/-- **Gauge transformations preserve `C^n` sections at a point**: if a section `σ` of `P ×_G F` is
`C^n` at `x`, so is its gauge transform `y ↦ ρ(u) (σ y)`. -/
theorem _root_.ContMDiffAt.associatedBundleGaugeAction {n : ℕ∞} [ContMDiffSMul IG 𝓘(ℝ, F) n G F]
    (u : gaugeGroup G P IB IG) {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) x) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F y (gaugeAction ℝ F y u (σ y))) x := by
  have hw : ContMDiffAt IB 𝓘(ℝ, F) n
      (fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2) x :=
    (contMDiffAt_section_iff x).1 hσ
  have hu : ContMDiffAt IB IG n
      (fun y ↦ (u : ManifoldTotalSpace G P → G) (preferredSection G P x y)) x :=
    ((contMDiff_of_mem_gaugeGroup u.property).of_le (by exact_mod_cast le_top) _).comp x
      (contMDiffAt_preferredSection x)
  have h : ContMDiffAt IB 𝓘(ℝ, F) n (fun y ↦ (u : ManifoldTotalSpace G P → G)
      (preferredSection G P x y) • (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2) x :=
    ((ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, F)) (n := n)) _).comp x (hu.prodMk hw)
  exact (contMDiffAt_section_iff x).2
    (h.congr_of_eventuallyEq (eventually_trivializationAt_gaugeAction_snd u σ x))

/-- **Gauge transformations act on `C^n` sections**: the gauge transform `y ↦ ρ(u) (σ y)` of a
`C^n` section `σ` of `P ×_G F` is `C^n`. -/
theorem _root_.ContMDiff.associatedBundleGaugeAction {n : ℕ∞} [ContMDiffSMul IG 𝓘(ℝ, F) n G F]
    (u : gaugeGroup G P IB IG) {σ : ∀ y, AssociatedBundle G P F y}
    (hσ : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (σ y))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F y (gaugeAction ℝ F y u (σ y))) :=
  fun x ↦ (hσ x).associatedBundleGaugeAction u

/-- The gauge action `ρ(u)` of a gauge transformation `u` on an associated bundle is a `C^n` bundle
endomorphism. -/
theorem contMDiff_gaugeAction {n : ℕ∞} [FiniteDimensional ℝ F]
    [ContMDiffSMul IG 𝓘(ℝ, F) n G F] (u : gaugeGroup G P IB IG) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n (fun x ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x ↦ AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x) x
        (gaugeAction ℝ F x u : AssociatedBundle G P F x →L[ℝ] AssociatedBundle G P F x)) := by
  intro x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, contMDiffAt_clm_apply.2 fun v ↦ ?_⟩
  let e := trivializationAt F (AssociatedBundle G P F) x
  have hu : ContMDiffAt IB IG n
      (fun y ↦ (u : ManifoldTotalSpace G P → G) (preferredSection G P x y)) x :=
    ((contMDiff_of_mem_gaugeGroup u.property).of_le (by exact_mod_cast le_top) _).comp x
      (contMDiffAt_preferredSection x)
  have h : ContMDiffAt IB 𝓘(ℝ, F) n
      (fun y ↦ (u : ManifoldTotalSpace G P → G) (preferredSection G P x y) • v) x :=
    ((ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, F)) (n := n)) _).comp x
      (hu.prodMk contMDiffAt_const)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_trivializationAt_gaugeAction_snd u (fun y ↦ e.symm y v) x,
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F (AssociatedBundle G P F) x)]
    with y hy he
  rw [ContinuousLinearMap.inCoordinates_eq he he]
  simpa [e, Trivialization.continuousLinearEquivAt_apply, e.apply_mk_symm he] using hy

end Smooth

end TauCeti.AssociatedBundle
