/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Topology.VectorBundle.LinearAction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Moving a connection by a linear action on a vector bundle

Let a group `G` act on a manifold `B`, and on a vector bundle `E → B` by fibrewise linear
isomorphisms `Φ g y : E (g⁻¹ • y) ≃L E y` covering this action (`TauCeti.LinearBundleAction`), so
that `g` moves a section `σ` to `y ↦ Φ g y (σ (g⁻¹ • y))`. Suppose that each `g` acts
differentiably on the total space. Then `g` moves a covariant derivative `∇` on `E` to the
covariant derivative

`(g • ∇) σ y = Φ g y ∘ ∇ (g⁻¹ • σ) (g⁻¹ • y) ∘ d(g⁻¹ •)_y`

(`TauCeti.LinearBundleAction.mapCovariantDerivative`): differentiate the section moved back by
`g⁻¹`, at the point `g⁻¹ • y`, in the direction of the tangent vector moved back by `g⁻¹`, and move
the result forward by `g`. It is characterized by
`(g • ∇) (g • σ) y = Φ g y ∘ ∇ σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y`
(`TauCeti.LinearBundleAction.mapCovariantDerivative_apply_smul`), so a connection `∇` with
`g • ∇ = ∇` for every `g` is invariant under the action:
`∇ (g • σ) y = Φ g y ∘ ∇ σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y`. The converse fails: invariance only constrains
`∇` on sections differentiable at the point, while a covariant derivative takes arbitrary values on
the other sections, so an invariant connection need not equal `g • ∇`. These maps form an action of
`G` on
covariant derivatives: `1 • ∇ = ∇` and `k • (g • ∇) = (k * g) • ∇`
(`TauCeti.LinearBundleAction.mapCovariantDerivative_one`,
`TauCeti.LinearBundleAction.mapCovariantDerivative_mapCovariantDerivative`).

Averaging the moved connections over a compact group gives invariant connections
(`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage`).

## Main definitions

* `TauCeti.LinearBundleAction.mapCovariantDerivative`: the connection `g • ∇`.

## Main results

* `TauCeti.LinearBundleAction.mdifferentiableAt_smul_section`: the action moves sections
  differentiable at `g⁻¹ • y` to sections differentiable at `y`.
* `TauCeti.LinearBundleAction.mapCovariantDerivative_apply_smul`: the value of `g • ∇` on a moved
  section.
* `TauCeti.LinearBundleAction.mapCovariantDerivative_one`,
  `TauCeti.LinearBundleAction.mapCovariantDerivative_mapCovariantDerivative`: the action laws.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections).
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B F : Type*}
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] {G : Type*} [Group G] [TopologicalSpace G] [MulAction G B]
  (Φ : LinearBundleAction 𝕜 F E G)

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- The action of `g` on the base is differentiable when it is differentiable on the total
space. -/
theorem mdifferentiable_inv_smul {g : G}
    (hΦ : MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd)) :
    MDifferentiable IB IB fun y : B ↦ g⁻¹ • y := fun y ↦
  (mdifferentiable_proj (F := F) (E := E) _).comp y
    ((hΦ _).comp y (mdifferentiable_zeroSection 𝕜 E y))

section ContMDiff

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG} [ChartedSpace HG G]

omit [VectorBundle 𝕜 F E] in
/-- Each element acts differentiably on the total space when the action is `C^n`, `n ≠ 0`, on
`G × TotalSpace F E`. -/
theorem mdifferentiable_symm_of_contMDiff {n : ℕ∞ω}
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(𝕜, F))) (IB.prod 𝓘(𝕜, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) (hn : n ≠ 0)
    (g : G) :
    MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
      fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd) :=
  (hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable hn

/-- The map `(y, g) ↦ g⁻¹ • y` on the base is `C^n` when the action is `C^n` on
`G × TotalSpace F E`. -/
theorem contMDiff_inv_smul_of_contMDiff {n : ℕ∞ω}
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(𝕜, F))) (IB.prod 𝓘(𝕜, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) :
    ContMDiff (IB.prod IG) IB n fun p : B × G ↦ p.2⁻¹ • p.1 :=
  (contMDiff_proj (E := E)).comp
    (hΦ.comp (contMDiff_snd.prodMk ((contMDiff_zeroSection 𝕜 E).comp contMDiff_fst)))

end ContMDiff

variable (hΦ : ∀ g : G, MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
  fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))

include hΦ

/-- **The action moves differentiable sections to differentiable sections.** If the group acts
differentiably on the total space and `σ` is differentiable at `g⁻¹ • y`, then the section
`z ↦ Φ g z (σ (g⁻¹ • z))` is differentiable at `y`. -/
theorem mdifferentiableAt_smul_section (g : G) {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) (g⁻¹ • y)) :
    MDiffAt (T% fun z ↦ Φ g z (σ (g⁻¹ • z))) y := by
  -- As a point of the total space, `Φ g z (σ (g⁻¹ • z))` is `σ (g⁻¹ • z)` moved back by `g⁻¹`.
  refine ((hΦ g⁻¹ _).comp y (hσ.comp y (Φ.mdifferentiable_inv_smul (hΦ g) y))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_)
  exact Φ.totalSpaceMk_apply g z (σ (g⁻¹ • z))

/-- The section `σ` moved back by `g` is differentiable at `g⁻¹ • y` when `σ` is differentiable
at `y`. -/
theorem mdifferentiableAt_inv_smul_section (g : G) {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) y) :
    MDiffAt (T% fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))) (g⁻¹ • y) := by
  refine Φ.mdifferentiableAt_smul_section hΦ g⁻¹ ?_
  rwa [inv_inv, smul_inv_smul]

/-- `g • ∇` is a covariant derivative. -/
private theorem isCovariantDerivativeOn_mapCovariantDerivative (g : G)
    (cov : CovariantDerivative IB F E) :
    IsCovariantDerivativeOn F (fun (σ : ∀ x, E x) (y : B) ↦
      (Φ g y : E (g⁻¹ • y) →L[𝕜] E y) ∘L
        cov (fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))) (g⁻¹ • y) ∘L
          mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y) where
  add {σ σ'} y hσ hσ' _ := by
    have h := cov.isCovariantDerivativeOnUniv.add
      (Φ.mdifferentiableAt_inv_smul_section hΦ g hσ) (Φ.mdifferentiableAt_inv_smul_section hΦ g hσ')
    simp only [Pi.add_apply, map_add] at h ⊢
    -- The sum moved back by `g` is the sum of the moved sections.
    rw [show (fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z)) + Φ g⁻¹ z (σ' (g⁻¹⁻¹ • z))) =
      (fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))) + fun z ↦ Φ g⁻¹ z (σ' (g⁻¹⁻¹ • z)) from rfl, h]
    ext v
    simp
  leibniz {σ f} y hσ hf _ := by
    have hbase := Φ.mdifferentiable_inv_smul (hΦ g)
    have hbase' : MDifferentiable IB IB fun z : B ↦ g⁻¹⁻¹ • z := by
      simpa only [inv_inv] using Φ.mdifferentiable_inv_smul (hΦ g⁻¹)
    -- The function `f` read at the points moved back by `g⁻¹`.
    have hf' : MDiffAt (fun z ↦ f (g⁻¹⁻¹ • z)) (g⁻¹ • y) :=
      (by rwa [inv_inv, smul_inv_smul] : MDiffAt f (g⁻¹⁻¹ • g⁻¹ • y)).comp _ (hbase' _)
    have h := cov.isCovariantDerivativeOnUniv.leibniz
      (Φ.mdifferentiableAt_inv_smul_section hΦ g hσ) hf'
    have hsec : (fun z ↦ Φ g⁻¹ z ((f • σ) (g⁻¹⁻¹ • z))) =
        (fun z ↦ f (g⁻¹⁻¹ • z)) • fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z)) :=
      funext fun z ↦ by simp
    -- The chain rule: `f` read at the moved points, composed with the action, is `f`.
    have hcomp : mfderiv IB 𝓘(𝕜, 𝕜) (fun z ↦ f (g⁻¹⁻¹ • z)) (g⁻¹ • y) ∘L
        mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y = mfderiv IB 𝓘(𝕜, 𝕜) f y := by
      rw [← mfderiv_comp y hf' (hbase y)]
      congr 1
      funext z
      simp [Function.comp_apply]
    have hfy : f (g⁻¹⁻¹ • g⁻¹ • y) = f y := by rw [inv_inv, smul_inv_smul]
    have hval : Φ g y (Φ g⁻¹ (g⁻¹ • y) (σ (g⁻¹⁻¹ • g⁻¹ • y))) = σ y := Φ.map_map_inv g σ y
    rw [hsec, h]
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, hfy]
    -- The chain rule `hcomp` and `hval` give the second summand.
    exact congrArg (_ + ·)
      (congrArg₂ (fun (a : 𝕜) (u : E y) ↦ a • u) (DFunLike.congr_fun hcomp v) hval)

/-- **A connection moved by an element of the group.** For a covariant derivative `∇` on `E` and
`g : G` acting differentiably on the total space, the covariant derivative
`(g • ∇) σ y = Φ g y ∘ ∇ (g⁻¹ • σ) (g⁻¹ • y) ∘ d(g⁻¹ •)_y`, where `g⁻¹ • σ` is the section
`z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))`. -/
def mapCovariantDerivative (g : G) (cov : CovariantDerivative IB F E) :
    CovariantDerivative IB F E where
  toFun σ y := (Φ g y : E (g⁻¹ • y) →L[𝕜] E y) ∘L
    cov (fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))) (g⁻¹ • y) ∘L mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y
  isCovariantDerivativeOnUniv := Φ.isCovariantDerivativeOn_mapCovariantDerivative hΦ g cov

/-- The value of `g • ∇` on a section and a tangent vector. -/
theorem mapCovariantDerivative_apply (g : G) (cov : CovariantDerivative IB F E)
    (σ : ∀ x, E x) (y : B) (v : TangentSpace IB y) :
    Φ.mapCovariantDerivative hΦ g cov σ y v =
      Φ g y (cov (fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))) (g⁻¹ • y)
        (mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y v)) :=
  (rfl)

/-- **The moved connection on a moved section.** `(g • ∇) (g • σ) y` is `∇ σ` at `g⁻¹ • y`,
composed with the actions of `g` on fibres and on tangent vectors. -/
theorem mapCovariantDerivative_apply_smul (g : G) (cov : CovariantDerivative IB F E)
    (σ : ∀ x, E x) (y : B) :
    Φ.mapCovariantDerivative hΦ g cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
      (Φ g y : E (g⁻¹ • y) →L[𝕜] E y) ∘L cov σ (g⁻¹ • y) ∘L
        mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y := by
  ext v
  simp only [mapCovariantDerivative_apply, Φ.map_inv_map, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

/-- The identity moves every connection to itself. -/
@[simp]
theorem mapCovariantDerivative_one (cov : CovariantDerivative IB F E) :
    Φ.mapCovariantDerivative hΦ 1 cov = cov := by
  have hsec (σ : ∀ x, E x) : (fun z ↦ Φ (1 : G)⁻¹ z (σ ((1 : G)⁻¹⁻¹ • z))) = σ :=
    funext fun z ↦ by rw [inv_one]; exact Φ.map_one σ z
  have hid : (fun z : B ↦ (1 : G)⁻¹ • z) = id := funext fun z ↦ by simp
  ext σ y v
  rw [mapCovariantDerivative_apply, hsec, hid, mfderiv_id]
  -- `Φ.map_one` moves a section; take the section `z ↦ ∇ σ z v`, which evaluates every
  -- `∇ σ z` on the same vector `v`, since each tangent space `TangentSpace IB z` is the model
  -- space `EB`. The identity `mfderiv_id` is applied to `v` by definition (`id_apply`), which
  -- `rw` cannot do here, since `TangentSpace IB (1⁻¹ • y)` is only definitionally the tangent
  -- space at `y`.
  exact Φ.map_one (fun z ↦ cov σ z v) y

/-- **The action law.** Moving a connection by `g` and then by `k` is moving it by `k * g`. -/
@[simp]
theorem mapCovariantDerivative_mapCovariantDerivative (g k : G)
    (cov : CovariantDerivative IB F E) :
    Φ.mapCovariantDerivative hΦ k (Φ.mapCovariantDerivative hΦ g cov) =
      Φ.mapCovariantDerivative hΦ (k * g) cov := by
  have hsec (σ : ∀ x, E x) :
      (fun z ↦ Φ g⁻¹ z ((fun w ↦ Φ k⁻¹ w (σ (k⁻¹⁻¹ • w))) (g⁻¹⁻¹ • z))) =
        fun z ↦ Φ (k * g)⁻¹ z (σ ((k * g)⁻¹⁻¹ • z)) :=
    funext fun z ↦ by rw [mul_inv_rev]; exact (Φ.map_mul g⁻¹ k⁻¹ σ z).symm
  have hmul : (fun z : B ↦ (k * g)⁻¹ • z) = (fun z ↦ g⁻¹ • z) ∘ fun z ↦ k⁻¹ • z :=
    funext fun z ↦ by simp [mul_smul]
  have hD (y : B) (v : TangentSpace IB y) :
      mfderiv IB IB (fun z : B ↦ (k * g)⁻¹ • z) y v =
        mfderiv IB IB (fun z : B ↦ g⁻¹ • z) (k⁻¹ • y)
          (mfderiv IB IB (fun z : B ↦ k⁻¹ • z) y v) := by
    rw [hmul, mfderiv_comp y (Φ.mdifferentiable_inv_smul (hΦ g) _)
      (Φ.mdifferentiable_inv_smul (hΦ k) _)]
    exact ContinuousLinearMap.comp_apply (M₂ := EB) (M₃ := EB) _ _ v
  ext σ y v
  rw [mapCovariantDerivative_apply, mapCovariantDerivative_apply, mapCovariantDerivative_apply,
    hsec, hD]
  -- `Φ.map_mul` moves a section; as in `mapCovariantDerivative_one`, take the section evaluating
  -- every `∇ τ z` on the same vector, since each tangent space `TangentSpace IB z` is `EB`.
  exact (Φ.map_mul k g (fun z ↦ cov (fun z ↦ Φ (k * g)⁻¹ z (σ ((k * g)⁻¹⁻¹ • z))) z
    (mfderiv IB IB (fun z : B ↦ g⁻¹ • z) (k⁻¹ • y)
      (mfderiv IB IB (fun z : B ↦ k⁻¹ • z) y v))) y).symm

end LinearBundleAction

end TauCeti
