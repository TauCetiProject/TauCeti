/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Prod

/-!
# The variation field of a family of maps

For a family of maps `Φ t : M → N`, `t ∈ ℝ`, the variation field `X = ∂_t Φ(t₀, ·)`
(`TauCeti.familyVariationField`) at `t₀` is the vector field along `Φ t₀` whose value at `y` is
the velocity at `t₀` of the curve `t ↦ Φ t y`. It is the family analogue of the variation field
`TauCeti.Manifold.variationField` of a two-parameter family of curves, and is the infinitesimal
deformation in the first variation of volume of an immersion
(`TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation`).

## Main definitions

* `TauCeti.familyVariationField`: the variation field `X = ∂_t Φ(t₀, ·)` of a family of maps.

## Main results

* `TauCeti.familyVariationField_eq_zero`: the variation field vanishes where the family is
  locally constant in `t`.
* `TauCeti.familyVariationField_eq_mfderiv`: the variation field is the differential of the
  uncurried family in the direction of the parameter.
* `TauCeti.contMDiffAt_familyVariationField`,
  `TauCeti.mdifferentiableAt_sectionCoord_familyVariationField`: the variation field of a family
  which is `Cⁿ` at `(t₀, x)` is a `Cᵐ` section along `Φ t₀` at `x` for `m + 1 ≤ n`, with a
  differentiable coordinate reading when `n = 2`.
* `TauCeti.eventually_mfderiv_family_apply_curveVelocity`: near `t₀`, `dΦ_t` sends the velocity
  of a curve `c` to the velocity of `s ↦ Φ t (c s)`.
* `TauCeti.contMDiffAt_surface_family`: through a curve `c`, a `C²` family gives the `C²`
  parametrized surface `(t, s) ↦ Φ t (c s)`.
-/

public section

open Bundle Manifold Filter Function
open TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {Φ : ℝ → M → N} {t₀ : ℝ} {x : M}

variable (J Φ t₀) in
/-- The **variation field** `X = ∂_t Φ(t₀, ·)` of a family of maps `Φ t : M → N` at `t₀`: at `y`,
the velocity at `t₀` of the curve `t ↦ Φ t y`. It is a vector field along `Φ t₀`. -/
def familyVariationField (y : M) : TangentSpace J (Φ t₀ y) :=
  curveVelocity J (fun t ↦ Φ t y) t₀

omit [TopologicalSpace M] in
/-- The defining formula for the variation field. -/
theorem familyVariationField_apply (y : M) :
    familyVariationField J Φ t₀ y = curveVelocity J (fun t ↦ Φ t y) t₀ :=
  (rfl)

omit [TopologicalSpace M] in
/-- The variation field as a function of the point: the unapplied form of
`familyVariationField_apply`. -/
theorem familyVariationField_def :
    familyVariationField J Φ t₀ = fun y ↦ curveVelocity J (fun t ↦ Φ t y) t₀ :=
  (rfl)

omit [TopologicalSpace M] in
/-- The variation field at a point depends only on the germ of its time curve. -/
theorem familyVariationField_eq_of_eventuallyEq {Ψ : ℝ → M → N} {y : M}
    (h : (fun t ↦ Ψ t y) =ᶠ[𝓝 t₀] fun t ↦ Φ t y) :
    familyVariationField J Ψ t₀ y =
      tangentSpaceCast J (Φ t₀ y) (Ψ t₀ y) (familyVariationField J Φ t₀ y) := by
  simp only [familyVariationField_apply]
  -- The cast is the identity on the common model space of the two tangent spaces.
  exact h.curveVelocity_eq (I := J)

omit [TopologicalSpace M] in
/-- At a point which the maps of the family near `t₀` all send to the same image, the variation
field vanishes. -/
@[simp]
theorem familyVariationField_eq_zero {y : M} (h : ∀ᶠ t in 𝓝 t₀, Φ t y = Φ t₀ y) :
    familyVariationField J Φ t₀ y = 0 := by
  rw [familyVariationField_apply, curveVelocity_apply,
    Filter.EventuallyEq.mfderiv_eq (f := fun _ ↦ Φ t₀ y) h, mfderiv_const]
  exact zero_apply _

/-- The variation field is the differential of the uncurried family in the direction of the
parameter. -/
theorem familyVariationField_eq_mfderiv {y : M}
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod I) J (uncurry Φ) (t₀, y)) :
    familyVariationField J Φ t₀ y = mfderiv (𝓘(ℝ).prod I) J (uncurry Φ) (t₀, y) (1, 0) :=
  hΦ.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero (g := id) (hasDerivAt_id t₀)

/-- The parametrized surface `(t, s) ↦ Φ t (c s)` of a family `C²` at `(t₀, c 0)` and a curve
`C²` at `0` is `C²` at `(t₀, 0)`. -/
theorem contMDiffAt_surface_family {c : ℝ → M}
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, c 0))
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 c 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J 2 (fun z : ℝ × ℝ ↦ Φ z.1 (c z.2)) (t₀, 0) :=
  hΦ.comp (t₀, (0 : ℝ)) ((contDiffAt_fst.contMDiffAt (n := 2)).prodMk
    (hc.comp (t₀, (0 : ℝ)) contDiffAt_snd.contMDiffAt))

/-- For a family which is jointly `C^n`, `n ≠ 0`, at `(t₀, c s)` and a curve `c` differentiable
at `s`, for every `t` near `t₀` the differential `dΦ_t` sends the velocity of `c` at `s` to the
velocity of `s ↦ Φ t (c s)`. -/
theorem eventually_mfderiv_family_apply_curveVelocity [IsManifold I 1 M] [IsManifold J 1 N]
    {n : ℕ∞ω} {c : ℝ → M} {s : ℝ} (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J n (uncurry Φ) (t₀, c s))
    (hn : n ≠ 0) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s) :
    ∀ᶠ t in 𝓝 t₀, mfderiv I J (Φ t) (c s) (curveVelocity I c s) =
      curveVelocity J (fun u ↦ Φ t (c u)) s :=
  (eventually_mdifferentiableAt_family hΦ hn).mono fun _ ht ↦ (curveVelocity_map ht hc).symm

variable [IsManifold I 1 M]

/-- The variation field of a family which is `Cⁿ` at `(t₀, x)` is `Cᵐ` at `x` for `m + 1 ≤ n`, as a
section of the tangent bundle of `N` along `Φ t₀`. -/
theorem contMDiffAt_familyVariationField [IsManifold J 1 N] {m n : ℕ∞ω}
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J n (uncurry Φ) (t₀, x)) (hmn : m + 1 ≤ n) :
    ContMDiffAt I J.tangent m
      (fun y ↦ (⟨Φ t₀ y, familyVariationField J Φ t₀ y⟩ : TangentBundle J N)) x := by
  have hf : ContMDiffAt (I.prod 𝓘(ℝ)) J n (uncurry fun (y : M) (t : ℝ) ↦ Φ t y) (x, t₀) :=
    hΦ.comp (x, t₀) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hϕ := hf.mfderiv (fun (y : M) (t : ℝ) ↦ Φ t y) (fun _ ↦ t₀) (m := m) contMDiffAt_const
    hmn
  have hv : ContMDiffAt I 𝓘(ℝ).tangent m
      (fun _ : M ↦ (⟨t₀, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) x := contMDiffAt_const
  have hb : ContMDiffAt I J m (fun y ↦ Φ t₀ y) x :=
    hΦ.curry_right.of_le (le_self_add.trans hmn)
  have := ContMDiffAt.clm_apply_of_inCoordinates hϕ hv hb
  simpa only [familyVariationField, curveVelocity_apply] using this

/-- The variation field of a family which is `C²` at `(t₀, x)` has a differentiable coordinate
reading at `x`. -/
theorem mdifferentiableAt_sectionCoord_familyVariationField [IsManifold J 2 N]
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) :
    MDifferentiableAt I 𝓘(ℝ, F)
      (sectionCoord ℝ (F := F) (Φ t₀) (familyVariationField J Φ t₀) (Φ t₀ x)) x :=
  mdifferentiableAt_sectionCoord (Φ t₀) _
    ((contMDiffAt_familyVariationField (m := 1) hΦ (by norm_num)).mdifferentiableAt one_ne_zero)
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (Φ t₀ x))

end TauCeti
