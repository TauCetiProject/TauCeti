/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# The `Lᵖ` pullback representation of a measure-preserving group action

Let a group `G` act on a measurable space `X`, preserving a measure `μ`:
`hμ : ∀ g, MeasurePreserving (g • ·) μ μ`. For `1 ≤ p` and a normed space `E`, the *`Lᵖ` pullback
(Koopman) representation* `TauCeti.lpKoopman 𝕜 E p μ hμ : ContRepresentation 𝕜 G (Lp E p μ)`
sends `g` to the pullback along `x ↦ g⁻¹ • x`, so that `(π(g) f)(x) = f (g⁻¹ • x)` almost
everywhere (`TauCeti.coeFn_lpKoopman`). It is the restriction of the monoid pullback
representation `TauCeti.lpPullback` of `Gᵐᵒᵖ` along `g ↦ op g⁻¹`, so `π(g) = C_(g⁻¹)`
(`TauCeti.lpKoopman_apply_eq_lpPullback`). The inverse makes `g ↦ π(g)` a homomorphism,
`π(g h) = π(g) ∘ π(h)`, and each `π(g)` is an isometry (`TauCeti.norm_lpKoopman_apply`), so the
representation on `L²` is unitary (`TauCeti.isUnitary_lpKoopman`, `TauCeti.star_lpKoopman`). These
need no topology on `G` or `X` and no finiteness of `μ`. The scalar representation on `Lp ℂ p μ`
is `TauCeti.lpKoopman ℂ ℂ p μ hμ`, and the left regular representation
`MeasureTheory.Measure.leftRegular` is the case of a group acting on itself by left
multiplication. The counterpart for right actions is `TauCeti.lpRightTranslation`.

For a continuous action of a group with continuous inversion on an R₁ space with its Borel
σ-algebra, a measure `μ` inner regular for compact sets on sets of finite measure and locally
finite, and `p ≠ ∞`, the orbit maps `g ↦ π(g) f` are continuous
(`TauCeti.continuous_lpKoopman_apply`), because those of the pullback representation are
(`TauCeti.continuous_lpPullback_op_apply`).

## Main definitions

* `TauCeti.lpKoopman 𝕜 E p μ hμ`: the representation `g ↦ (f ↦ f ∘ (g⁻¹ • ·))` on `Lp E p μ`.

## Main results

* `TauCeti.lpKoopman_eq_one_of_forall_smul_eq`: if `g` fixes every point then `π(g)` is the
  identity; in particular, for a trivial action every `π(g)` is the identity.
* `TauCeti.mem_invariants_lpKoopman_iff`: the invariant vectors are the classes `f` with
  `f (g • x) = f x` almost everywhere, for every `g`.
* `TauCeti.mem_invariants_restrict_lpKoopman_iff`: for a homomorphism `φ : H →* G` from a monoid,
  the invariant vectors of the restriction along `φ` are the classes `f` with `f (φ h • x) = f x`
  almost everywhere, for every `h`.
* `TauCeti.lpKoopman_apply_eq_lpPullback`: `π(g) = C_(g⁻¹)`.
* `TauCeti.lpKoopman_toLp`: on a compact space, `π(g)` sends the class of a continuous function `f`
  to the class of `x ↦ f (g⁻¹ • x)`.
* `TauCeti.toLp_mem_invariants_restrict_lpKoopman`: on a compact space, if `f` is continuous and
  `f (φ h • x) = f x` for every `h` and `x`, then the class of `f` is fixed by every `π(φ h)`.
-/

public section

namespace TauCeti

open MeasureTheory MulOpposite
open scoped ENNReal

variable {G X 𝕜 E : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)

variable (𝕜 E) in
/-- The `Lᵖ` pullback representation of a measure-preserving group action:
`π(g) f = f ∘ (g⁻¹ • ·)`. -/
noncomputable def lpKoopman : ContRepresentation 𝕜 G (Lp E p μ) :=
  (lpPullback 𝕜 E p μ hμ).restrict (MulEquiv.inv' G).toMonoidHom

variable {p μ hμ}

/-- `π(g) = C_(g⁻¹)`: the group representation is the monoid pullback representation of `Gᵐᵒᵖ`
restricted along `g ↦ op g⁻¹`. -/
theorem lpKoopman_apply_eq_lpPullback (g : G) :
    lpKoopman 𝕜 E p μ hμ g = lpPullback 𝕜 E p μ hμ (op g⁻¹) :=
  ContRepresentation.restrict_apply _ _ g

/-- `π(g)` is the pullback along `x ↦ g⁻¹ • x`. -/
theorem lpKoopman_apply (g : G) (f : Lp E p μ) :
    lpKoopman 𝕜 E p μ hμ g f = Lp.compMeasurePreserving (g⁻¹ • ·) (hμ g⁻¹) f := by
  rw [lpKoopman_apply_eq_lpPullback, lpPullback_apply, unop_op]

/-- `(π(g) f)(x) = f (g⁻¹ • x)` for almost every `x`. -/
theorem coeFn_lpKoopman (g : G) (f : Lp E p μ) :
    lpKoopman 𝕜 E p μ hμ g f =ᵐ[μ] fun x ↦ f (g⁻¹ • x) := by
  simpa only [lpKoopman_apply_eq_lpPullback, unop_op] using coeFn_lpPullback (op g⁻¹) f

/-- **The invariants of the pullback representation.** A class `f ∈ Lᵖ` is fixed by every `π(g)`
exactly when `f (g • x) = f x` for almost every `x`, for every `g`. -/
theorem mem_invariants_lpKoopman_iff {f : Lp E p μ} :
    f ∈ (lpKoopman 𝕜 E p μ hμ).invariants ↔ ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f := by
  rw [← mem_invariants_lpPullback_iff (𝕜 := 𝕜) (hμ := hμ), ContRepresentation.mem_invariants,
    ContRepresentation.mem_invariants]
  simp only [lpKoopman_apply_eq_lpPullback]
  exact ⟨fun h m ↦ by simpa only [inv_inv, op_unop] using h m.unop⁻¹, fun h g ↦ h _⟩

/-- Each `π(g)` is an isometry. -/
@[simp]
theorem norm_lpKoopman_apply (g : G) (f : Lp E p μ) : ‖lpKoopman 𝕜 E p μ hμ g f‖ = ‖f‖ := by
  rw [lpKoopman_apply_eq_lpPullback, norm_lpPullback_apply]

/-- `π(g⁻¹)` moves `f` as far as `π(g)` does: `‖π(g⁻¹) f - f‖ = ‖π(g) f - f‖`. -/
theorem norm_lpKoopman_inv_apply_sub (g : G) (f : Lp E p μ) :
    ‖lpKoopman 𝕜 E p μ hμ g⁻¹ f - f‖ = ‖lpKoopman 𝕜 E p μ hμ g f - f‖ := by
  rw [← norm_lpKoopman_apply (𝕜 := 𝕜) (hμ := hμ) g, map_sub, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one, one_apply_eq_self, norm_sub_rev]

/-- **The invariants of the restriction of the pullback representation** along a homomorphism
`φ : H →* G` from a monoid: a class `f ∈ Lᵖ` is fixed by every `π(φ h)` exactly when
`f (φ h • x) = f x` for almost every `x`, for every `h`. -/
theorem mem_invariants_restrict_lpKoopman_iff {H : Type*} [Monoid H] (φ : H →* G) {f : Lp E p μ} :
    f ∈ ((lpKoopman 𝕜 E p μ hμ).restrict φ).invariants ↔
      ∀ h : H, (fun x ↦ f (φ h • x)) =ᵐ[μ] f := by
  rw [ContRepresentation.mem_invariants]
  refine forall_congr' fun h ↦ ?_
  -- `f` is fixed by `π(φ h)` if and only if it is fixed by `π((φ h)⁻¹)`, the pullback by `φ h`.
  rw [ContRepresentation.restrict_apply_apply, ← sub_eq_zero, ← norm_eq_zero,
    ← norm_lpKoopman_inv_apply_sub, norm_eq_zero, sub_eq_zero, Lp.ext_iff]
  have hf := coeFn_lpKoopman (𝕜 := 𝕜) (hμ := hμ) (φ h)⁻¹ f
  rw [inv_inv] at hf
  exact hf.congr_left

/-- If `g` fixes every point, then `π(g)` is the identity. -/
theorem lpKoopman_eq_one_of_forall_smul_eq {g : G} (h : ∀ x : X, g • x = x) :
    lpKoopman 𝕜 E p μ hμ g = 1 := by
  ext f : 1
  refine Lp.ext ((coeFn_lpKoopman g f).trans (.of_forall fun x ↦ ?_))
  simp [inv_smul_eq_iff.2 (h x).symm]

/-- The `L²` pullback representation of a measure-preserving action is unitary. -/
theorem isUnitary_lpKoopman {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : (lpKoopman 𝕜 E 2 μ hμ).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  exact norm_lpKoopman_apply

/-- On a Hilbert space `E`, the operator `star` of the `L²` pullback by `g` is the pullback by
`g⁻¹`. -/
@[simp]
theorem star_lpKoopman {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (g : G) : star (lpKoopman 𝕜 E 2 μ hμ g) = lpKoopman 𝕜 E 2 μ hμ g⁻¹ :=
  isUnitary_lpKoopman.star_eq_inv g

/-- For a continuous action of a group with continuous inversion on an R₁ space, with a measure
that is inner regular for compact sets on sets of finite measure and locally finite, and `p ≠ ∞`,
the orbit map `g ↦ π(g) f` is continuous. -/
theorem continuous_lpKoopman_apply [TopologicalSpace G] [ContinuousInv G]
    [TopologicalSpace X] [BorelSpace X] [R1Space X] [ContinuousSMul G X]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) (f : Lp E p μ) :
    Continuous fun g : G ↦ lpKoopman 𝕜 E p μ hμ g f := by
  simpa only [lpKoopman_apply_eq_lpPullback, Function.comp_def] using
    (continuous_lpPullback_op_apply hp f).comp continuous_inv

section CompactSpace

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopologyEither X E]
  [IsFiniteMeasure μ]

/-- On a compact space, `π(g)` sends the class of a continuous function `f` to the class of
`x ↦ f (g⁻¹ • x)`. -/
@[simp]
theorem lpKoopman_toLp [ContinuousConstSMul G X] (f : C(X, E)) (g : G) :
    lpKoopman 𝕜 E p μ hμ g (ContinuousMap.toLp p μ 𝕜 f) =
      ContinuousMap.toLp p μ 𝕜 (f.comp ⟨(g⁻¹ • ·), continuous_const_smul _⟩) := by
  simp only [lpKoopman_apply_eq_lpPullback, lpPullback_toLp, unop_op]

/-- On a compact space, the class in `Lᵖ` of a continuous function that is invariant under each
`φ h`, for a homomorphism `φ : H →* G` from a monoid, is fixed by every `π(φ h)`. The elements of
`G` need not act continuously. -/
theorem toLp_mem_invariants_restrict_lpKoopman {H : Type*} [Monoid H] (φ : H →* G) (f : C(X, E))
    (hf : ∀ (h : H) (x : X), f (φ h • x) = f x) :
    ContinuousMap.toLp p μ 𝕜 f ∈ ((lpKoopman 𝕜 E p μ hμ).restrict φ).invariants := by
  refine (mem_invariants_restrict_lpKoopman_iff φ).mpr fun h ↦ ?_
  have hae := ContinuousMap.coeFn_toLp (p := p) (𝕜 := 𝕜) μ f
  filter_upwards [hae, (hμ (φ h)).quasiMeasurePreserving.ae hae] with x hx hhx
  rw [hhx, hf, hx]

end CompactSpace

end TauCeti
