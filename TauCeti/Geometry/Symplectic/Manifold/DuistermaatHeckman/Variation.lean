/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The Duistermaat–Heckman variation of reduced forms along a homotopy of levels

Let `σ` be a closed two-form on a manifold `M` and let `μ : M → 𝔤*` be a moment map of an
infinitesimal action `Z ↦ Z_M` of a Lie algebra `𝔤`, so that `ι_{Z_M} σ = d μ_Z`. Duistermaat and
Heckman compare the reduced forms at two values `c₀` and `c₁` by moving the level `μ⁻¹(c₀)` to the
level `μ⁻¹(c₁)`. This file proves the form-level identity behind that comparison.

Let `Φ : P × [0, 1] → M` be a smooth homotopy along which `μ` moves linearly from `c₀` to `c₁`,

`μ (Φ (p, t)) = c₀ + t (c₁ - c₀)`,

so that each slice `Φ_t = Φ (·, t)` maps `P` into the level `μ⁻¹(c₀ + t (c₁ - c₀))`, and let `Y` be
a vector field on `P` that `Φ` carries to `Z_M` at every time, `dΦ (Y p, 0) = Z_M (Φ (p, t))`. In
the application, `P` is the level `μ⁻¹(c₀)` of a free action, `Y` is the fundamental vector field
of `Z` on it, and `Φ` identifies the levels with `P` equivariantly. The one-form

`η = h (Φ^* σ) = ∫₀¹ ι_t^* (ι_{∂_t} Φ^* σ) dt`

on `P`, the homotopy operator (`TauCeti.homotopyOperator`) of `Φ^* σ`, then has the following
properties.

* **Normalization.** On the vector field `Y` it takes the constant value
  `η (Y) = -(c₁ - c₀)(Z)`
  (`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`, stated at one
  point `p` for any tangent vector that `Φ` carries to `Z_M` at every time). Indeed the
  integrand is `σ (dΦ ∂_t, Z_M) = -d μ_Z (dΦ ∂_t) = -(c₁ - c₀)(Z)` at every time. The underlying
  statement for a single Hamiltonian function `f` with `f ∘ Φ = a + t b` is
  `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.homotopyOperator_mpullback_apply_eq_neg`.
* **Variation.** Its exterior derivative is the difference of the forms induced on `P` by the two
  end slices, `d η = Φ_1^* σ - Φ_0^* σ`, by the homotopy formula. So if a map `π : P → B`
  identifies the reduced spaces of both levels with `B`, with reduced forms `ω₀` and `ω₁`
  characterized by `π^* ω_i = Φ_i^* σ`, then
  `π^* (ω₁ - ω₀) = d η`
  (`TauCeti.SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator`, stated for closed forms of
  any positive degree).
* **Invariance.** If `Φ` intertwines maps `g` of `P` and `ψ` of `M` with `ψ^* σ = σ`, so
  `Φ (g p, t) = ψ (Φ (p, t))`, then `g^* η = η`
  (`TauCeti.mpullback_homotopyOperator_mpullback_of_comp_eq`, a naturality property of the
  homotopy operator proved with it). For an equivariant `Φ` and a group acting by
  symplectomorphisms, `η` is invariant.

For a circle (`𝔤 = ℝ`) and `c₁ ≠ c₀`, the rescaled form `α = η / (c₁ - c₀)` is thus an invariant
one-form with `α (ξ_P) = -1` on the left fundamental field of the generator, that is, a connection
for the right action `z · g = g⁻¹ z` with `α (ξ^right) = 1`, and the variation reads
`ω₁ - ω₀ = (c₁ - c₀) F` for its curvature `F`, with `π^* F = d α`. For a torus the same
normalization makes `η` the pairing `⟨c₁ - c₀, α⟩` with a `𝔱`-valued connection on the vertical
vectors. This is the form-level identity behind the Duistermaat–Heckman variation
`[ω_{c₁}] = [ω_{c₀}] + ⟨c₁ - c₀, [F]⟩`, with the sign fixed by the convention `ι_{Z_M} σ = d μ_Z`.
The homotopy `Φ` is an input here: its construction from horizontal transport over a chamber of
regular values, and the identification of `[F]` with a Chern class independent of the connection,
are not part of this file. Neither nondegeneracy of `σ` nor compactness of `P` is used.

## Main results

* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.homotopyOperator_mpullback_apply_eq_neg`: for a
  Hamiltonian `f` growing linearly with slope `b` along `Φ`, `h (Φ^* σ) (v) = -b` on a tangent
  vector `v` carried to the Hamiltonian vector field.
* `TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`: for a moment map
  moving linearly from `c₀` to `c₁`, `h (Φ^* σ) (v) = -(c₁ - c₀)(Z)` on a tangent vector `v`
  carried to `Z_M`.
* `TauCeti.SmoothForm.mpullback_sub_eq_mextDeriv_homotopyOperator`: the variation
  `π^* (ω₁ - ω₀) = d (h (Φ^* σ))` of forms induced through `π` by the end slices.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3 (Proposition 30.7 and Theorem 30.8).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold J ∞ P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M]
  {Φ : P × Icc (0 : ℝ) 1 → M}

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M}

namespace IsHamiltonianVectorField

/-- **The homotopy operator on a Hamiltonian vector field.** Let `X` be a Hamiltonian vector field
of a function `f` for a two-form `σ`, `ι_X σ = d f`, and let `Φ : P × [0, 1] → M` be a smooth
homotopy along which `f` grows linearly, `f (Φ (p, t)) = a + t b`. If `f` is differentiable along
the path `t ↦ Φ (p, t)` and `Φ` carries a tangent vector `v` at `p` to `X` at every time, then the
one-form `h (Φ^* σ)` takes the value `-b` on `v`: its integrand `σ (dΦ ∂_t, X) = -d f (dΦ ∂_t)` is
`-b` at every time. -/
theorem homotopyOperator_mpullback_apply_eq_neg {f : M → ℝ} {X : (x : M) → TangentSpace I x}
    (hX : σ.IsHamiltonianVectorField f X) (hΦ : ContMDiff (J.prod (𝓡∂ 1)) I ∞ Φ) {a b : ℝ}
    (hfΦ : ∀ p t, f (Φ (p, t)) = a + (t : ℝ) * b) {p : P}
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (Φ (p, t))) {v : TangentSpace J p}
    (hv : ∀ t, mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) (v, 0) = X (Φ (p, t))) :
    homotopyOperator (SmoothForm.mpullback Φ hΦ σ).val p ![v] = -b := by
  refine (homotopyOperator_apply_apply
    ((SmoothForm.mpullback Φ hΦ σ).isSmoothForm.of_le (by simp)) p ![v]).trans ?_
  -- The integrand is `-b` at every time.
  have key (t : Icc (0 : ℝ) 1) :
      (SmoothForm.mpullback Φ hΦ σ).val (p, t)
          (Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
            fun i ↦ ((![v] i : E), (0 : EuclideanSpace ℝ (Fin 1)))) = -b := by
    set w : TangentSpace (J.prod (𝓡∂ 1)) (p, t) := ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
    have hΦd : MDifferentiableAt (J.prod (𝓡∂ 1)) I Φ (p, t) :=
      (hΦ.mdifferentiable (by simp)) (p, t)
    -- The derivative of `f` along the velocity `dΦ ∂_t` is the slope `b`.
    have hslope : mvfderiv I f (Φ (p, t)) (mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) w) = b := by
      have haff : HasDerivAt (fun s : ℝ ↦ a + s * b) b (t : ℝ) := by
        simpa using ((hasDerivAt_id (t : ℝ)).mul_const b).const_add a
      -- Along `Φ`, `f` is an affine function of the time coordinate, and the time component of
      -- `w` is the unit tangent vector `1` of `[0, 1]`.
      have hfΦ' : f ∘ Φ = ((fun s : ℝ ↦ a + s * b) ∘ Subtype.val) ∘ Prod.snd :=
        funext fun q ↦ hfΦ q.1 q.2
      rw [← mvfderiv_comp_apply (p, t) (hf t) hΦd, hfΦ', mvfderiv_comp_snd_apply]
      exact haff.mvfderiv_comp_subtypeVal_Icc_one
    rw [SmoothForm.mpullback_apply]
    -- The integrand is `σ (dΦ ∂_t, X) = -σ (X, dΦ ∂_t) = -d f (dΦ ∂_t)`.
    have hvec : (fun i ↦ mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t)
        (Matrix.vecCons w (fun i ↦ ((![v] i : E), (0 : EuclideanSpace ℝ (Fin 1)))) i)) =
          ![mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) w, X (Φ (p, t))] := by
      ext i
      fin_cases i
      · rfl
      · exact hv t
    rw [hvec, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
      isHamiltonianVectorField_iff.1 hX, hslope]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ -b) fun t _ ↦ key _).trans ?_
  simp

end IsHamiltonianVectorField

namespace IsMomentMap

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {a : InfinitesimalAction 𝔤 I M}
  {μ : M → Module.Dual ℝ 𝔤}

/-- **The homotopy operator on the fundamental vector field of a level homotopy.** Let `μ` be a
moment map for `σ`, and let `Φ : P × [0, 1] → M` be a smooth homotopy along which `μ` moves
linearly from `c₀` to `c₁`, `μ (Φ (p, t)) = c₀ + t (c₁ - c₀)`. If `Φ` carries a tangent vector `v`
at `p` to the fundamental vector field `Z_M` at every time, then the one-form `h (Φ^* σ)` takes
the value `-(c₁ - c₀)(Z)` on `v`. For a free action, with `v` the value at `p` of the fundamental
vector field of `Z` on `P`, this is the normalization `α (Z_P) = -Z` of a connection `α` with
`h (Φ^* σ) = ⟨c₁ - c₀, α⟩` on vertical vectors. -/
theorem homotopyOperator_mpullback_apply_eq_neg (h : σ.IsMomentMap a μ)
    (hΦ : ContMDiff (J.prod (𝓡∂ 1)) I ∞ Φ) {c₀ c₁ : Module.Dual ℝ 𝔤}
    (hμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) {Z : 𝔤} {p : P} {v : TangentSpace J p}
    (hv : ∀ t, mfderiv (J.prod (𝓡∂ 1)) I Φ (p, t) (v, 0) = a Z (Φ (p, t))) :
    homotopyOperator (SmoothForm.mpullback Φ hΦ σ).val p ![v] = -(c₁ - c₀) Z :=
  (h.isHamiltonianVectorField Z).homotopyOperator_mpullback_apply_eq_neg hΦ (a := c₀ Z)
    (fun p t ↦ by simp [hμ p t]) (fun t ↦ h.mdifferentiableAt Z _) hv

end IsMomentMap

end SmoothTwoForm

namespace SmoothForm

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {B : Type*} [TopologicalSpace B] [ChartedSpace H'' B]
  [IsManifold K ∞ B]

/-- **The variation of the reduced forms along a homotopy of levels.** Let `σ` be a closed
`(k + 1)`-form on `M`, `Φ : P × [0, 1] → M` a smooth homotopy and `π : P → B` a smooth map, and let
`ω₀` and `ω₁` be `(k + 1)`-forms on `B` with `π^* ω₀ = Φ_0^* σ` and `π^* ω₁ = Φ_1^* σ`, as for the
reduced forms of two levels identified with `B` through the end slices `Φ_0` and `Φ_1`. Then the
pullback of their difference is the exterior derivative of the homotopy operator of `Φ^* σ`:
`π^* (ω₁ - ω₀) = d (h (Φ^* σ))`. For the reduced symplectic forms, `k = 1`, the one-form
`h (Φ^* σ)` is normalized on the fundamental vector fields by
`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`. -/
theorem mpullback_sub_eq_mextDeriv_homotopyOperator {k : ℕ} {σ : SmoothForm I M ℝ (k + 1)}
    (hσ : σ.IsClosed) (hΦ : ContMDiff (J.prod (𝓡∂ 1)) I ∞ Φ) {π : P → B} (hπ : ContMDiff J K ∞ π)
    {ω₀ ω₁ : SmoothForm K B ℝ (k + 1)}
    (h₀ : mpullback π hπ ω₀ =
      mpullback (fun p ↦ Φ (p, 0)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ)
    (h₁ : mpullback π hπ ω₁ =
      mpullback (fun p ↦ Φ (p, 1)) (hΦ.comp (contMDiff_id.prodMk contMDiff_const)) σ) :
    (mpullback π hπ (ω₁ - ω₀)).val = mextDeriv (homotopyOperator (mpullback Φ hΦ σ).val) := by
  have : IsManifold J 2 P := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hd := mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv
    (hΦ.of_le (by simp)) (σ.isSmoothForm.of_le (by simp))
  rw [(isClosed_def σ).1 hσ, TauCeti.mpullback_zero, homotopyOperator_zero, add_zero] at hd
  rw [coe_mpullback Φ hΦ σ, hd, map_sub, h₀, h₁, Submodule.coe_sub, coe_mpullback,
    coe_mpullback]

end SmoothForm

end TauCeti
