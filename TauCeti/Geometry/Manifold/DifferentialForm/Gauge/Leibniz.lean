/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Derivation

/-!
# The graded Leibniz rules of the covariant exterior derivative

Let `A` be a `𝔨`-valued `1`-form, the connection `d + A` of a trivial principal bundle, with the
bracket of `𝔨` given by a continuous bilinear map `β`, and let
`d_A α = dα + [A ∧ α]` be its covariant exterior derivative on `𝔨`-valued forms of every degree
(`TauCeti.gaugeCovariantExtDeriv`). For a `k`-form `α` and an `l`-form `ψ` this file proves:

* **the graded Leibniz rule for a pairing**: if `μ : 𝔨 × 𝔨 → F` is a pairing on which a bilinear
  action `γ` of `𝔨` on `F` acts through the bracket by derivations,
  `γ a (μ u w) = μ ([a, u], w) + μ (u, [a, w])`, then the induced covariant derivative
  `d + γ (A ∧ ·)` of the `F`-valued form `μ (α ∧ ψ)` is
  `μ (d_A α ∧ ψ) + (-1) ^ k μ (α ∧ d_A ψ)`
  (`TauCeti.mextDerivₗ_wedgeWith_add_cast_wedgeWith`);
* **the graded Leibniz rule for the bracket**: for a bracket satisfying the Jacobi identity,
  `d_A [α ∧ ψ] = [d_A α ∧ ψ] + (-1) ^ k [α ∧ d_A ψ]`
  (`TauCeti.gaugeCovariantExtDeriv_wedgeWith`);
* **the paired Leibniz rule**: for an `ad`-invariant real pairing `B`,
  `B ([a, u], w) + B (u, [a, w]) = 0`, the real form `B (α ∧ ψ)` has
  `d B (α ∧ ψ) = B (d_A α ∧ ψ) + (-1) ^ k B (α ∧ d_A ψ)`
  (`TauCeti.mextDerivₗ_wedgeWith_eq_gaugeCovariantExtDeriv`);
* **integration by parts**: on a closed oriented manifold of dimension `k + l + 1`,
  `∫ B (d_A α ∧ ψ) = (-1) ^ (k + 1) ∫ B (α ∧ d_A ψ)`
  (`TauCeti.integralTopFormₗ_wedgeWith_gaugeCovariantExtDeriv`). For a function `α` and an
  `(n - 1)`-form `ψ` this reads `∫ B (d_A α ∧ ψ) = -∫ B (α ∧ d_A ψ)`.

In each identity the wedges on the right have degrees `k + 1 + l` and `k + (l + 1)`; they are
transported to the degree `k + l + 1` of the left side, as in the Leibniz rule
`TauCeti.SmoothForm.mextDerivₗ_wedgeWith` of the exterior derivative. The bracket terms are
handled by `TauCeti.SmoothForm.wedgeWith_wedgeWith_of_derivation`: wedging with `A` along an
action by derivations is a derivation of degree `1`. The case of a `1`-form and a function of the
paired rule, written with `-d_A ξ` for a symmetric `B`, is
`TauCeti.wedgeWith_gaugeCovariantExtDeriv`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer
  (1993), §§11.5 and 11.13.
* D. S. Freed, *Classical Chern–Simons theory, part 1*, Adv. Math. 113 (1995), §1.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable {𝔨 F : Type*} [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) {k l : ℕ}

section Leibniz

variable [IsManifold I 2 M]

/-- **The graded Leibniz rule for a pairing.** Let `γ` be a bilinear action of `𝔨` on `F` under
which every `γ a` acts on the pairing `μ` through the bracket by derivations,
`γ a (μ u w) = μ ([a, u], w) + μ (u, [a, w])`. Then for a `𝔨`-valued `k`-form `α` and `l`-form
`ψ`, the induced covariant derivative `d + γ (A ∧ ·)` of `μ (α ∧ ψ)` is
`μ (d_A α ∧ ψ) + (-1) ^ k μ (α ∧ d_A ψ)`, all terms transported to degree `k + l + 1`. -/
theorem mextDerivₗ_wedgeWith_add_cast_wedgeWith (γ : 𝔨 →L[ℝ] F →L[ℝ] F)
    (μ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] F) (h : ∀ a u w, γ a (μ u w) = μ (β a u) w + μ u (β a w))
    (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k) (ψ : SmoothForm I M 𝔨 l) :
    mextDerivₗ I (k + l) (SmoothForm.wedgeWith μ α ψ) +
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q)
          (Nat.add_comm 1 (k + l)) (SmoothForm.wedgeWith γ A (SmoothForm.wedgeWith μ α ψ)) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q)
          (show k + 1 + l = k + l + 1 by omega)
          (SmoothForm.wedgeWith μ (gaugeCovariantExtDeriv β A α) ψ) +
        (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q)
          (show k + (l + 1) = k + l + 1 by omega)
          (SmoothForm.wedgeWith μ α (gaugeCovariantExtDeriv β A ψ)) := by
  -- Expand `d_A` and the exterior derivative of the wedge; `[A ∧ ·]` is a derivation of degree 1.
  rw [SmoothForm.mextDerivₗ_wedgeWith, SmoothForm.wedgeWith_wedgeWith_of_derivation γ β β μ h,
    gaugeCovariantExtDeriv_def β A α, gaugeCovariantExtDeriv_def β A ψ]
  simp only [map_add, LinearMap.add_apply, SmoothForm.wedgeWith_cast_right,
    SmoothForm.wedgeWith_cast_left]
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    _root_.add_apply, _root_.smul_apply, SmoothForm.cast_apply, smul_add, Function.comp_def,
    Fin.cast_cast, one_mul]
  abel

/-- **The graded Leibniz rule for the bracket.** For a bracket satisfying the Jacobi identity in
the form `[a, [u, w]] = [[a, u], w] + [u, [a, w]]`, the covariant exterior derivative of the
bracket of a `𝔨`-valued `k`-form `α` and `l`-form `ψ` is
`d_A [α ∧ ψ] = [d_A α ∧ ψ] + (-1) ^ k [α ∧ d_A ψ]`, the terms on the right transported from
degrees `k + 1 + l` and `k + (l + 1)` to degree `k + l + 1`. -/
theorem gaugeCovariantExtDeriv_wedgeWith
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) (A : SmoothForm I M 𝔨 1)
    (α : SmoothForm I M 𝔨 k) (ψ : SmoothForm I M 𝔨 l) :
    gaugeCovariantExtDeriv β A (SmoothForm.wedgeWith β α ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q)
          (show k + 1 + l = k + l + 1 by omega)
          (SmoothForm.wedgeWith β (gaugeCovariantExtDeriv β A α) ψ) +
        (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q)
          (show k + (l + 1) = k + l + 1 by omega)
          (SmoothForm.wedgeWith β α (gaugeCovariantExtDeriv β A ψ)) := by
  rw [gaugeCovariantExtDeriv_def]
  exact mextDerivₗ_wedgeWith_add_cast_wedgeWith β β β hJ A α ψ

/-- **The paired Leibniz rule.** For a real pairing `B` invariant under the bracket,
`B ([a, u], w) + B (u, [a, w]) = 0`, the exterior derivative of the real form `B (α ∧ ψ)` of a
`𝔨`-valued `k`-form `α` and `l`-form `ψ` is `B (d_A α ∧ ψ) + (-1) ^ k B (α ∧ d_A ψ)`, the terms
transported from degrees `k + 1 + l` and `k + (l + 1)` to degree `k + l + 1`. -/
theorem mextDerivₗ_wedgeWith_eq_gaugeCovariantExtDeriv (B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
    (hB : ∀ a u w, B (β a u) w + B u (β a w) = 0) (A : SmoothForm I M 𝔨 1)
    (α : SmoothForm I M 𝔨 k) (ψ : SmoothForm I M 𝔨 l) :
    mextDerivₗ I (k + l) (SmoothForm.wedgeWith B α ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show k + 1 + l = k + l + 1 by omega)
          (SmoothForm.wedgeWith B (gaugeCovariantExtDeriv β A α) ψ) +
        (-1 : ℝ) ^ k • LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show k + (l + 1) = k + l + 1 by omega)
          (SmoothForm.wedgeWith B α (gaugeCovariantExtDeriv β A ψ)) := by
  -- The zero action of `𝔨` on `ℝ` acts on `B` by derivations, by invariance.
  have h := mextDerivₗ_wedgeWith_add_cast_wedgeWith β 0 B
    (fun a u w ↦ by rw [hB a u w, zero_apply, zero_apply]) A α ψ
  have h0 : SmoothForm.wedgeWith (0 : 𝔨 →L[ℝ] ℝ →L[ℝ] ℝ) A (SmoothForm.wedgeWith B α ψ) = 0 :=
    Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
      simp [RoughForm.wedgeWith_apply]
  rwa [h0, map_zero, add_zero] at h

/-- **The covariant Leibniz rule for a pairing.** For an `ad`-invariant symmetric bilinear form
`B` and a skew-symmetric bracket, `B(d_A b, ξ) = d B(b, ξ) + B(-d_A ξ ∧ b)` for a `𝔨`-valued
one-form `b` and a `𝔨`-valued function `ξ`: the case `k = 1`, `l = 0` of
`TauCeti.mextDerivₗ_wedgeWith_eq_gaugeCovariantExtDeriv`, with the last wedge swapped by the
symmetry of `B`. -/
theorem wedgeWith_gaugeCovariantExtDeriv (B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (hBβ : ∀ u v w, B (β u v) w = B u (β v w)) (hβ : ∀ a b, β a b = -β b a)
    (A b : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.wedgeWith B (gaugeCovariantExtDeriv β A b) ξ =
      mextDerivₗ I 1 (SmoothForm.wedgeWith B b ξ) +
        SmoothForm.wedgeWith B (-gaugeCovariantDeriv β A ξ) b := by
  have h := mextDerivₗ_wedgeWith_eq_gaugeCovariantExtDeriv β B
    (fun a u w ↦ by rw [hβ a u, map_neg, neg_apply, hBβ, neg_add_cancel]) A b ξ
  rw [gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv,
    SmoothForm.wedgeWith_comm_one_one B hB (gaugeCovariantDeriv β A ξ) b] at h
  simp only [LinearEquiv.cast_apply, cast_eq] at h
  rw [h, map_neg, LinearMap.neg_apply]
  module

end Leibniz

section Integral

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

/-- **Integration by parts for the covariant exterior derivative.** On a closed oriented manifold
of dimension `k + l + 1`, for a real pairing `B` invariant under the bracket,
`B ([a, u], w) + B (u, [a, w]) = 0`, and `𝔨`-valued forms `α` of degree `k` and `ψ` of degree `l`,
`∫ B (d_A α ∧ ψ) = (-1) ^ (k + 1) ∫ B (α ∧ d_A ψ)`, both integrands transported to degree
`k + l + 1`. -/
theorem integralTopFormₗ_wedgeWith_gaugeCovariantExtDeriv (B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
    (hB : ∀ a u w, B (β a u) w + B u (β a w) = 0)
    (o : Manifold.Orientation I M (Fin (k + l + 1))) (A : SmoothForm I M 𝔨 1)
    (α : SmoothForm I M 𝔨 k) (ψ : SmoothForm I M 𝔨 l) :
    SmoothForm.integralTopFormₗ o
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show k + 1 + l = k + l + 1 by omega)
          (SmoothForm.wedgeWith B (gaugeCovariantExtDeriv β A α) ψ)) =
      (-1 : ℝ) ^ (k + 1) * SmoothForm.integralTopFormₗ o
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show k + (l + 1) = k + l + 1 by omega)
          (SmoothForm.wedgeWith B α (gaugeCovariantExtDeriv β A ψ))) := by
  -- Stokes' theorem for `B (α ∧ ψ)`, expanded by the paired Leibniz rule.
  have h := SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o (SmoothForm.wedgeWith B α ψ)
  rw [mextDerivₗ_wedgeWith_eq_gaugeCovariantExtDeriv β B hB A, map_add, map_smul,
    smul_eq_mul] at h
  rw [pow_succ]
  linear_combination h

end Integral

end TauCeti
