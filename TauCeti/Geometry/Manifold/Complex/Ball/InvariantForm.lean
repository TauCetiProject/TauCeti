/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Ball.Isometry
import TauCeti.Analysis.InnerProductSpace.BilinearForm.UnitaryInvariant
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Invariant two-forms on the complex unit ball

The group `U(1, q)` acts transitively on the open unit ball `B` of `EuclideanSpace ℂ q` by
holomorphic maps, preserving the Kähler form `ω = -i∂∂bar log (1 - ‖x‖²)`
(`TauCeti.ComplexUnitBall.mpullback_smul_kahlerForm`). This file shows that `ω` is, up to a
constant, the only invariant two-form:

* a smooth real two-form `σ` on `B` is `U(1, q)`-invariant exactly when `σ = c • ω` for a real
  constant `c` (`TauCeti.ComplexUnitBall.forall_mpullback_smul_eq_iff`);
* an invariant two-form is Kähler exactly when `σ = c • ω` with `c > 0`
  (`TauCeti.ComplexUnitBall.isKahler_iff_exists_pos_eq_smul_kahlerForm`). In particular the
  invariant Kähler forms on `B` are the positive multiples of `ω`, and `ω` is singled out among them
  by its normalization `ω₀ = i Σ dx_j ∧ dxbar_j` at the origin.

The proof reduces to the origin by transitivity. The stabilizer of the origin contains the unitary
maps `x ↦ L x`, whose differential at the origin is `L`, so the value of `σ` at the origin is a real
alternating form on `EuclideanSpace ℂ q` invariant under the unitary group; such a form is a
multiple of `Im ⟪v, w⟫` (`LinearMap.BilinForm.IsAlt.exists_forall_eq_mul_im_inner`), and so of
`ω₀(v, w) = 2 Im ⟪v, w⟫`.

## Main results

* `TauCeti.ComplexUnitBall.exists_eq_smul_kahlerForm_of_forall_mpullback_smul_eq`: every
  `U(1, q)`-invariant two-form on the ball is a constant multiple of `ω`.
* `TauCeti.ComplexUnitBall.forall_mpullback_smul_eq_iff`: the invariant two-forms are exactly the
  constant multiples of `ω`.
* `TauCeti.ComplexUnitBall.isKahler_iff_exists_pos_eq_smul_kahlerForm`: **the invariant Kähler
  forms on the ball are the positive multiples of `ω`.**

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Matrix.GeneralLinearGroup TauCeti.Matrix
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.ComplexUnitBall

open SmoothAlmostComplexStructure

variable {q : Type*} [Fintype q] [DecidableEq q]

local notation "𝔼" => EuclideanSpace ℂ q
local notation "𝔹" => ComplexUnitBall (EuclideanSpace ℂ q)

/-- A two-form on the ball invariant under `g ∈ U(1, q)` takes the same values at `x` and at
`g • x`, on tangent vectors related by the differential of `g`. -/
private theorem eval₂_smul_mfderiv_of_mpullback_smul_eq {σ : SmoothTwoForm 𝓘(ℝ, 𝔼) 𝔹}
    {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (hσ : SmoothForm.mpullback (g • · : 𝔹 → 𝔹) (contMDiff_const_smul g) σ = σ) (x : 𝔹)
    (v w : TangentSpace 𝓘(ℝ, 𝔼) x) :
    σ.eval₂ (g • x) (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (g • ·) x v)
        (mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (g • ·) x w) =
      σ.eval₂ x v w := by
  rw [← SmoothForm.eval₂_mpullback (g • · : 𝔹 → 𝔹) (contMDiff_const_smul g) σ x v w, hσ]

/-- The value at the origin of a `U(1, q)`-invariant two-form on the ball is a constant multiple
of the value of `ω` there. -/
private theorem exists_eval₂_zero_eq_mul_of_forall_mpullback_smul_eq
    {σ : SmoothTwoForm 𝓘(ℝ, 𝔼) 𝔹}
    (hσ : ∀ g : indefiniteUnitaryGroup (Fin 1) q ℂ,
      SmoothForm.mpullback (g • · : 𝔹 → 𝔹) (contMDiff_const_smul g) σ = σ) :
    ∃ c : ℝ, ∀ v w : 𝔼, σ.eval₂ (0 : 𝔹) v w = c * kahlerForm.eval₂ (0 : 𝔹) v w := by
  -- The value of `σ` at the origin, as a real bilinear form on `𝔼`.
  let β : LinearMap.BilinForm ℝ 𝔼 := LinearMap.mk₂ ℝ (fun v w ↦ σ.eval₂ (0 : 𝔹) v w)
    (fun v v' w ↦ SmoothBundleForm.eval₂_add_left σ 0 v v' w)
    (fun c v w ↦ SmoothBundleForm.eval₂_smul_left σ 0 c v w)
    (fun v w w' ↦ SmoothBundleForm.eval₂_add_right σ 0 v w w')
    (fun c v w ↦ SmoothBundleForm.eval₂_smul_right σ 0 c v w)
  -- `β` evaluates `σ` at the origin. This is `LinearMap.mk₂_apply`, except that the values of `σ`
  -- lie in the fibre `Trivial 𝔹 ℝ 0`, which is `ℝ` only by definition.
  have hβ_apply (v w : 𝔼) : β v w = σ.eval₂ (0 : 𝔹) v w := rfl
  have hβ : β.IsAlt := fun v ↦ SmoothBundleForm.eval₂_self σ 0 v
  -- It is invariant under the unitary maps, which are the actions of elements fixing the origin.
  have hinv (L : 𝔼 ≃ₗᵢ[ℂ] 𝔼) (v w : 𝔼) : β (L v) (L w) = β v w := by
    obtain ⟨g, hg⟩ := indefiniteUnitaryGroup.exists_ballMap_eq_linearIsometryEquiv L
    have hg0 : g • (0 : 𝔹) = 0 := ext (by rw [coe_smul, coe_zero, hg, map_zero])
    have hD (u : 𝔼) : mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (g • · : 𝔹 → 𝔹) 0 u = L u := by
      rw [mfderiv_smul_apply, hg, LinearIsometryEquiv.fderiv]
      -- The two sides are `L u`, typed as a tangent vector at `g • 0` and as a vector of `𝔼`.
      rfl
    have h := eval₂_smul_mfderiv_of_mpullback_smul_eq (hσ g) 0 v w
    rw [hD, hD, hg0] at h
    rw [hβ_apply, hβ_apply, h]
  obtain ⟨c, hc⟩ := hβ.exists_forall_eq_mul_im_inner hinv
  refine ⟨c / 2, fun v w ↦ ?_⟩
  rw [← hβ_apply, hc, eval₂_kahlerForm_zero]
  ring

/-- **The invariant two-forms on the ball are multiples of `ω`.** Every smooth real two-form on
the complex unit ball that is invariant under `U(1, q)` is a constant multiple of the Kähler form
`ω = -i∂∂bar log (1 - ‖x‖²)`. -/
theorem exists_eq_smul_kahlerForm_of_forall_mpullback_smul_eq {σ : SmoothTwoForm 𝓘(ℝ, 𝔼) 𝔹}
    (hσ : ∀ g : indefiniteUnitaryGroup (Fin 1) q ℂ,
      SmoothForm.mpullback (g • · : 𝔹 → 𝔹) (contMDiff_const_smul g) σ = σ) :
    ∃ c : ℝ, σ = c • kahlerForm := by
  obtain ⟨c, hc⟩ := exists_eval₂_zero_eq_mul_of_forall_mpullback_smul_eq hσ
  refine ⟨c, SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_⟩
  -- Move `x` to the origin by an element `g` of `U(1, q)`; both forms are `g`-invariant.
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (indefiniteUnitaryGroup (Fin 1) q ℂ) x 0
  have hω : SmoothForm.mpullback (g • · : 𝔹 → 𝔹) (contMDiff_const_smul g) (c • kahlerForm) =
      c • kahlerForm := by
    rw [SmoothForm.mpullback_smul, mpullback_smul_kahlerForm]
  rw [← eval₂_smul_mfderiv_of_mpullback_smul_eq (hσ g),
    ← eval₂_smul_mfderiv_of_mpullback_smul_eq hω, SmoothForm.eval₂_smul, smul_eq_mul]
  -- The tangent spaces at `g • x` and at the origin are both `𝔼`, so `hg` rewrites the point.
  generalize mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (g • · : 𝔹 → 𝔹) x v = v'
  generalize mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (g • · : 𝔹 → 𝔹) x w = w'
  rw [hg]
  exact hc v' w'

/-- **Characterization of the invariant two-forms on the ball**: a smooth real two-form on the
complex unit ball is invariant under `U(1, q)` exactly when it is a constant multiple of the
Kähler form `ω`. -/
theorem forall_mpullback_smul_eq_iff {σ : SmoothTwoForm 𝓘(ℝ, 𝔼) 𝔹} :
    (∀ g : indefiniteUnitaryGroup (Fin 1) q ℂ,
      SmoothForm.mpullback (g • · : 𝔹 → 𝔹) (contMDiff_const_smul g) σ = σ) ↔
      ∃ c : ℝ, σ = c • kahlerForm := by
  refine ⟨exists_eq_smul_kahlerForm_of_forall_mpullback_smul_eq, ?_⟩
  rintro ⟨c, rfl⟩ g
  rw [SmoothForm.mpullback_smul, mpullback_smul_kahlerForm]

/-- **The invariant Kähler forms on the ball are the positive multiples of `ω`.** A
`U(1, q)`-invariant smooth real two-form on the complex unit ball is a Kähler form exactly when it
is `c • ω` for a constant `c > 0`, where `ω = -i∂∂bar log (1 - ‖x‖²)`. -/
theorem isKahler_iff_exists_pos_eq_smul_kahlerForm {σ : SmoothTwoForm 𝓘(ℝ, 𝔼) 𝔹}
    (hσ : ∀ g : indefiniteUnitaryGroup (Fin 1) q ℂ,
      SmoothForm.mpullback (g • · : 𝔹 → 𝔹) (contMDiff_const_smul g) σ = σ) :
    σ.IsKahler (ofComplexManifold 𝔼 𝔹) ↔ ∃ c : ℝ, 0 < c ∧ σ = c • kahlerForm := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := exists_eq_smul_kahlerForm_of_forall_mpullback_smul_eq hσ
    rcases subsingleton_or_nontrivial 𝔼 with h𝔼 | h𝔼
    · -- In dimension zero every tangent space is trivial, so all two-forms agree. The tangent
      -- space `TangentSpace 𝓘(ℝ, 𝔼) x` is `𝔼` by definition, which carries the instance.
      refine ⟨1, one_pos, SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_⟩
      rw [show v = 0 from Subsingleton.elim (α := 𝔼) v 0, SmoothBundleForm.eval₂_zero_left,
        SmoothBundleForm.eval₂_zero_left]
    · -- Otherwise compare the positivity of `σ` and of `ω` on a nonzero tangent vector.
      refine ⟨c, ?_, rfl⟩
      -- A nonzero vector of `𝔼`, typed as a tangent vector at the origin.
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace 𝓘(ℝ, 𝔼) (0 : 𝔹), v ≠ 0 := exists_ne (0 : 𝔼)
      have h := SmoothTwoForm.tames_iff.1 hK.compatible.tames 0 v hv
      rw [SmoothForm.eval₂_smul, smul_eq_mul] at h
      exact pos_of_mul_pos_left h
        (SmoothTwoForm.tames_iff.1 isKahler_kahlerForm.compatible.tames 0 v hv).le
  · rintro ⟨c, hc, rfl⟩
    exact SmoothTwoForm.isKahler_ofComplexManifold_iff.2
      ⟨isClosed_kahlerForm.smul c, isKahler_kahlerForm.compatible.smul hc⟩

end TauCeti.ComplexUnitBall
