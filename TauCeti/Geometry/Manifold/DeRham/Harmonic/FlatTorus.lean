/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Isometry
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.CoordinateForm
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.InvariantForm

/-!
# Harmonic forms and Betti numbers of the flat torus

On the flat torus `Tⁿ = ℝⁿ / ℤⁿ` (`TauCeti.FlatTorus n`), with its flat metric and the standard
orientation (`TauCeti.FlatTorus.orientation`), this file determines the harmonic forms: in every
degree `k ≤ n` they are exactly the constant forms `TauCeti.FlatTorus.constForm α`, the forms with
the same value `α ∈ ⋀ᵏ (ℝⁿ)*` at every point
(`TauCeti.FlatTorus.harmonicForms_eq_range_constForm`). By the Hodge theorem the de Rham
cohomology of `Tⁿ` in degree `k` therefore has dimension `n.choose k`
(`TauCeti.FlatTorus.finrank_deRhamCohomology`), the `k`-th Betti number of the torus.

* **Harmonic forms are invariant.** A translation `τ_v` of the torus
  (`TauCeti.FlatTorus.translate`) is an orientation-preserving isometry, homotopic to the
  identity, so it fixes every harmonic form `φ`
  (`TauCeti.IsLocalRiemannianIsometry.mpullback_eq_self_of_mem_harmonicForms`): `τ_v^* φ` is
  harmonic and has the de Rham class of `φ`, whose only harmonic representative is `φ`. A form
  fixed by every translation is constant (`TauCeti.FlatTorus.mem_range_constForm_iff`).
* **Constant forms are harmonic**, being closed and coclosed
  (`TauCeti.FlatTorus.constForm_mem_harmonicForms`).
* **Dimension count.** Sending `α` to `constForm α` is a linear isomorphism from the alternating
  `k`-forms on `ℝⁿ` onto the harmonic `k`-forms
  (`TauCeti.FlatTorus.continuousAlternatingMapEquivHarmonicForms`), whose dimension is
  `dim ⋀ᵏ ℝⁿ = n.choose k` (`TauCeti.FlatTorus.finrank_harmonicForms`). The Hodge isomorphism
  `TauCeti.harmonicFormsEquivDeRhamCohomology` carries this to `H^k_dR(Tⁿ)`, and above the top
  degree both sides vanish.

For instance on the flat two-torus the harmonic one-forms are the forms `a dx₀ + b dx₁` with
constant `a, b`, so `b₁(T²) = 2`, and on the flat circle `ℝ / ℤ` they are the constant multiples of
`dx`, so `b₁(S¹) = 1`. In the top degree of `T²` the constant multiples `c dx₀ ∧ dx₁`
(`TauCeti.FlatTorus.funVolumeForm` of a constant function) are also seen to be harmonic directly,
since their Hodge Laplacian vanishes by `TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`
(`TauCeti.FlatTorus.funVolumeForm_const_mem_harmonicForms`), and each is its own harmonic
projection (`TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`), for the harmonic
projection of `TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree`. In every dimension the
constant multiples `c dxᵢ` of a coordinate one-form (`TauCeti.FlatTorus.funDx` of a constant
function) are constant forms (`TauCeti.FlatTorus.funDx_const`), and so harmonic
(`TauCeti.FlatTorus.funDx_const_mem_harmonicForms`); likewise `TauCeti.FlatTorus.funCoord` of a
constant function is a constant `0`-form (`TauCeti.FlatTorus.funCoord_const`).

## Main definitions

* `TauCeti.FlatTorus.continuousAlternatingMapEquivHarmonicForms`: the isomorphism from the
  alternating `k`-forms on `ℝⁿ` onto the harmonic `k`-forms of the flat torus, sending `α` to the
  constant form with value `α`.

## Main results

* `TauCeti.FlatTorus.harmonicForms_eq_range_constForm`: the harmonic forms of the flat torus are
  the constant forms.
* `TauCeti.FlatTorus.finrank_harmonicForms`: the harmonic `k`-forms have dimension `n.choose k`.
* `TauCeti.FlatTorus.finrank_deRhamCohomology`: **the Betti numbers of the torus**,
  `dim H^k_dR(Tⁿ) = n.choose k` in every degree `k`.
* `TauCeti.FlatTorus.funVolumeForm_const_mem_harmonicForms`,
  `TauCeti.FlatTorus.harmonicProjectionTop_funVolumeForm_const`: `c dx₀ ∧ dx₁` is harmonic.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem, with the flat torus as an
  example) and §6.10 (the Green operator).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82, 1982, §5
  (the de Rham cohomology of the torus, by the Künneth formula).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

/-! ### The harmonic forms of the flat torus -/

section Harmonic

variable {n k l : ℕ}

/-- **The constant forms of the flat torus are harmonic**, being closed and coclosed. -/
theorem constForm_mem_harmonicForms (hkl : k + l = n) (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) :
    constForm α ∈ harmonicForms (orientation n) hkl := by
  rcases k with _ | k
  · rw [mem_harmonicForms_zero_iff]
    exact mextDerivₗ_constForm α
  · rw [mem_harmonicForms_add_one_iff]
    exact ⟨mextDerivₗ_constForm α, codifferential_constForm hkl α⟩

/-- **The harmonic forms of the flat torus are the constant forms**: in every degree `k ≤ n`, a
`k`-form on `ℝⁿ / ℤⁿ` is harmonic if and only if it takes the same value `α ∈ ⋀ᵏ (ℝⁿ)*` at every
point. -/
theorem harmonicForms_eq_range_constForm (hkl : k + l = n) :
    harmonicForms (orientation n) hkl = LinearMap.range constForm := by
  -- A harmonic form is fixed by the translations, orientation-preserving isometries homotopic to
  -- the identity, so it is constant.
  refine le_antisymm (fun φ hφ ↦ mem_range_constForm_iff.2 fun v ↦
    (isLocalRiemannianIsometry_translate v).mpullback_eq_self_of_mem_harmonicForms
      (isOrientationPreservingAt_translate v) (deRhamCohomology_map_translate v k) hkl hφ) ?_
  rintro _ ⟨α, rfl⟩
  exact constForm_mem_harmonicForms hkl α

/-- The harmonic `k`-forms of the flat torus `ℝⁿ / ℤⁿ` are a copy of the alternating `k`-forms on
`ℝⁿ`: sending `α` to the constant form with value `α` is a linear isomorphism onto the harmonic
forms. -/
def continuousAlternatingMapEquivHarmonicForms (hkl : k + l = n) :
    ((ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] harmonicForms (orientation n) hkl :=
  (LinearEquiv.ofInjective constForm constForm_injective).trans
    (LinearEquiv.ofEq _ _ (harmonicForms_eq_range_constForm hkl).symm)

/-- The isomorphism `continuousAlternatingMapEquivHarmonicForms` sends `α` to the constant form
with value `α`. -/
@[simp]
theorem coe_continuousAlternatingMapEquivHarmonicForms_apply (hkl : k + l = n)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) :
    (continuousAlternatingMapEquivHarmonicForms hkl α : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ k) =
      constForm α :=
  (rfl)

/-- The inverse of `continuousAlternatingMapEquivHarmonicForms` sends a harmonic form to its
constant value, read at the origin. -/
@[simp]
theorem continuousAlternatingMapEquivHarmonicForms_symm_apply (hkl : k + l = n)
    (φ : harmonicForms (orientation n) hkl) :
    (continuousAlternatingMapEquivHarmonicForms hkl).symm φ =
      (φ : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ k).val (mk 0) := by
  obtain ⟨α, hα⟩ : (φ : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ k) ∈ LinearMap.range constForm :=
    harmonicForms_eq_range_constForm hkl ▸ φ.property
  rw [(LinearEquiv.symm_apply_eq _).2 (Subtype.ext
    (hα.symm.trans (coe_continuousAlternatingMapEquivHarmonicForms_apply hkl α).symm)), ← hα]
  exact ContinuousAlternatingMap.ext fun w ↦ (constForm_apply α (mk 0) w).symm

/-- **The harmonic `k`-forms of the flat torus `ℝⁿ / ℤⁿ` have dimension `n.choose k`**, that of
the alternating `k`-forms on `ℝⁿ`. -/
theorem finrank_harmonicForms (hkl : k + l = n) :
    Module.finrank ℝ (harmonicForms (orientation n) hkl) = n.choose k := by
  rw [← (continuousAlternatingMapEquivHarmonicForms hkl).finrank_eq,
    ← (alternatingFormEquiv (ℝ^n) k).finrank_eq, exteriorPower.finrank_eq,
    finrank_euclideanSpace_fin]

/-- **The Betti numbers of the torus**: the de Rham cohomology of `ℝⁿ / ℤⁿ` in degree `k` has
dimension `n.choose k`. For `k ≤ n` this is the dimension of the harmonic `k`-forms, by the Hodge
theorem; above the top degree there are no nonzero `k`-forms. -/
theorem finrank_deRhamCohomology (k : ℕ) :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, ℝ^n) (FlatTorus n) k) = n.choose k := by
  rcases le_or_gt k n with hk | hk
  · obtain ⟨l, hkl⟩ := Nat.exists_eq_add_of_le hk
    rw [← (harmonicFormsEquivDeRhamCohomology (orientation n) hkl.symm).finrank_eq,
      finrank_harmonicForms]
  · rw [Nat.choose_eq_zero_of_lt hk]
    have := subsingleton_deRhamCohomology_of_finrank_lt 𝓘(ℝ, ℝ^n) (FlatTorus n)
      (k := k) (by rwa [finrank_euclideanSpace_fin])
    exact Module.finrank_zero_of_subsingleton

end Harmonic

/-! ### Constant area forms on the flat two-torus -/

/-- `c dx₀ ∧ dx₁` is harmonic on the flat torus. -/
theorem funVolumeForm_const_mem_harmonicForms (c : ℝ) :
    funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) ∈
      harmonicForms (orientation 2) (by norm_num : 1 + 1 + 0 = 2) := by
  rw [mem_harmonicForms, hodgeLaplacian_funVolumeForm _ _ contDiff_const (fun _ ↦ rfl)
      contDiff_const (fun _ ↦ rfl) (deriv_const' c) (deriv_const' (0 : ℝ)), neg_eq_zero,
    funVolumeForm_eq_smul _ _ contDiff_const (fun _ ↦ rfl) 0 fun _ ↦ (zero_mul (1 : ℝ)).symm,
    zero_smul]

/-- `c dx₀ ∧ dx₁` is its own harmonic projection. -/
theorem harmonicProjectionTop_funVolumeForm_const (c : ℝ) :
    (harmonicProjectionTop (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
        (funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl)) :
        SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2) =
      funVolumeForm (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) :=
  coe_harmonicProjectionTop_of_mem _ _ (funVolumeForm_const_mem_harmonicForms c)

/-! ### Constant coordinate one-forms -/

/-- The function `g(xᵢ)` of a constant function `c` is the constant `0`-form with value `c`. -/
theorem funCoord_const {n : ℕ} (i : Fin n) (c : ℝ) :
    funCoord i (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) =
      constForm (ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ^n) (Fin 0) c) := by
  refine mpullback_mk_injective (Subtype.ext (funext fun x ↦ ?_))
  ext v
  rw [mpullback_mk_constForm, SmoothForm.coe_mpullback _ contMDiff_mk, SmoothForm.const_apply]
  exact (mpullback_mk_funCoord_apply i _ _ x v).trans (by simp)

/-- `g(xᵢ) dxᵢ` for a constant function `c` is the constant one-form `c dxᵢ`, whose value is `c`
times the coordinate covector `dxᵢ = ⟪eᵢ, ·⟫`. -/
theorem funDx_const {n : ℕ} (i : Fin n) (c : ℝ) :
    funDx i (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) =
      constForm (c • ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ^n) ℝ 0
        (EuclideanSpace.proj i)) := by
  refine mpullback_mk_injective (Subtype.ext (funext fun x ↦ ?_))
  ext v
  rw [mpullback_mk_constForm, SmoothForm.coe_mpullback _ contMDiff_mk, SmoothForm.const_apply]
  -- The tangent spaces of `ℝⁿ` are `ℝⁿ`, and `fromTangentSpace` is the identity.
  exact mpullback_mk_funDx_apply i _ _ x v

/-- `c dxᵢ` is harmonic on the flat torus `ℝⁿ / ℤⁿ`, being a constant form
(`TauCeti.FlatTorus.funDx_const`). -/
theorem funDx_const_mem_harmonicForms {n l : ℕ} (i : Fin n) (hl : 1 + l = n) (c : ℝ) :
    funDx i (fun _ ↦ c) contDiff_const (fun _ ↦ rfl) ∈ harmonicForms (orientation n) hl :=
  funDx_const i c ▸ constForm_mem_harmonicForms hl _

end FlatTorus

end TauCeti
