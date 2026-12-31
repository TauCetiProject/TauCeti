/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Complex

/-!
# The codifferential of complex-valued forms

On an oriented Riemannian manifold `M` of dimension `m = k + 1 + l` with a smooth metric, the
codifferential of real-valued smooth forms `d* = (-1) ^ (m (k + 2) + 1) ⋆ d ⋆`
(`TauCeti.SmoothForm.codifferential`) extends complex-linearly to complex-valued smooth forms,
acting on real and imaginary parts: `d*(α + i β) = d*α + i d*β`
(`TauCeti.SmoothForm.complexCodifferential`). It is given by the same formula
`(-1) ^ (m (k + 2) + 1) ⋆ d ⋆` with the complex-linear Hodge star
(`TauCeti.SmoothForm.complexHodgeStar`) and the exterior derivative of complex-valued forms
(`TauCeti.SmoothForm.complexCodifferential_apply`). It squares to zero, does not depend on the
orientation, commutes with conjugation of the coefficients, and satisfies the sign identities
`⋆d*β = (-1) ^ (k + 1) d⋆β` and `⋆dα = (-1) ^ (k + 1) d*⋆α` of the real codifferential.

On a complex manifold with a Hermitian metric, `d = ∂ + ∂bar` splits by bidegree, and the formal
adjoint `∂bar* = -⋆ ∂ ⋆` of `∂bar` is the component of `d*` of type `(p, q - 1)` on forms of type
`(p, q)` (Demailly, Chapter VI, §5); the operators `d*` and `⋆` of that formula are the ones
defined here.

## Main definitions

* `TauCeti.SmoothForm.complexCodifferential o hkl`: the codifferential of complex-valued smooth
  `(k + 1)`-forms.
* `TauCeti.SmoothForm.complexCodifferentialOrZero o k` extends this map by zero above the
  dimension, so compositions with degree-raising operators need no bounds.

## Main results

* `TauCeti.SmoothForm.complexCodifferential_mapCoeff_ofRealCLM`,
  `TauCeti.SmoothForm.mapCoeff_reCLM_complexCodifferential`,
  `TauCeti.SmoothForm.mapCoeff_imCLM_complexCodifferential`: it extends the real codifferential and
  acts on real and imaginary parts.
* `TauCeti.SmoothForm.complexCodifferential_apply`: `d* = (-1) ^ (m (k + 2) + 1) ⋆ d ⋆`.
* `TauCeti.SmoothForm.complexHodgeStar_complexCodifferential`: `⋆d*β = (-1) ^ (k + 1) d⋆β`.
* `TauCeti.SmoothForm.complexHodgeStar_mextDeriv`: `⋆dα = (-1) ^ (k + 1) d*⋆α`.
* `TauCeti.SmoothForm.complexCodifferential_complexCodifferential`: `d* d* = 0`.
* `complexCodifferentialOrZero_eq` and `complexCodifferentialOrZero_eq_zero` give its two cases.
  The extension still squares to zero, is independent of orientation and commutes with conjugation.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 and §7 (the
  codifferential of complex-valued forms and the formal adjoints of `∂` and `∂bar`).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- The **codifferential of complex-valued smooth `(k + 1)`-forms** on an oriented Riemannian
manifold of dimension `m = k + 1 + l`: the complexification `d*(α + i β) = d*α + i d*β` of the
codifferential of real-valued forms. -/
def complexCodifferential (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    SmoothForm I M ℂ (k + 1) →ₗ[ℂ] SmoothForm I M ℂ k :=
  complexifyLinearMap (codifferential o hkl)

/-- The codifferential of complex-valued forms is the complexification of the real
codifferential. -/
theorem complexCodifferential_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    complexCodifferential o hkl = complexifyLinearMap (codifferential o hkl) :=
  (rfl)

/-- The codifferential of complex-valued forms extends the codifferential of real-valued forms. -/
@[simp]
theorem complexCodifferential_mapCoeff_ofRealCLM (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ (k + 1)) :
    complexCodifferential o hkl (mapCoeff Complex.ofRealCLM α) =
      mapCoeff Complex.ofRealCLM (codifferential o hkl α) :=
  complexifyLinearMap_mapCoeff_ofRealCLM _ α

/-- The real part of `d*β` is the codifferential of the real part of `β`. -/
@[simp]
theorem mapCoeff_reCLM_complexCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℂ (k + 1)) :
    mapCoeff Complex.reCLM (complexCodifferential o hkl β) =
      codifferential o hkl (mapCoeff Complex.reCLM β) :=
  mapCoeff_reCLM_complexifyLinearMap _ β

/-- The imaginary part of `d*β` is the codifferential of the imaginary part of `β`. -/
@[simp]
theorem mapCoeff_imCLM_complexCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℂ (k + 1)) :
    mapCoeff Complex.imCLM (complexCodifferential o hkl β) =
      codifferential o hkl (mapCoeff Complex.imCLM β) :=
  mapCoeff_imCLM_complexifyLinearMap _ β

/-- The codifferential of complex-valued forms commutes with conjugation of the coefficients. -/
theorem mapCoeff_conj_complexCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℂ (k + 1)) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (complexCodifferential o hkl β) =
      complexCodifferential o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) :=
  mapCoeff_conj_complexifyLinearMap _ β

/-- The codifferential of complex-valued forms is `(-1) ^ (m (k + 2) + 1) ⋆ d ⋆`, for the
complex-linear Hodge star. -/
theorem complexCodifferential_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hlk : l + 1 + k = m) (β : SmoothForm I M ℂ (k + 1)) :
    complexCodifferential o hkl β =
      (-1 : ℝ) ^ (m * (k + 2) + 1) •
        complexHodgeStar o hlk (mextDerivₗ I l (complexHodgeStar o hkl β)) :=
  ext_mapCoeff_reCLM_imCLM (by simp [codifferential_apply o hkl hlk, ← mextDerivₗ_mapCoeff])
    (by simp [codifferential_apply o hkl hlk, ← mextDerivₗ_mapCoeff])

/-- Reversing the orientation does not change the codifferential of complex-valued forms. -/
@[simp]
theorem complexCodifferential_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : complexCodifferential (-o) hkl = complexCodifferential o hkl := by
  rw [complexCodifferential_def, complexCodifferential_def, codifferential_neg_orientation]

/-- **The Hodge star of the codifferential**: `⋆d*β = (-1) ^ (k + 1) d⋆β` for a complex-valued
`(k + 1)`-form `β`. -/
theorem complexHodgeStar_complexCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (β : SmoothForm I M ℂ (k + 1)) :
    complexHodgeStar o hkl' (complexCodifferential o hkl β) =
      (-1 : ℝ) ^ (k + 1) • mextDerivₗ I l (complexHodgeStar o hkl β) :=
  ext_mapCoeff_reCLM_imCLM
    (by simp [hodgeStar_codifferential o hkl hkl', ← mextDerivₗ_mapCoeff])
    (by simp [hodgeStar_codifferential o hkl hkl', ← mextDerivₗ_mapCoeff])

/-- **The Hodge star of the exterior derivative**: `⋆dα = (-1) ^ (k + 1) d*⋆α` for a
complex-valued `k`-form `α`. -/
theorem complexHodgeStar_mextDeriv (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m)
    (hlk : l + 1 + k = m) (hkl' : k + 1 + l = m) (α : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl' (mextDerivₗ I k α) =
      (-1 : ℝ) ^ (k + 1) • complexCodifferential o hlk (complexHodgeStar o hkl α) :=
  ext_mapCoeff_reCLM_imCLM
    (by simp [← mextDerivₗ_mapCoeff, hodgeStar_mextDeriv o hkl hlk hkl'])
    (by simp [← mextDerivₗ_mapCoeff, hodgeStar_mextDeriv o hkl hlk hkl'])

/-- **The codifferential of complex-valued forms squares to zero.** -/
@[simp]
theorem complexCodifferential_complexCodifferential {l' : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (hkl' : k + 1 + 1 + l' = m)
    (β : SmoothForm I M ℂ (k + 1 + 1)) :
    complexCodifferential o hkl (complexCodifferential o hkl' β) = 0 :=
  ext_mapCoeff_reCLM_imCLM (by simp [codifferential_codifferential o hkl hkl'])
    (by simp [codifferential_codifferential o hkl hkl'])

section Extension

variable (o : Manifold.Orientation I M (Fin m))

/-- The complex codifferential, extended by zero on inputs of degree greater than the
dimension. This lets one write commutators with degree-raising operators at the top degree. -/
def complexCodifferentialOrZero (k : ℕ) :
    SmoothForm I M ℂ (k + 1) →ₗ[ℂ] SmoothForm I M ℂ k :=
  if h : k + 1 ≤ m then complexCodifferential o (Nat.add_sub_of_le h) else 0

/-- In the dimension range of the usual codifferential the extension agrees with it. -/
theorem complexCodifferentialOrZero_eq (hkl : k + 1 + l = m) :
    complexCodifferentialOrZero o k = complexCodifferential o hkl := by
  have h : k + 1 ≤ m := by omega
  have hl : m - (k + 1) = l := by omega
  subst l
  exact dite_eq_left h

/-- The extended codifferential vanishes above the dimension. -/
theorem complexCodifferentialOrZero_eq_zero (h : m < k + 1) :
    complexCodifferentialOrZero o k = 0 :=
  dite_eq_right (not_le.mpr h)

/-- The extended codifferential squares to zero in every degree. -/
@[simp]
theorem complexCodifferentialOrZero_complexCodifferentialOrZero
    (β : SmoothForm I M ℂ (k + 1 + 1)) :
    complexCodifferentialOrZero o k (complexCodifferentialOrZero o (k + 1) β) = 0 := by
  by_cases h : k + 1 + 1 ≤ m
  · rw [complexCodifferentialOrZero_eq o (Nat.add_sub_of_le h),
      complexCodifferentialOrZero_eq o (Nat.add_sub_of_le (by omega : k + 1 ≤ m)),
      complexCodifferential_complexCodifferential]
  rw [complexCodifferentialOrZero_eq_zero o (by omega : m < k + 1 + 1),
    LinearMap.zero_apply, map_zero]

/-- Reversing the orientation preserves the extended codifferential. -/
@[simp]
theorem complexCodifferentialOrZero_neg_orientation (k : ℕ) :
    complexCodifferentialOrZero (-o) k = complexCodifferentialOrZero o k := by
  simp only [complexCodifferentialOrZero, complexCodifferential_neg_orientation]

/-- The extended codifferential commutes with conjugation of the coefficients. -/
theorem mapCoeff_conj_complexCodifferentialOrZero (β : SmoothForm I M ℂ (k + 1)) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (complexCodifferentialOrZero o k β) =
      complexCodifferentialOrZero o k (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) := by
  by_cases h : k + 1 ≤ m
  · rw [complexCodifferentialOrZero_eq o (Nat.add_sub_of_le h),
      mapCoeff_conj_complexCodifferential]
  rw [complexCodifferentialOrZero_eq_zero o (not_le.mp h), LinearMap.zero_apply,
    map_zero, LinearMap.zero_apply]

end Extension

end TauCeti.SmoothForm
