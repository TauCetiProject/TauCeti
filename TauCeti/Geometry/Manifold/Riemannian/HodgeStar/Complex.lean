/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic

/-!
# The complex-linear and conjugate Hodge stars of complex-valued forms

Let `M` be an oriented Riemannian manifold of dimension `m = k + l` with a smooth metric. The Hodge
star of real-valued smooth forms (`TauCeti.SmoothForm.hodgeStar`) has two extensions to
complex-valued smooth forms, the manifold counterparts of `Orientation.complexHodgeStar` and
`Orientation.barHodgeStar` on a single complexified exterior power:

* the **complex-linear Hodge star** `⋆(α + i β) = ⋆α + i ⋆β`, for real-valued forms `α` and `β`
  (`TauCeti.SmoothForm.complexHodgeStar`), the complexification of the real star
  (`TauCeti.SmoothForm.complexifyLinearMap`);
* the **conjugate Hodge star** `barStar β = ⋆(conj β)`, conjugate-linear in `β`
  (`TauCeti.SmoothForm.barHodgeStar`).

Both agree with the real star on real-valued forms and square to `(-1) ^ (k l)`, like the real
star (`TauCeti.SmoothForm.hodgeStar_hodgeStar`). The complex-linear star commutes with
conjugation of the coefficients, and on real and imaginary parts the conjugate star is `⋆` and
`-⋆`. On a Hermitian manifold the formal adjoint of `∂bar` is `-⋆ ∂ ⋆` for the complex-linear
star (Demailly, Chapter VI, (5.2)–(5.3)), while the conjugate star gives the Hermitian pairing,
pointwise `α ∧ barStar β = h(β, α) vol` (`Orientation.complexWedgePairing_barHodgeStar`).

## Main definitions

* `TauCeti.SmoothForm.complexHodgeStar o hkl`: the complex-linear Hodge star of complex-valued
  smooth `k`-forms.
* `TauCeti.SmoothForm.barHodgeStar o hkl`: the conjugate Hodge star `β ↦ ⋆(conj β)`.

## Main results

* `TauCeti.SmoothForm.complexHodgeStar_mapCoeff_ofRealCLM`,
  `TauCeti.SmoothForm.barHodgeStar_mapCoeff_ofRealCLM`: both stars extend the real star.
* `TauCeti.SmoothForm.mapCoeff_reCLM_complexHodgeStar`,
  `TauCeti.SmoothForm.mapCoeff_imCLM_complexHodgeStar`,
  `TauCeti.SmoothForm.mapCoeff_reCLM_barHodgeStar`,
  `TauCeti.SmoothForm.mapCoeff_imCLM_barHodgeStar`: their real and imaginary parts.
* `TauCeti.SmoothForm.complexHodgeStar_complexHodgeStar`,
  `TauCeti.SmoothForm.barHodgeStar_barHodgeStar`: `⋆⋆ = (-1) ^ (k l)` and
  `barStar barStar = (-1) ^ (k l)`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3) (the
  complex-linear star and the conjugate star `#` of a Hermitian manifold).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ComplexConjugate ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-! ### The complex-linear Hodge star -/

/-- The **complex-linear Hodge star** of complex-valued smooth `k`-forms on an oriented Riemannian
manifold of dimension `m = k + l`: the complexification `⋆(α + i β) = ⋆α + i ⋆β` of the Hodge star
of real-valued forms. -/
def complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I M ℂ l :=
  complexifyLinearMap (hodgeStar o hkl)

/-- The complex-linear Hodge star is the complexification of the real Hodge star. -/
theorem complexHodgeStar_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    complexHodgeStar o hkl = complexifyLinearMap (hodgeStar o hkl) :=
  (rfl)

/-- The complex-linear Hodge star extends the Hodge star of real-valued forms. -/
@[simp]
theorem complexHodgeStar_mapCoeff_ofRealCLM (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    complexHodgeStar o hkl (mapCoeff Complex.ofRealCLM α) =
      mapCoeff Complex.ofRealCLM (hodgeStar o hkl α) :=
  complexifyLinearMap_mapCoeff_ofRealCLM _ α

/-- The real part of `⋆β` is the Hodge star of the real part of `β`. -/
@[simp]
theorem mapCoeff_reCLM_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (complexHodgeStar o hkl β) =
      hodgeStar o hkl (mapCoeff Complex.reCLM β) :=
  mapCoeff_reCLM_complexifyLinearMap _ β

/-- The imaginary part of `⋆β` is the Hodge star of the imaginary part of `β`. -/
@[simp]
theorem mapCoeff_imCLM_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (complexHodgeStar o hkl β) =
      hodgeStar o hkl (mapCoeff Complex.imCLM β) :=
  mapCoeff_imCLM_complexifyLinearMap _ β

/-- The complex-linear Hodge star commutes with conjugation of the coefficients. -/
theorem mapCoeff_conj_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (complexHodgeStar o hkl β) =
      complexHodgeStar o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) :=
  mapCoeff_conj_complexifyLinearMap _ β

/-- **The square of the complex-linear Hodge star**: `⋆⋆β = (-1) ^ (k l) β` for a complex-valued
`k`-form `β`. -/
theorem complexHodgeStar_complexHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (β : SmoothForm I M ℂ k) :
    complexHodgeStar o hlk (complexHodgeStar o hkl β) = (-1 : ℝ) ^ (k * l) • β :=
  ext_mapCoeff_reCLM_imCLM (by simp [hodgeStar_hodgeStar]) (by simp [hodgeStar_hodgeStar])

/-- Reversing the orientation negates the complex-linear Hodge star. -/
@[simp]
theorem complexHodgeStar_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) : complexHodgeStar (-o) hkl β = -complexHodgeStar o hkl β :=
  ext_mapCoeff_reCLM_imCLM (by simp) (by simp)

/-! ### The conjugate Hodge star -/

/-- The **conjugate Hodge star** `barStar β = ⋆(conj β)` of complex-valued smooth `k`-forms on an
oriented Riemannian manifold of dimension `m = k + l`, conjugate-linear in `β`. -/
def barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℂ k →ₗ⋆[ℂ] SmoothForm I M ℂ l where
  toFun β := complexHodgeStar o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β)
  map_add' β γ := by simp
  map_smul' c β := by simp [mapCoeff_conj_smul]

/-- The conjugate Hodge star is the complex-linear Hodge star of the conjugate form. -/
theorem barHodgeStar_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    barHodgeStar o hkl β =
      complexHodgeStar o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) :=
  (rfl)

/-- The real part of `barStar β` is the Hodge star of the real part of `β`. -/
@[simp]
theorem mapCoeff_reCLM_barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.reCLM (barHodgeStar o hkl β) = hodgeStar o hkl (mapCoeff Complex.reCLM β) := by
  rw [barHodgeStar_apply, mapCoeff_reCLM_complexHodgeStar, mapCoeff_reCLM_mapCoeff_conj]

/-- The imaginary part of `barStar β` is minus the Hodge star of the imaginary part of `β`. -/
@[simp]
theorem mapCoeff_imCLM_barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) :
    mapCoeff Complex.imCLM (barHodgeStar o hkl β) =
      -hodgeStar o hkl (mapCoeff Complex.imCLM β) := by
  rw [barHodgeStar_apply, mapCoeff_imCLM_complexHodgeStar, mapCoeff_imCLM_mapCoeff_conj, map_neg]

/-- The conjugate Hodge star extends the Hodge star of real-valued forms. -/
@[simp]
theorem barHodgeStar_mapCoeff_ofRealCLM (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    barHodgeStar o hkl (mapCoeff Complex.ofRealCLM α) =
      mapCoeff Complex.ofRealCLM (hodgeStar o hkl α) :=
  by rw [barHodgeStar_apply, mapCoeff_conj_mapCoeff_ofRealCLM, complexHodgeStar_mapCoeff_ofRealCLM]

/-- **The square of the conjugate Hodge star**: `barStar barStar β = (-1) ^ (k l) β` for a
complex-valued `k`-form `β`. -/
theorem barHodgeStar_barHodgeStar (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (β : SmoothForm I M ℂ k) :
    barHodgeStar o hlk (barHodgeStar o hkl β) = (-1 : ℝ) ^ (k * l) • β :=
  ext_mapCoeff_reCLM_imCLM (by simp [hodgeStar_hodgeStar]) (by simp [hodgeStar_hodgeStar])

/-- Reversing the orientation negates the conjugate Hodge star. -/
@[simp]
theorem barHodgeStar_neg_orientation (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (β : SmoothForm I M ℂ k) : barHodgeStar (-o) hkl β = -barHodgeStar o hkl β := by
  simp [barHodgeStar_apply]

end TauCeti.SmoothForm
