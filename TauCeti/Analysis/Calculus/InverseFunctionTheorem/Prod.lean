/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Charts out of a product

Let `g : E × F → G` be a map out of a product. Its derivative at a point splits into the
derivatives of its two slices, `Dg (x, y) = D(g(·, y)) x + D(g(x, ·)) y`, so the inverse function
theorem applies to `g` as soon as this split tangent map is bijective.

## Main results

* `ContDiffOn.exists_openPartialHomeomorph_of_bijective_coprod`: a `C^ℓ` map (`1 ≤ ℓ`) on an open
  set `S ∋ p₀` of a product of Banach spaces, whose tangent map
  `(x, y) ↦ D(g(·, p₀.2)) x + W y` is bijective, where `W` is the derivative of the slice
  `g(p₀.1, ·)`, restricts to a partial homeomorphism around `p₀` with source in `S`, which is `C^ℓ`
  with `C^ℓ` inverse.
-/

public noncomputable section

open Function
open scoped ContDiff

section Chart

variable {𝕂 : Type*} [RCLike 𝕂] {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕂 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕂 G] [CompleteSpace G]

/-- **The inverse function theorem out of a product.** Let `g` be `C^ℓ` on an open set `S ∋ p₀`,
with `1 ≤ ℓ`, let the slice `y ↦ g (p₀.1, y)` have derivative `W` at `p₀.2`, and let the tangent
map `(x, y) ↦ Dₛ x + W y` be bijective, where `Dₛ` is the derivative at `p₀.1` of the slice
`x ↦ g (x, p₀.2)`. Then `g` restricts to a partial homeomorphism around `p₀` with source in `S`,
which is `C^ℓ` with `C^ℓ` inverse. -/
theorem ContDiffOn.exists_openPartialHomeomorph_of_bijective_coprod {g : E × F → G}
    {S : Set (E × F)} {p₀ : E × F} {ℓ : ℕ∞ω} (hg : ContDiffOn 𝕂 ℓ g S) (hS : IsOpen S)
    (hp₀ : p₀ ∈ S) (hℓ : 1 ≤ ℓ) {W : F →L[𝕂] G} (hW : HasFDerivAt (fun y ↦ g (p₀.1, y)) W p₀.2)
    (hbij : Bijective ((fderiv 𝕂 (fun x ↦ g (x, p₀.2)) p₀.1).coprod W)) :
    ∃ e : OpenPartialHomeomorph (E × F) G, ⇑e = g ∧ p₀ ∈ e.source ∧ e.source ⊆ S ∧
      ContDiffOn 𝕂 ℓ e e.source ∧ ContDiffOn 𝕂 ℓ e.symm e.target := by
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; exact absurd hℓ (by simp)
  have hd : DifferentiableAt 𝕂 g (p₀.1, p₀.2) :=
    (hg.differentiableOn hℓ0).differentiableAt (hS.mem_nhds hp₀)
  -- The derivative of `g` at `p₀` is the tangent map assembled from the two slices.
  have hD : fderiv 𝕂 g p₀ = (fderiv 𝕂 (fun x ↦ g (x, p₀.2)) p₀.1).coprod W := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    rw [ContinuousLinearMap.coprod_apply, ← hW.fderiv]
    exact TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd q
  obtain ⟨e, he, hp, hsub, hsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hg hS hp₀ hℓ
    (e := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2))
    (by rw [ContinuousLinearEquiv.coe_ofBijective, hD])
  exact ⟨e, he, hp, hsub, he ▸ hg.mono hsub, hsymm⟩

end Chart
