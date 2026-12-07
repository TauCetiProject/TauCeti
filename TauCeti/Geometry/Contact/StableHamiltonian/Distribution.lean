/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# The symplectic hyperplane field of a stable Hamiltonian structure

For a stable Hamiltonian structure `(α, ω)` on a manifold `M`
(`TauCeti.SmoothForm.IsStableHamiltonian`), the two-form `ω_x` is nondegenerate on the hyperplane
`ξ_x = ker α_x`, so it is a linear symplectic form on it
(`TauCeti.SmoothForm.IsStableHamiltonian.kerSymplecticForm`). For a contact form `α` and `ω = dα`
this is the symplectic form `dα` on the contact hyperplanes,
`TauCeti.SmoothForm.IsContactForm.kerSymplecticForm`, which is defined from the one here.

## Main declarations

* `TauCeti.SmoothForm.IsStableHamiltonian.kerSymplecticForm`: the linear symplectic form `ω_x` on
  `ξ_x`.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1.
-/

public section

noncomputable section

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

/-- The linear symplectic form on the hyperplane `ξ_x = ker α_x` induced by `ω_x`, for a stable
Hamiltonian structure `(α, ω)`: `(v, w) ↦ ω_x(v, w)`. -/
def IsStableHamiltonian.kerSymplecticForm (h : α.IsStableHamiltonian ω) (x : M) :
    SymplecticForm (α.kerDistribution x) :=
  let B : LinearMap.BilinForm ℝ (α.kerDistribution x) :=
    (ω.bilinFormAt x).domRestrict₁₂ (α.kerDistribution x) (α.kerDistribution x)
  have hAlt : B.IsAlt := fun v ↦ by
    rw [LinearMap.domRestrict₁₂_apply]
    exact (isAlt_bilinFormAt _ x).self_eq_zero v.val
  have hsep : B.SeparatingLeft := fun v hv ↦ Subtype.ext <|
    ((isStableHamiltonian_iff.1 h).2.1 x).2 v.val (mem_kerDistribution.1 v.property)
      fun w hw ↦ by
        have h := hv ⟨w, mem_kerDistribution.2 hw⟩
        rwa [LinearMap.domRestrict₁₂_apply, bilinFormAt_apply,
          SmoothBundleForm.eval₂_apply] at h
  { toBilinForm := B
    isAlt := hAlt
    nondegenerate := ⟨hsep, fun w hw ↦ hsep w fun v ↦ by
      rw [← hAlt.neg_eq v w, hw v, neg_zero]⟩ }

/-- Evaluating `kerSymplecticForm` on two vectors of `ker α_x` evaluates `ω_x` on them. -/
@[simp]
theorem IsStableHamiltonian.kerSymplecticForm_apply (h : α.IsStableHamiltonian ω) (x : M)
    (v w : α.kerDistribution x) :
    h.kerSymplecticForm x v w = ω.val x ![v.val, w.val] := by
  unfold IsStableHamiltonian.kerSymplecticForm
  dsimp only
  rw [LinearMap.domRestrict₁₂_apply, bilinFormAt_apply, SmoothBundleForm.eval₂_apply]

end TauCeti.SmoothForm
