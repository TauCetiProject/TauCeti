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

At a point `x` of a manifold `M` where a one-form `α` is contact for a two-form `ω`, that is,
`α_x ≠ 0` and `ω_x` is nondegenerate on the hyperplane `ξ_x = ker α_x`, the two-form `ω_x` is a
linear symplectic form on `ξ_x` (`TauCeti.SmoothForm.kerSymplecticForm`). This holds at every point
for a stable Hamiltonian structure `(α, ω)` (`TauCeti.SmoothForm.IsStableHamiltonian`), and for a
contact form `α` and `ω = dα` it is the symplectic form `dα` on the contact hyperplanes.

## Main declarations

* `TauCeti.SmoothForm.kerSymplecticForm`: the linear symplectic form `ω_x` on `ξ_x`.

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

/-- The linear symplectic form on the hyperplane `ξ_x = ker α_x` induced by `ω_x`, at a point `x`
where `α_x` is contact for `ω_x`: `(v, w) ↦ ω_x(v, w)`. For a stable Hamiltonian structure `(α, ω)`
this holds at every point (`TauCeti.SmoothForm.IsStableHamiltonian.isContact`). -/
def kerSymplecticForm {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    SymplecticForm (α.kerDistribution x) :=
  let B : LinearMap.BilinForm ℝ (α.kerDistribution x) :=
    (ω.bilinFormAt x).domRestrict₁₂ (α.kerDistribution x) (α.kerDistribution x)
  have hAlt : B.IsAlt := fun v ↦ by
    rw [LinearMap.domRestrict₁₂_apply]
    exact (isAlt_bilinFormAt _ x).self_eq_zero v.val
  have hsep : B.SeparatingLeft := fun v hv ↦ Subtype.ext <|
    ((Module.Dual.isContact_iff_of_isRefl (isAlt_bilinFormAt _ x).isRefl).1 hc).2 v.val
      (by rw [degreeOneEquiv_coe_apply]; exact mem_kerDistribution.1 v.property)
      fun w hw ↦ by
        rw [degreeOneEquiv_coe_apply] at hw
        have h := hv ⟨w, mem_kerDistribution.2 hw⟩
        rwa [LinearMap.domRestrict₁₂_apply] at h
  { toBilinForm := B
    isAlt := hAlt
    nondegenerate := ⟨hsep, fun w hw ↦ hsep w fun v ↦ by
      rw [← hAlt.neg_eq v w, hw v, neg_zero]⟩ }

/-- Evaluating `kerSymplecticForm` on two vectors of `ker α_x` evaluates `ω_x` on them. -/
@[simp]
theorem kerSymplecticForm_apply {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x))
    (v w : α.kerDistribution x) :
    kerSymplecticForm hc v w = ω.val x ![v.val, w.val] := by
  unfold kerSymplecticForm
  dsimp only
  rw [LinearMap.domRestrict₁₂_apply, bilinFormAt_apply, SmoothBundleForm.eval₂_apply]

end TauCeti.SmoothForm
