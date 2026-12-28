/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.ACL
public import TauCeti.Analysis.Quasiregular.Dilatation.Basic

/-!
# The dilatations of Martio, Rickman and Väisälä

Let `Ω ⊆ ℝⁿ` be open, with `ℝⁿ = EuclideanSpace ℝ (Fin n)`. Martio, Rickman and Väisälä define the
dilatations of a quasiregular map `f` through its formal derivative `f'` (`TauCeti.formalDeriv`),
the matrix of its partial derivatives, `f` being `ACLⁿ` on `Ω` (`TauCeti.IsACLpOn`):

* `K_O(f)` is the least `K ≥ 1` with `‖f'(x)‖ⁿ ≤ K det f'(x)` for almost every `x ∈ Ω`;
* `K_I(f)` is the least `K ≥ 1` with `det f'(x) ≤ K ℓ(f'(x))ⁿ` for almost every `x ∈ Ω`, `ℓ` being
  the minimal stretch;
* `K(f)` is the larger of the two.

This file proves that these are the dilatations defined through weak derivatives
(`TauCeti.outerDilatationOn`, `TauCeti.innerDilatationOn`, `TauCeti.maximalDilatationOn`). The
values for maps that are not quasiregular, `∞`, agree by definition
(`TauCeti.outerDilatationOn_eq_top_iff` and its companions).

## Main results

* `TauCeti.IsQuasiregularOn.hasWeakFDerivOn_formalDeriv`: the formal derivative of a quasiregular
  map is a weak derivative.
* `TauCeti.isLeast_outerDilatationOn_formalDeriv`,
  `TauCeti.isLeast_innerDilatationOn_formalDeriv`: the outer and inner dilatations of a quasiregular
  map are the constants of Martio, Rickman and Väisälä.
* `TauCeti.maximalDilatationOn_le_ofReal_iff_isACLpOn`: maximal dilatation at most `K` means
  `K`-quasiregular in their sense.

## References

* O. Martio, S. Rickman, J. Väisälä, *Definitions for quasiregular mappings*, Ann. Acad. Sci.
  Fenn. Ser. A I 448 (1969), 2.20, p. 14, and (2.21).
-/

public section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {K : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The formal derivative of a quasiregular map of an open set `Ω ⊆ ℝⁿ` is a weak derivative of it
on `Ω`. -/
theorem IsQuasiregularOn.hasWeakFDerivOn_formalDeriv (hf : IsQuasiregularOn K Ω f) :
    HasWeakFDerivOn volume Ω f (formalDeriv f) :=
  let ⟨_, hDu⟩ := hf.exists_hasWeakFDerivOn
  hDu.congr_ae_deriv (hDu.ae_eq_formalDeriv hf.continuousOn)

/-- **The outer dilatation of Martio, Rickman and Väisälä.** A map has outer dilatation at most `K`
on an open set `Ω ⊆ ℝⁿ` exactly when `1 ≤ K`, the map is `ACLⁿ` on `Ω`, and its formal derivative
satisfies `‖f'(x)‖ⁿ ≤ K det f'(x)` for almost every `x ∈ Ω`. -/
theorem outerDilatationOn_le_ofReal_iff_isACLpOn :
    outerDilatationOn Ω f ≤ ENNReal.ofReal K ↔ 1 ≤ K ∧ IsACLpOn f n Ω ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖formalDeriv f x‖ ^ n ≤
          K * LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) :=
  outerDilatationOn_le_ofReal_iff.trans isQuasiregularOn_iff_isACLpOn

/-- **The inner dilatation of Martio, Rickman and Väisälä.** A quasiregular map has inner dilatation
at most `K` on an open set `Ω ⊆ ℝⁿ` exactly when `1 ≤ K` and its formal derivative satisfies
`det f'(x) ≤ K ℓ(f'(x))ⁿ` for almost every `x ∈ Ω`. -/
theorem innerDilatationOn_le_ofReal_iff_formalDeriv (hf : ∃ K, IsQuasiregularOn K Ω f) :
    innerDilatationOn Ω f ≤ ENNReal.ofReal K ↔ 1 ≤ K ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ≤
          K * (formalDeriv f x).toLinearMap.minimalStretch ^ n := by
  rw [innerDilatationOn_le_ofReal_iff hf.choose_spec.hasWeakFDerivOn_formalDeriv, and_iff_right hf,
    finrank_euclideanSpace_fin]

/-- **`K`-quasiregular maps in the sense of Martio, Rickman and Väisälä.** A map has maximal
dilatation at most `K` on an open set `Ω ⊆ ℝⁿ` exactly when `1 ≤ K`, the map is `ACLⁿ` on `Ω`, and
its formal derivative satisfies `‖f'(x)‖ⁿ ≤ K det f'(x)` and `det f'(x) ≤ K ℓ(f'(x))ⁿ` for almost
every `x ∈ Ω`. -/
theorem maximalDilatationOn_le_ofReal_iff_isACLpOn :
    maximalDilatationOn Ω f ≤ ENNReal.ofReal K ↔ 1 ≤ K ∧ IsACLpOn f n Ω ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖formalDeriv f x‖ ^ n ≤
            K * LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ∧
          LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ≤
            K * (formalDeriv f x).toLinearMap.minimalStretch ^ n := by
  rw [maximalDilatationOn_def, max_le_iff]
  constructor
  · rintro ⟨hO, hI⟩
    have hf : ∃ K, IsQuasiregularOn K Ω f := ⟨K, outerDilatationOn_le_ofReal_iff.1 hO⟩
    obtain ⟨hK, hacl, hout⟩ := outerDilatationOn_le_ofReal_iff_isACLpOn.1 hO
    exact ⟨hK, hacl, hout.and ((innerDilatationOn_le_ofReal_iff_formalDeriv hf).1 hI).2⟩
  · rintro ⟨hK, hacl, h⟩
    have hO := outerDilatationOn_le_ofReal_iff_isACLpOn.2 ⟨hK, hacl, h.mono fun _ hx ↦ hx.1⟩
    exact ⟨hO, (innerDilatationOn_le_ofReal_iff_formalDeriv
      ⟨K, outerDilatationOn_le_ofReal_iff.1 hO⟩).2 ⟨hK, h.mono fun _ hx ↦ hx.2⟩⟩

/-- The outer dilatation of a quasiregular map of an open set `Ω ⊆ ℝⁿ` is the least `K ≥ 1` with
`‖f'(x)‖ⁿ ≤ K det f'(x)` for almost every `x ∈ Ω`, `f'` being the formal derivative. -/
theorem isLeast_outerDilatationOn_formalDeriv (hf : ∃ K, IsQuasiregularOn K Ω f) :
    IsLeast {K : ℝ | 1 ≤ K ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖formalDeriv f x‖ ^ n ≤
        K * LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)}
      (outerDilatationOn Ω f).toReal := by
  convert isLeast_outerDilatationOn hf using 1
  ext K
  exact and_congr_right (fun _ ↦ (and_iff_right hf.choose_spec.isACLpOn).symm) |>.trans
    isQuasiregularOn_iff_isACLpOn.symm

/-- The inner dilatation of a quasiregular map of an open set `Ω ⊆ ℝⁿ` is the least `K ≥ 1` with
`det f'(x) ≤ K ℓ(f'(x))ⁿ` for almost every `x ∈ Ω`, `f'` being the formal derivative. -/
theorem isLeast_innerDilatationOn_formalDeriv (hf : ∃ K, IsQuasiregularOn K Ω f) :
    IsLeast {K : ℝ | 1 ≤ K ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ≤
        K * (formalDeriv f x).toLinearMap.minimalStretch ^ n}
      (innerDilatationOn Ω f).toReal := by
  simpa only [finrank_euclideanSpace_fin] using
    isLeast_innerDilatationOn hf hf.choose_spec.hasWeakFDerivOn_formalDeriv

end TauCeti
