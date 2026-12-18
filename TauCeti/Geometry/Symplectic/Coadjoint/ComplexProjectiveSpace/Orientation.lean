/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Manifold.ComplexProjectiveSpace.Orientation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# The Kirillov–Kostant–Souriau orientation of `CPⁿ`

Identify `𝔲(n + 1)*` with the Hermitian matrices by the trace pairing `⟨H, X⟩ = -i tr(H X)`.
For a line `x₀` of `ℂⁿ⁺¹` and `ν = ⟨Π_x₀, ·⟩` the covector of its projector, the map
`[g] ↦ g • x₀` is a diffeomorphism `Φ` from the coadjoint orbit `U(n + 1) ⧸ U(n + 1)_ν` onto
`CPⁿ` which pulls `σ = -2π ω_FS` back to the Kirillov–Kostant–Souriau form `ω_ν`
(`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`). The KKS
form orients the orbit by its symplectic orientation. This file computes that orientation, rather
than assuming that it is the complex orientation of `CPⁿ`: it is the complex orientation exactly
when `n` is even.

* **The orientation of `σ`.** The symplectic orientation of `σ = -2π ω_FS` is the complex
  orientation of `CPⁿ` when `n` is even
  (`TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_even`) and its
  opposite when `n` is odd
  (`TauCeti.ComplexProjectiveSpace.orientation_neg_two_pi_smul_fubiniStudyForm_of_odd`), in
  `TauCeti.Geometry.Symplectic.Manifold.ComplexProjectiveSpace.Orientation`.
* **The orbit.** The orbit has dimension `2 n`
  (`TauCeti.ComplexProjectiveSpace.finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap`),
  and every smooth map from the orbit to `CPⁿ` pulling `σ` back to `ω_ν`, such as `Φ`, preserves
  orientation from the KKS orientation to the symplectic orientation of `σ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation`). Hence it
  preserves orientation from the KKS orientation to the complex orientation when `n` is even
  (`TauCeti.ComplexProjectiveSpace.isOrientationPreservingAt_complexManifoldOrientation_of_even`)
  and reverses it when `n` is odd
  (`TauCeti.ComplexProjectiveSpace.isOrientationReversingAt_complexManifoldOrientation_of_odd`).

For `n = 1`, the orbit of `U(2)` through `⟨diag(1, 0), ·⟩` is the Riemann sphere `CP¹`, and its
KKS orientation is opposite to the complex orientation of `CP¹`. The sign comes from the
convention: with the pairing `⟨H, X⟩ = -i tr(H X)` and the KKS form `ω_ν([ξ], [η]) = ν ⁅ξ, η⁆`,
the moment map `L ↦ ⟨Π_L, ·⟩` of the unitary action, for the convention `ι_{ξ_M} σ = -d⟨μ, ξ⟩`, is
that of `2π ω_FS`, while the inclusion of a coadjoint orbit is a moment map of `-ω_ν`. So the KKS
form is `-2π ω_FS`, a negative multiple of the Kähler form.

## Main results

* `TauCeti.ComplexProjectiveSpace.finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap`:
  the coadjoint orbit through `⟨Π_x₀, ·⟩` has real dimension `2 n`.
* `TauCeti.ComplexProjectiveSpace.isOrientationPreservingAt_complexManifoldOrientation_of_even`,
  `TauCeti.ComplexProjectiveSpace.isOrientationReversingAt_complexManifoldOrientation_of_odd`:
  the identification of the coadjoint orbit with `CPⁿ` preserves orientation from the KKS
  orientation to the complex orientation exactly when `n` is even.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (the symplectic form of a coadjoint orbit).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Homework 17 (coadjoint orbits) and Section 1.1 (the symplectic orientation).
-/

public section

noncomputable section

open Matrix Module TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The orientation of the coadjoint orbit -/

section LieGroup

-- The same real normed algebra structure on matrices as in
-- `TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace`, so the statements below use the
-- instances of `unitaryGroupMomentMap` syntactically and unification does not unfold them.
attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The coadjoint orbit `CPⁿ` has dimension `2 n`.** The model space of the coadjoint orbit of
`U(n + 1)` through the covector `⟨Π_x₀, ·⟩` of a line `x₀` has the real dimension of `CPⁿ`, since
the orbit is diffeomorphic to `CPⁿ`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap
    (x₀ : ComplexProjectiveSpace n) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀))) =
      2 * finrank ℂ (Fin n → ℂ) := by
  exact (exists_diffeomorph_mpullback_eq_coadjointOrbitForm x₀).elim fun Φ _ ↦
    ((Φ.isLocalDiffeomorph (QuotientGroup.mk 1)).finrank_eq (by simp)).trans
      (finrank_real_of_complex (Fin n → ℂ))

/-- **The KKS orientation of `CPⁿ` in even complex dimension.** For even `n`, a smooth map from the
coadjoint orbit through `⟨Π_x₀, ·⟩` to `CPⁿ` which pulls `-2π ω_FS` back to the KKS form, such as
the diffeomorphism `[g] ↦ g • x₀`, preserves orientation from the KKS orientation to the complex
orientation of `CPⁿ` at every point. -/
theorem isOrientationPreservingAt_complexManifoldOrientation_of_even (hn : Even n)
    {x₀ : ComplexProjectiveSpace n}
    {Φ : (unitaryGroup (Fin (n + 1)) ℂ ⧸
      (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)) →
      ComplexProjectiveSpace n}
    (hΦ : ContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)))
      𝓘(ℝ, Fin n → ℂ) ∞ Φ)
    (hΦσ : SmoothForm.mpullback Φ hΦ ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (unitaryGroupMomentMap n x₀).coadjointOrbitForm) (y) :
    Manifold.Orientation.IsOrientationPreservingAt
      ((unitaryGroupMomentMap n x₀).isSymplectic_coadjointOrbitForm.isNondegenerate.orientation
        (finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap x₀))
      (complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n)) Φ y := by
  rw [← orientation_neg_two_pi_smul_fubiniStudyForm_of_even hn]
  -- `hΦσ` and the hypothesis of the transport lemma differ only in the proofs of
  -- `IsManifold _ 1 _` inside the abbreviation `SmoothForm`; comparing underlying rough forms
  -- lets unification discharge them by proof irrelevance instead of unfolding `SmoothForm`.
  exact SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation _ _ _ _ hΦ
    (Subtype.ext (congrArg Subtype.val hΦσ)) y

/-- **The KKS orientation of `CPⁿ` in odd complex dimension.** For odd `n`, a smooth map from the
coadjoint orbit through `⟨Π_x₀, ·⟩` to `CPⁿ` which pulls `-2π ω_FS` back to the KKS form, such as
the diffeomorphism `[g] ↦ g • x₀`, reverses orientation from the KKS orientation to the complex
orientation of `CPⁿ` at every point. For `n = 1` the KKS orientation of the orbit `CP¹` of `U(2)`
is opposite to the complex orientation of the Riemann sphere. -/
theorem isOrientationReversingAt_complexManifoldOrientation_of_odd (hn : Odd n)
    {x₀ : ComplexProjectiveSpace n}
    {Φ : (unitaryGroup (Fin (n + 1)) ℂ ⧸
      (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)) →
      ComplexProjectiveSpace n}
    (hΦ : ContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
        ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer (unitaryGroupMomentMap n x₀)))
      𝓘(ℝ, Fin n → ℂ) ∞ Φ)
    (hΦσ : SmoothForm.mpullback Φ hΦ ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (unitaryGroupMomentMap n x₀).coadjointOrbitForm) (y) :
    Manifold.Orientation.IsOrientationReversingAt
      ((unitaryGroupMomentMap n x₀).isSymplectic_coadjointOrbitForm.isNondegenerate.orientation
        (finrank_quotientModelSpace_stabilizer_unitaryGroupMomentMap x₀))
      (complexManifoldOrientation (Fin n → ℂ) (ComplexProjectiveSpace n)) Φ y := by
  rw [← Manifold.Orientation.isOrientationPreservingAt_neg_right,
    ← orientation_neg_two_pi_smul_fubiniStudyForm_of_odd hn]
  -- `hΦσ` and the hypothesis of the transport lemma differ only in the proofs of
  -- `IsManifold _ 1 _` inside the abbreviation `SmoothForm`; comparing underlying rough forms
  -- lets unification discharge them by proof irrelevance instead of unfolding `SmoothForm`.
  exact SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation _ _ _ _ hΦ
    (Subtype.ext (congrArg Subtype.val hΦσ)) y

end LieGroup

end ComplexProjectiveSpace

end TauCeti
