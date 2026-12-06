/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Hyperplane

/-!
# The KKS form of the hyperplane orbit and the Plücker comparison for planes of `ℂ³`

Identify `𝔲(n + 1)*` with the Hermitian matrices by the trace pairing `⟨H, X⟩ = -i tr(H X)`. The
coadjoint orbit of `U(n + 1)` through `⟨diag(0, 1, …, 1), ·⟩` is the orbit of rank-`n` projectors,
the Grassmannian of hyperplanes `W` of `ℂⁿ⁺¹`, with the inclusion moment map `W ↦ ⟨Π_W, ·⟩` and its
Kirillov–Kostant–Souriau form `σ`. The orbit is already `CPⁿ` with `+2π ω_FS`, through a
diffeomorphism `Φ` passing from a line `L` to the hyperplane `L^⊥`
(`exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm`, in the namespace
`TauCeti.ComplexProjectiveSpace`). That passage is antiholomorphic, and composing with complex
conjugation `TauCeti.ComplexProjectiveSpace.conjugation` corrects it. This file proves, for every
`n`,

`σ = -2π (conjugation ∘ Φ)^* ω_FS`.

For `n = 2`, where the orbit is the Grassmannian `Gr₂(ℂ³)` of planes, the map `conjugation ∘ Φ`
is the Plücker map, so that this reads `σ = -2π Plücker^* ω_FS`. No Plücker map of the
Grassmannian is formalized here: this identification is a remark that follows informally from the
pointwise cross-product lemma recalled below, not a formal statement about `Φ`.

* **The Plücker point of a plane `L^⊥` of `ℂ³` is the conjugate line `conj L`.** The Plücker
  coordinates of the plane spanned by `u` and `v` are the `2 × 2` minors of `(u, v)`, which are
  the coordinates of the cross product `u ×₃ v` in the orthonormal basis
  `(e₁ ∧ e₂, e₂ ∧ e₀, e₀ ∧ e₁)` of `⋀² ℂ³`. For two distinct points `[u]`, `[v]` of the plane
  `x^⊥`, their cross product, the point `Projectivization.cross [u] [v]` of the projective plane, is
  `[conj x]`
  (`TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`). So,
  informally, the Plücker map of `Gr₂(ℂ³)`, read on `CP²` through `L ↦ L^⊥`, is complex
  conjugation. A different orthonormal basis of `⋀² ℂ³` changes the identification
  `ℙ(⋀² ℂ³) ≅ CP²` by a unitary map, which preserves `ω_FS`
  (`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`).
  For general `n` the hyperplane `x^⊥` is the hyperplane dual to `[conj x]`
  (`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`), but
  no Plücker map of the hyperplane Grassmannian is formalized here, and the comparison with it is
  made, informally, only for `n = 2`.
* **The sign and the factor.** Conjugation reverses the Fubini–Study form
  (`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`), so the composite of the
  orbit diffeomorphism `Φ` with conjugation pulls `-2π ω_FS` back to the KKS form
  (`exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`, in the
  namespace `TauCeti.ComplexProjectiveSpace`).

For the orbit of rank-one projectors the Plücker map is the identity and the same normalization
reads `σ = -2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`), so both
orbits of `U(3)` carry `-2π` times the pullback of the positive Fubini–Study form along a map that
is, informally, the Plücker map.

## Main results

* `exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`, in the
  namespace `TauCeti.ComplexProjectiveSpace`: the KKS form of the hyperplane orbit is `-2π` times
  the pullback of `ω_FS` along `conjugation ∘ Φ`, which for `n = 2` is, informally, the Plücker
  map.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, Section 5
  (the Plücker embedding and the Fubini–Study form of Grassmannians).
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of `U(n)` and the Kirillov–Kostant–Souriau form).
-/

public section

noncomputable section

open Matrix Metric TauCeti.Lie
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The Kirillov–Kostant–Souriau form as a Plücker pullback -/

section LieGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The hyperplane orbit of `U(n + 1)` carries `-2π` times the pullback of `ω_FS` along
`conjugation ∘ Φ`.** Let
`ν = μ^⊥([e₀])`, the covector `⟨diag(0, 1, …, 1), ·⟩` of the coordinate hyperplane `e₀^⊥`, read on
the Lie algebra of the Lie group `U(n + 1)`. The diffeomorphism `Φ : [g] ↦ g • [e₀]` from the
homogeneous coadjoint orbit `U(n + 1) ⧸ U(n + 1)_ν` onto `CPⁿ` carries the orbit map
`[g] ↦ Ad*_g ν` to the orthogonal moment map `μ^⊥(L) = ⟨Π_(L^⊥), ·⟩`, and the composite
`conjugation ∘ Φ` pulls `-2π ω_FS` back to the Kirillov–Kostant–Souriau form of `ν`. The
composite sends the orbit point of the hyperplane `L^⊥` to `conj L`, the point dual to `L^⊥`
(`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`).

Remark: for `n = 2` the point `conj L` is the Plücker point of the plane `L^⊥`
(`TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`), so,
informally, the KKS form of the orbit of rank-two projectors of `U(3)` is
`σ₂ = -2π Plücker^* ω_FS`; this statement does not mention a Plücker map. -/
theorem exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm :
    ∃ Φ : Diffeomorph
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
            (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap n (basePoint n))))
        𝓘(ℝ, Fin n → ℂ)
        (unitaryGroup (Fin (n + 1)) ℂ ⧸
          (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
            (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap n (basePoint n)))
        (ComplexProjectiveSpace n) ∞,
      (∀ g : unitaryGroup (Fin (n + 1)) ℂ, Φ g = g • basePoint n) ∧
      SmoothForm.mpullback (conjugation n ∘ Φ) (contMDiff_conjugation.comp Φ.contMDiff)
          ((-(2 * Real.pi)) • fubiniStudyForm n) =
        (unitaryGroupOrthogonalMomentMap n (basePoint n)).coadjointOrbitForm ∧
      ∀ y, unitaryGroupOrthogonalMomentMap n (Φ y) =
        (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).orbitMap
            (unitaryGroupOrthogonalMomentMap n (basePoint n)) y := by
  obtain ⟨Φ, hΦ, hσ, hμ⟩ := exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm (n := n)
  refine ⟨Φ, hΦ, ?_, hμ⟩
  rw [SmoothForm.mpullback_comp (⇑Φ) (conjugation n) Φ.contMDiff contMDiff_conjugation,
    LinearMap.comp_apply, map_smul, mpullback_conjugation_fubiniStudyForm, smul_neg, ← neg_smul,
    neg_neg, hσ]

end LieGroup

end TauCeti.ComplexProjectiveSpace
