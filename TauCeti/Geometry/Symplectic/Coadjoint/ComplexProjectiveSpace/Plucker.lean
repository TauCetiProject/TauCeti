/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Hyperplane
public import TauCeti.Topology.ComplexProjectiveSpace.Plucker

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

`σ = -2π (conjugation ∘ Φ)^* ω_FS`,

and, for `n = 2`, where the orbit is the Grassmannian `Gr₂(ℂ³)` of planes, identifies
`conjugation ∘ Φ` with the Plücker map, so that

`σ₂ = -2π Plücker^* ω_FS`.

* **The Plücker point of a plane `L^⊥` of `ℂ³` is the conjugate line `conj L`.** The Plücker
  coordinates of the plane spanned by `u` and `v` are the `2 × 2` minors of `(u, v)`, which are
  the coordinates of the cross product `u ×₃ v` in the orthonormal basis
  `(e₁ ∧ e₂, e₂ ∧ e₀, e₀ ∧ e₁)` of `⋀² ℂ³`; their class is the Plücker point of the plane
  (`Euclidean.grassmannian.pluckerPoint`). For the plane `L^⊥` it is `conj L`
  (`Euclidean.grassmannian.pluckerPoint_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`).
  A different orthonormal basis of `⋀² ℂ³` changes the identification `ℙ(⋀² ℂ³) ≅ CP²` by a
  unitary map, which preserves `ω_FS`
  (`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`).
  For general `n` the hyperplane `x^⊥` is the hyperplane dual to `[conj x]`
  (`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`), but
  no Plücker map of the hyperplane Grassmannian is formalized here, and the comparison with it is
  made only for `n = 2`.
* **The sign and the factor.** Conjugation reverses the Fubini–Study form
  (`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`), so the composite of the
  orbit diffeomorphism `Φ` with conjugation pulls `-2π ω_FS` back to the KKS form
  (`exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`, in the
  namespace `TauCeti.ComplexProjectiveSpace`). For `n = 2` the map sending an orbit point to the
  Plücker point of its plane, read in `CP²`, is this composite, and pulls `-2π ω_FS` back to the
  KKS form (`exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm`, in
  the namespace `TauCeti.ComplexProjectiveSpace`).

For the orbit of rank-one projectors the Plücker map is the identity and the same normalization
reads `σ = -2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`), so both
orbits of `U(3)` carry `-2π` times the pullback of the positive Fubini–Study form along the
Plücker map.

## Main results

* `exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`, in the
  namespace `TauCeti.ComplexProjectiveSpace`: the KKS form of the hyperplane orbit is `-2π` times
  the pullback of `ω_FS` along `conjugation ∘ Φ`.
* `exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm`, in the
  namespace `TauCeti.ComplexProjectiveSpace`: the KKS form of the orbit of rank-two projectors of
  `U(3)` is `-2π` times the pullback of `ω_FS` along the Plücker map of the planes of the orbit.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, Section 5
  (the Plücker embedding and the Fubini–Study form of Grassmannians).
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of `U(n)` and the Kirillov–Kostant–Souriau form).
-/

public section

noncomputable section

open Matrix Metric Module TauCeti.Lie
open Euclidean.grassmannian (pluckerPoint
  homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph)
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
(`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`). For
`n = 2` it is the Plücker map of the planes of the orbit, by
`exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm`. -/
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

/-- **The orbit of rank-two projectors of `U(3)` carries `σ₂ = -2π Plücker^* ω_FS`.** Let
`ν = μ^⊥([e₀])`, the covector `⟨diag(0, 1, 1), ·⟩` of the coordinate plane `e₀^⊥` of `ℂ³`, read on
the Lie algebra of the Lie group `U(3)`. Through the diffeomorphism `Φ : [g] ↦ g • [e₀]` from the
homogeneous coadjoint orbit `U(3) ⧸ U(3)_ν` onto `CP²`, the orbit map sends a point `y` to the
covector `⟨Π_(P_y), ·⟩` of the plane `P_y = (Φ y)^⊥` (`TauCeti.ComplexProjectiveSpace.`
`unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`). The map sending `y`
to the Plücker point of `P_y` (`Euclidean.grassmannian.pluckerPoint`), read in `CP²` through
homogeneous coordinates, pulls `-2π ω_FS` back to the Kirillov–Kostant–Souriau form of `ν`. It is
smooth because it is `conjugation ∘ Φ` (`Euclidean.grassmannian.`
`homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph`). -/
theorem exists_diffeomorph_mpullback_pluckerPoint_neg_two_pi_smul_eq_coadjointOrbitForm
    (h : 1 + 2 = finrank ℂ (EuclideanSpace ℂ (Fin 3))) :
    ∃ Φ : Diffeomorph
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
          ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
            (unitaryGroup (Fin (2 + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap 2 (basePoint 2))))
        𝓘(ℝ, Fin 2 → ℂ)
        (unitaryGroup (Fin (2 + 1)) ℂ ⧸
          (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
            (unitaryGroup (Fin (2 + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap 2 (basePoint 2)))
        (ComplexProjectiveSpace 2) ∞,
      (∀ g : unitaryGroup (Fin (2 + 1)) ℂ, Φ g = g • basePoint 2) ∧
      SmoothForm.mpullback
          ((fun L ↦ (homeomorphProjectivization 2).symm (pluckerPoint
            (Euclidean.grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian 2 L)))) ∘ Φ)
          ((contMDiff_conjugation.congr
            (homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph h)).comp
              Φ.contMDiff)
          ((-(2 * Real.pi)) • fubiniStudyForm 2) =
        (unitaryGroupOrthogonalMomentMap 2 (basePoint 2)).coadjointOrbitForm ∧
      ∀ y, unitaryGroupOrthogonalMomentMap 2 (Φ y) =
        (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ))
          (unitaryGroup (Fin (2 + 1)) ℂ)).orbitMap
            (unitaryGroupOrthogonalMomentMap 2 (basePoint 2)) y := by
  obtain ⟨Φ, hΦ, hσ, hμ⟩ :=
    exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm (n := 2)
  refine ⟨Φ, hΦ, ?_, hμ⟩
  rw [← hσ]
  exact SmoothForm.mpullback_congr _ _ (funext fun y ↦
    homeomorphProjectivization_symm_pluckerPoint_grassmannianOrthogonalHomeomorph h (Φ y)) _

end LieGroup

end TauCeti.ComplexProjectiveSpace
