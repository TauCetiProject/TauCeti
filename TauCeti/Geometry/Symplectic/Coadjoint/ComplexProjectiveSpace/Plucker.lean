/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Hyperplane

/-!
# The Plücker comparison for the coadjoint orbit of hyperplanes of `ℂⁿ⁺¹`

Identify `𝔲(n + 1)*` with the Hermitian matrices by the trace pairing `⟨H, X⟩ = -i tr(H X)`. The
coadjoint orbit of `U(n + 1)` through `⟨diag(0, 1, …, 1), ·⟩` is the orbit of rank-`n` projectors,
the Grassmannian of hyperplanes `W` of `ℂⁿ⁺¹`, with the inclusion moment map `W ↦ ⟨Π_W, ·⟩` and its
Kirillov–Kostant–Souriau form `σ`. For `n = 2` it is the Grassmannian `Gr₂(ℂ³)` of planes. This
file compares `σ` with the pullback of the Fubini–Study form `ω_FS` along the Plücker map, which
sends a hyperplane to the point of `ℙ(⋀ⁿ ℂⁿ⁺¹) ≅ CPⁿ` given by its Plücker coordinates:

`σ = -2π Plücker^* ω_FS`.

The orbit is already `CPⁿ` with `+2π ω_FS`, through the passage from a line `L` to the hyperplane
`L^⊥` (`exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm`, in the namespace
`TauCeti.ComplexProjectiveSpace`). That passage is antiholomorphic, and the Plücker map corrects
it by a conjugation.

* **The Plücker point of `L^⊥` is the conjugate line `conj L`.** For a unit vector `x`, the
  hyperplane `x^⊥` consists of the vectors `u` with `⟪x, u⟫_ℂ = Σ conj xᵢ uᵢ = 0`, so in homogeneous
  coordinates it is the hyperplane dual to the point `[conj x]` for the bilinear pairing
  `u ⬝ᵥ w = Σ uᵢ wᵢ`
  (`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`). The
  Plücker coordinates of a hyperplane are, up to the signs of the Hodge star
  `⋀ⁿ ℂⁿ⁺¹ ≅ ℂⁿ⁺¹`, the coordinates of its dual point. For `n = 2` this is explicit: the Plücker
  coordinates of the plane spanned by `u` and `v` are the `2 × 2` minors of `(u, v)`, which are
  the coordinates of the cross product `u ×₃ v` in the orthonormal basis
  `(e₁ ∧ e₂, e₂ ∧ e₀, e₀ ∧ e₁)` of `⋀² ℂ³`. For two distinct points `[u]`, `[v]` of the plane
  `x^⊥`, their cross product, the point `Projectivization.cross [u] [v]` of the projective plane, is
  `[conj x]`
  (`TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`). So the
  Plücker map of `Gr₂(ℂ³)`, read on `CP²` through `L ↦ L^⊥`, is complex conjugation
  `TauCeti.ComplexProjectiveSpace.conjugation`. A different orthonormal basis of `⋀² ℂ³` changes the
  identification `ℙ(⋀² ℂ³) ≅ CP²` by a unitary map, which preserves `ω_FS`
  (`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`).
* **The sign and the factor.** Conjugation reverses the Fubini–Study form
  (`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`), so the composite of the
  orbit diffeomorphism `Φ` with conjugation pulls `-2π ω_FS` back to the KKS form
  (`exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`, in the
  namespace `TauCeti.ComplexProjectiveSpace`).

For the orbit of rank-one projectors the Plücker map is the identity and the same normalization
reads `σ = -2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`), so both
orbits of `U(3)` carry `-2π` times the Plücker pullback of the positive Fubini–Study form.

## Main results

* `TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`: the
  hyperplane `x^⊥` is the hyperplane dual to `[conj x]`.
* `TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`: the
  Plücker point of a plane `x^⊥` of `ℂ³` is `[conj x]`.
* `exists_diffeomorph_mpullback_conjugation_comp_neg_two_pi_smul_eq_coadjointOrbitForm`, in the
  namespace `TauCeti.ComplexProjectiveSpace`: the KKS form of the hyperplane orbit is `-2π` times
  the pullback of `ω_FS` along `conjugation ∘ Φ`, which for `n = 2` is the Plücker map.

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

/-! ### The Plücker point of a hyperplane -/

/-- **The hyperplane `x^⊥` is dual to the conjugate point `[conj x]`.** A point `[u]` of `CPⁿ`, in
homogeneous coordinates, is orthogonal to `[conj x]` for the bilinear pairing `u ⬝ᵥ w = Σ uᵢ wᵢ`
exactly when `u` lies in the Hermitian orthogonal complement `x^⊥`, since
`conj x ⬝ᵥ u = ⟪x, u⟫_ℂ`. -/
theorem orthogonal_homeomorphProjectivization_conjugation_mk_iff
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) {u : Fin (n + 1) → ℂ} (hu : u ≠ 0) :
    (homeomorphProjectivization n (conjugation n (mk n x))).orthogonal
        (Projectivization.mk ℂ u hu) ↔
      ⟪(x : EuclideanSpace ℂ (Fin (n + 1))), WithLp.toLp 2 u⟫_ℂ = 0 := by
  rw [homeomorphProjectivization_conjugation_mk, Projectivization.orthogonal_mk,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm]

/-- **The Plücker point of the plane `x^⊥` of `ℂ³` is the conjugate point `[conj x]`.** Let `[u]`
and `[v]` be two distinct points of `CP²` lying in the plane `x^⊥`, the Hermitian orthogonal
complement of a unit vector `x`. The Plücker coordinates of the plane they span are the coordinates
of the cross product `u ×₃ v`, and its class, the point `Projectivization.cross [u] [v]`, is
`[conj x]`: the image of `[x]` under complex conjugation. Both `u ×₃ v` and `conj x` are
orthogonal to `u` and `v` for the bilinear pairing, and the triple product expansion
`(u ×₃ v) ×₃ conj x = (u ⬝ᵥ conj x) v - (v ⬝ᵥ conj x) u = 0` shows that they are proportional. -/
theorem cross_mk_eq_homeomorphProjectivization_conjugation_mk [DecidableEq ℂ]
    (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hux : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 u⟫_ℂ = 0)
    (hvx : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 v⟫_ℂ = 0)
    (huv : Projectivization.mk ℂ u hu ≠ Projectivization.mk ℂ v hv) :
    Projectivization.cross (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv) =
      homeomorphProjectivization 2 (conjugation 2 (mk 2 x)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp] at hux hvx
  rw [Projectivization.cross_mk_of_ne hu hv huv, homeomorphProjectivization_conjugation_mk,
    Projectivization.mk_eq_mk_iff_crossProduct_eq_zero, cross_cross_eq_smul_sub_smul, hux, hvx,
    zero_smul, zero_smul, sub_zero]

/-! ### The Kirillov–Kostant–Souriau form as a Plücker pullback -/

section LieGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The hyperplane orbit of `U(n + 1)` carries `-2π` times the Plücker pullback of `ω_FS`.** Let
`ν = μ^⊥([e₀])`, the covector `⟨diag(0, 1, …, 1), ·⟩` of the coordinate hyperplane `e₀^⊥`, read on
the Lie algebra of the Lie group `U(n + 1)`. The diffeomorphism `Φ : [g] ↦ g • [e₀]` from the
homogeneous coadjoint orbit `U(n + 1) ⧸ U(n + 1)_ν` onto `CPⁿ` carries the orbit map
`[g] ↦ Ad*_g ν` to the orthogonal moment map `μ^⊥(L) = ⟨Π_(L^⊥), ·⟩`, and the composite
`conjugation ∘ Φ` pulls `-2π ω_FS` back to the Kirillov–Kostant–Souriau form of `ν`. The
composite sends the orbit point of the hyperplane `L^⊥` to `conj L`, the point dual to `L^⊥`
(`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`). For
`n = 2` this is the Plücker point of the plane `L^⊥`
(`TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`), so the
KKS form of the orbit of rank-two projectors of `U(3)` is `σ₂ = -2π Plücker^* ω_FS`. -/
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
