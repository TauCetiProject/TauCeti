/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Collar.Basic

/-!
# Liouville collars in the convention `ω = -dθ`

Two sign conventions for exact symplectic forms are in use. In the convention of an exact
symplectic manifold, used for the canonical form `ω = -dλ` of a cotangent bundle, a primitive `θ`
of the form satisfies `ω = -dθ`, and its Liouville field `Z` is defined by `ι_Z ω = -θ`. In the
convention of Liouville domains in Floer theory, `ω = dθ_D` and `ι_Z ω = θ_D`. The two are related
by `θ_D = -θ`: the equations `ω = -dθ`, `ι_Z ω = -θ` and `ω = dθ_D`, `ι_Z ω = θ_D` are the same
equations, and they define the same Liouville field `Z`, the same local flow and the same
hypersurfaces of contact type. The predicates `TauCeti.IsContactType`,
`TauCeti.IsRestrictedContactType` and `TauCeti.IsLiouvilleDomain`, and the collar theorems of
`TauCeti.Geometry.Symplectic.Liouville.Collar.Basic`, are stated in the second convention. This
file states them in the first. (In Lean, `λ` is a keyword, so the primitive is called `θ`.)

* **Contact type.** If `dθ = -ω`, a hypersurface `ι : S → M` is of restricted contact type for `ω`
  with primitive `-θ` exactly when some smooth vector field `Z` with `ι_Z ω = -θ` is transverse
  along `ι` (`TauCeti.isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg`).
* **The boundary form and its Reeb field.** For an immersed hypersurface `ι` transverse to such
  a `Z`, with `ω` nondegenerate, the boundary form `α = -θ|_S = θ_D|_S` is a contact form
  (`TauCeti.isContactForm_mpullback_neg_of_mextDeriv_eq_neg`). The restriction `θ|_S = -α` is a
  contact form too (`TauCeti.SmoothForm.isContactForm_neg_iff`), but its Reeb field is `-R_α`
  (`TauCeti.SmoothForm.IsContactForm.reebVectorField_neg`). So the two conventions have the same
  boundary contact form `α`, with the same Reeb field, while the boundary form `+θ|_S` would run
  the Reeb flow backwards.
* **The collar.** The local flow map `Φ(t, s) = φₜ(ι s)` of `Z` is a diffeomorphism from a collar
  `{(t, s) | |t| < ε s}` of `{0} × S` onto an open neighbourhood of `ι(S)`, and it pulls `-θ`
  back to `eᵗ α`, `θ` back to `eᵗ θ|_S`, and `ω` back to `d(eᵗ α)`
  (`TauCeti.exists_continuous_pos_partialDiffeomorph_mpullback_neg_eq_symplectization`). In the
  Floer convention this is the collar identity `Φ^* θ_D = eᵗ α`.

For the unit codisc bundle `D*Q` of a compact Riemannian manifold, which is a Liouville domain for
the primitive `θ_D = -λ` (`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`) with boundary
`S*Q` (`TauCeti.CotangentBundle.frontier_codiscBundle`), the boundary form is `α_b = -λ|S*Q`
(`TauCeti.CotangentBundle.isContactForm_mpullback_neg_liouvilleForm_cosphereBundle`), and the
Reeb field of `λ|S*Q` is the opposite one
(`TauCeti.CotangentBundle.mfderiv_coe_reebVectorField_neg_cosphereBundle`).

The theorems are stated with the letter `σ` for the symplectic form, since `ω` is notation for
analytic smoothness in the `ContDiff` scope.

## Main results

* `TauCeti.isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg`: restricted contact type for the
  primitive `-θ` of `σ = -dθ`, through the Liouville fields `ι_Z σ = -θ`.
* `TauCeti.isContactForm_mpullback_neg_of_mextDeriv_eq_neg`: the boundary form `-θ|_S` is a
  contact form.
* `TauCeti.exists_continuous_pos_partialDiffeomorph_mpullback_neg_eq_symplectization`: the
  Liouville collar in the convention `σ = -dθ`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.2 (the canonical form `ω = -dα` of a cotangent bundle).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (hypersurfaces of contact type).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2 (Liouville domains, with
  `ω = dθ_D`).
-/

public section

open Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}

/-- **Restricted contact type in the convention `σ = -dθ`.** If `dθ = -σ`, a map `ι` is of
restricted contact type for `σ` with primitive `-θ`, the primitive `θ_D` of the convention
`σ = dθ_D`, exactly when some smooth vector field `Z` with `ι_Z σ = -θ` is transverse along `ι`.
Such a `Z` is the Liouville field of `θ` in the convention `σ = -dθ`. -/
theorem isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg [IsManifold I 1 M]
    {σ : RoughForm I M ℝ 2} {θ : RoughForm I M ℝ 1} (hθ : mextDeriv θ = -σ) :
    IsRestrictedContactType J σ (-θ) ι ↔ ∃ Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) ∧ σ.interior Z = -θ ∧ IsTransverseAlong J Z ι := by
  rw [isRestrictedContactType_iff, mextDeriv_neg, hθ, neg_neg]
  exact and_iff_right rfl

variable {Z : (x : M) → TangentSpace I x}

/-- **The boundary contact form in the convention `σ = -dθ`.** Let `σ` be a nondegenerate two-form
with `σ = -dθ`, let `Z` be a smooth vector field with `ι_Z σ = -θ`, and let `ι : S → M` be a smooth
immersion, transverse to `Z`, of a manifold of one dimension less. Then the boundary form
`α = ι^* (-θ)`, which is `ι^* θ_D` for the primitive `θ_D = -θ` of the convention `σ = dθ_D`, is a
contact form. The restriction `ι^* θ = -α` is then a contact form too, by
`TauCeti.SmoothForm.isContactForm_neg_iff`, with Reeb field `-R_α`, by
`TauCeti.SmoothForm.IsContactForm.reebVectorField_neg`. -/
theorem isContactForm_mpullback_neg_of_mextDeriv_eq_neg [IsManifold I ∞ M] [IsManifold J 2 S]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {θ : SmoothForm I M ℝ 1}
    (hθ : mextDeriv θ.val = -σ.val) (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z))
    (hZθ : RoughForm.interior Z σ.val = -θ.val) (hZι : IsTransverseAlong J Z ι)
    (hι : ContMDiff J I ∞ ι) (hιs : ∀ s, Function.Injective (mfderiv J I ι s))
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    (SmoothForm.mpullback ι hι (-θ)).IsContactForm := by
  have hct : IsRestrictedContactType J σ.val (-θ).val ι := by
    rw [NegMemClass.coe_neg]
    exact (isRestrictedContactType_neg_iff_of_mextDeriv_eq_neg hθ).2 ⟨Z, hZ, hZθ, hZι⟩
  exact hct.isContactType.isContactForm_mpullback hσ hι hιs hdim

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M] [TopologicalSpace.PseudoMetrizableSpace S]

/-- **The Liouville collar in the convention `σ = -dθ`.** Let `σ` be a nondegenerate two-form with
`σ = -dθ`, let `Z` be a smooth vector field with `ι_Z σ = -θ`, and let `ι : S → M` be a smooth
embedding, transverse to `Z`, of a boundaryless manifold of one dimension less, so that
`α = ι^* (-θ)` is a contact form (`TauCeti.isContactForm_mpullback_neg_of_mextDeriv_eq_neg`).
Then for some positive continuous width `ε : S → ℝ` the local flow map `Φ(t, s) = φₜ(ι s)` of `Z`,
so with `Φ(0, s) = ι s`, is a diffeomorphism from `{(t, s) | |t| < ε s}` onto an open subset of
`M`, which pulls `-θ` back to `eᵗ α`, `θ` back to `eᵗ ι^* θ`, and `σ` back to `d(eᵗ α)`.

In the convention `σ = dθ_D` the first of these is the collar identity `Φ^* θ_D = eᵗ α`. -/
theorem exists_continuous_pos_partialDiffeomorph_mpullback_neg_eq_symplectization
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {θ : SmoothForm I M ℝ 1}
    (hθ : mextDeriv θ.val = -σ.val) (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z))
    (hZθ : RoughForm.interior Z σ.val = -θ.val) (hZι : IsTransverseAlong J Z ι)
    (hι : ContMDiff J I ∞ ι)
    (hιs : ∀ s, Function.Injective (mfderiv J I ι s)) (hιe : Topology.IsInducing ι)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ ε : C(S, ℝ), (∀ s, 0 < ε s) ∧ ∃ Φ : PartialDiffeomorph (𝓘(ℝ).prod J) I (ℝ × S) M ∞,
      Φ.source = {p : ℝ × S | |p.1| < ε p.2} ∧
      (⇑Φ = fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ (-θ.val) p =
        (SmoothForm.mpullback ι hι (-θ)).symplectization.val p) ∧
      (∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ θ.val p =
        (SmoothForm.mpullback ι hι θ).symplectization.val p) ∧
      ∀ p ∈ Φ.source, mpullback (𝓘(ℝ).prod J) I Φ σ.val p =
        mextDeriv (SmoothForm.mpullback ι hι (-θ)).symplectization.val p := by
  have hα := isContactForm_mpullback_neg_of_mextDeriv_eq_neg hσ hθ hZ hZθ hZι hι hιs hdim
  -- In the convention `σ = dθ_D`, `-θ` is a primitive of `σ` and `Z` is its Liouville field.
  have hdθ : mextDeriv (-θ).val = σ.val := by
    rw [NegMemClass.coe_neg, mextDeriv_neg, hθ, neg_neg]
  have hZα : (mextDeriv (-θ).val).interior Z = (-θ).val := by
    rw [hdθ, NegMemClass.coe_neg, hZθ]
  obtain ⟨ε, hε, Φ, hs, hΦ, hΦα, hΦdα⟩ :=
    exists_continuous_pos_partialDiffeomorph_flowOf_comp hZ hι hdim hZα hα hιe
  have hneg : SmoothForm.mpullback ι hι θ = -SmoothForm.mpullback ι hι (-θ) := by
    rw [map_neg, neg_neg]
  refine ⟨ε, hε, Φ, hs, hΦ, hΦα, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · -- Pullback is linear, and the symplectization form of `-β` is minus that of `β`.
    have h := hΦα p hp
    rw [NegMemClass.coe_neg, map_neg] at h
    rw [hneg, SmoothForm.symplectization_neg, NegMemClass.coe_neg, Pi.neg_apply, ← h,
      Pi.neg_apply, neg_neg]
  · have h := hΦdα p hp
    rwa [hdθ] at h

end TauCeti
