/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Twisted
public import TauCeti.Geometry.Symplectic.Hamiltonian.AlmostExistence
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

/-!
# Exact magnetic cotangent bundles

A one-form `σ` on a manifold `M` twists the canonical symplectic form `ω = dλ` of the cotangent
bundle `T*M` by the exact magnetic term `π^*dσ`, where `π : T*M → M` is the projection. The result
is the **exact magnetic symplectic form**

`ω_σ = ω + π^*dσ`

(`TauCeti.CotangentBundle.magneticSymplecticForm`), which models a charged particle in the
magnetic field `dσ`. It is the twisted symplectic form `ω + π^*β` of
`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Twisted` for the exact magnetic term `β = dσ`
(`TauCeti.CotangentBundle.magneticSymplecticForm_eq_twistedSymplecticForm`). It changes the
symplectic form exactly when `σ` is not closed
(`TauCeti.CotangentBundle.magneticSymplecticForm_eq_symplecticForm_iff`).

The magnetic term is removed by translating the fibres: the translation
`Ψ_σ(q, p) = (q, p + σ_q)` pulls `ω` back to `ω_σ`
(`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_eq_magneticSymplecticForm`),
so `Ψ_σ` is a symplectomorphism from `(T*M, ω_σ)` to `(T*M, ω)`
(`TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph`). This is the
translation of Barraud, Damian, Humilière and Oancea in the proof of their Corollary D, whose
canonical form `ω_Q = Σ dp_i ∧ dq_i` (§1.2, written `d(p dq)` in §4.2) is `ω`. In particular
`ω_σ` is symplectic (`TauCeti.CotangentBundle.isSymplectic_magneticSymplecticForm`). The
translation covers the identity of `M` (`TauCeti.vectorBundleTranslateDiffeomorph_apply`), so it
changes neither the projection to `M` of a map into `T*M` nor hence its degree over `M`, and it
carries the zero section to the graph of `σ`.

Consequently the contractible almost existence property in an exact magnetic cotangent bundle is
the same property in the standard one. A level `F⁻¹(c)` has it for `ω_σ` in a set `W` exactly
when the level `c` of `F ∘ Ψ_σ⁻¹`, which is `Ψ_σ(F⁻¹(c))`, has it for `ω` in `Ψ_σ(W)`
(`TauCeti.CotangentBundle.hasContractibleAlmostExistence_magneticSymplecticForm_iff`). This is
how Barraud, Damian, Humilière and Oancea transport their almost existence theorems for domains
of cotangent bundles to exact magnetic cotangent bundles (their Corollary D): the domain `U` is
replaced by `Ψ_σ(U)`, whose maps from closed manifolds have the same projections to `M`.
The translated function `F ∘ Ψ_σ⁻¹` is again smooth with compact sublevel sets and the same
regular values, and it is below `c` on `Ψ_σ(K)` when `F` is on `K`
(`exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm` in
`TauCeti.CotangentBundle`), so an almost existence theorem for `ω` stated for such functions, as
Theorems A and C are, gives the same theorem for `ω_σ`.

## Main declarations

* `TauCeti.CotangentBundle.magneticSymplecticForm`: the exact magnetic symplectic form
  `ω + π^*dσ`.
* `TauCeti.CotangentBundle.magneticSymplecticForm_eq_twistedSymplecticForm`: it is the twisted
  symplectic form with magnetic term `dσ`.
* `TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_eq_magneticSymplecticForm`:
  the fibre translation by `σ` pulls `ω` back to `ω_σ`.
* `TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph`: the fibre
  translation by `σ` is a symplectomorphism from `ω_σ` to `ω`.
* `TauCeti.CotangentBundle.isSymplectic_magneticSymplecticForm`: `ω_σ` is symplectic.
* `TauCeti.CotangentBundle.hasContractibleAlmostExistence_magneticSymplecticForm_iff`: almost
  existence for `ω_σ` is almost existence for `ω` after the fibre translation.
* `exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm` in
  `TauCeti.CotangentBundle`: for a smooth function `F` with compact sublevel sets, regular value
  `c` and below `c` on `K`, there is a smooth function `F'` (namely `F ∘ Ψ_σ⁻¹`) with compact
  sublevel sets, regular value `c` and below `c` on `Ψ_σ(K)`, whose almost existence at `c` for
  `ω` gives that of `F` for `ω_σ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2 and §4.2 (the convention
  `ω = dλ`), and Corollary D and its proof (the translation `Ψ_σ`).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **exact magnetic symplectic form** `ω_σ = ω + π^*dσ` of the cotangent bundle `T*M`, for a
one-form `σ` on `M`: the twisted symplectic form whose magnetic term is the exact two-form `dσ`. -/
def magneticSymplecticForm (σ : SmoothForm I M ℝ 1) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  twistedSymplecticForm (mextDerivₗ I 1 σ)

/-- The exact magnetic symplectic form of `σ` is the twisted symplectic form `ω + π^*β` with the
exact magnetic term `β = dσ`. -/
theorem magneticSymplecticForm_eq_twistedSymplecticForm (σ : SmoothForm I M ℝ 1) :
    magneticSymplecticForm σ = twistedSymplecticForm (mextDerivₗ I 1 σ) :=
  (rfl)

/-- Without a magnetic field the magnetic symplectic form is the canonical one. -/
@[simp]
theorem magneticSymplecticForm_zero :
    magneticSymplecticForm (0 : SmoothForm I M ℝ 1) = symplecticForm I M := by
  rw [magneticSymplecticForm_eq_twistedSymplecticForm, map_zero, twistedSymplecticForm_zero]

/-- The magnetic symplectic form of `σ` is the canonical one exactly when `σ` is closed, that is,
when the magnetic field `dσ` vanishes. -/
theorem magneticSymplecticForm_eq_symplecticForm_iff (σ : SmoothForm I M ℝ 1) :
    magneticSymplecticForm σ = symplecticForm I M ↔ σ.IsClosed := by
  rw [magneticSymplecticForm_eq_twistedSymplecticForm, twistedSymplecticForm_eq_symplecticForm_iff,
    SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]

/-- **The fibre translation by `σ` removes the magnetic term.** Translating the fibres of the
cotangent bundle by `σ`, `p ↦ p + σ_x`, pulls the canonical symplectic form back to the exact
magnetic symplectic form `ω + π^*dσ`. So this translation is a symplectomorphism from
`(T*M, ω_σ)` to `(T*M, ω)`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_eq_magneticSymplecticForm
    (σ : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
          (SmoothForm.degreeOneEquiv σ).contMDiff).contMDiff (symplecticForm I M) =
      magneticSymplecticForm σ := by
  rw [← twistedSymplecticForm_zero,
    mpullback_vectorBundleTranslateDiffeomorph_twistedSymplecticForm, zero_add,
    magneticSymplecticForm_eq_twistedSymplecticForm]

/-- The exact magnetic symplectic form is closed and nondegenerate. -/
theorem isSymplectic_magneticSymplecticForm (σ : SmoothForm I M ℝ 1) :
    (magneticSymplecticForm σ).IsSymplectic :=
  isSymplectic_twistedSymplecticForm (SmoothForm.isClosed_mextDerivₗ σ)

/-- **The magnetic fibre translation is a symplectomorphism**: the translation
`Ψ_σ(q, p) = (q, p + σ_q)` of the fibres, which is the translation of
Barraud–Damian–Humilière–Oancea in the proof of their Corollary D, is a symplectomorphism from
`(T*M, ω + π^*dσ)` to `(T*M, ω)`, covering the identity of `M`. It pulls the Liouville form `λ`
back to `λ + π^*σ`
(`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm`). -/
theorem isSymplectomorphism_vectorBundleTranslateDiffeomorph (σ : SmoothForm I M ℝ 1) :
    (magneticSymplecticForm σ).IsSymplectomorphism (symplecticForm I M)
      (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
        (SmoothForm.degreeOneEquiv σ).contMDiff) :=
  SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq.2
    (mpullback_vectorBundleTranslateDiffeomorph_eq_magneticSymplecticForm σ)

variable [FiniteDimensional ℝ E]

/-- **Almost existence transfers from `ω_σ` to `ω`.** This is the reduction step behind
Barraud–Damian–Humilière–Oancea, Corollary D (almost existence in an exact magnetic cotangent
bundle); it does not itself prove almost existence. Let `τ` be the fibre translation
`p ↦ p + σ_x`, which covers the identity of `M`. A level `F⁻¹(c)` has the contractible almost
existence property in `W` for the magnetic form `ω_σ` exactly when the level `c` of `F ∘ τ⁻¹`,
the hypersurface `τ(F⁻¹(c))`, has it in `τ(W)` for the canonical form `ω`. -/
theorem hasContractibleAlmostExistence_magneticSymplecticForm_iff (σ : SmoothForm I M ℝ 1)
    {W : Set (CotangentBundle I M)} {F : CotangentBundle I M → ℝ} {c : ℝ} :
    (magneticSymplecticForm σ).HasContractibleAlmostExistence W F c ↔
      (symplecticForm I M).HasContractibleAlmostExistence
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
          (SmoothForm.degreeOneEquiv σ).contMDiff '' W)
        (F ∘ (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
          (SmoothForm.degreeOneEquiv σ).contMDiff).symm) c :=
  (isSymplectic_symplecticForm.isNondegenerate.hasContractibleAlmostExistence_image_iff _
    (mpullback_vectorBundleTranslateDiffeomorph_eq_magneticSymplecticForm σ)).symm

/-- **Corollary D of Barraud–Damian–Humilière–Oancea, reduced to almost existence for `ω`.** Let
`τ` be the fibre translation `p ↦ p + σ_x`, which covers the identity of `M`, and let `F` be a
smooth function on `T*M` with compact sublevel sets and regular value `c`, below `c` on a set `K`.
Then there is a smooth function `F'` with compact sublevel sets and regular value `c`, below `c` on
`τ(K)`, such that if its level `c` has the contractible almost existence property for the
canonical form `ω`, the level `c` of `F` has it for the magnetic form `ω_σ`; namely `F ∘ τ⁻¹`.

So an almost existence theorem for the canonical form, for the regular levels of the functions
with compact sublevel sets that are below the level on a set `τ(K)`, gives the same theorem for
`ω_σ` on `K`. When `K` is the image of a map `φ` from a closed manifold, `τ(K)` is the image of
`τ ∘ φ`, whose projection to `M` is that of `φ`
(`TauCeti.vectorBundleTranslateDiffeomorph_apply`): this is how Theorems A and C of
Barraud–Damian–Humilière–Oancea pass to exact magnetic cotangent bundles. -/
theorem exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm
    (σ : SmoothForm I M ℝ 1)
    {F : CotangentBundle I M → ℝ} {c : ℝ} {K : Set (CotangentBundle I M)}
    (hF : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F)
    (hFc : ∀ b, IsCompact (F ⁻¹' Set.Iic b))
    (hreg : IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) F c) (hK : ∀ x ∈ K, F x < c) :
    ∃ F' : CotangentBundle I M → ℝ, ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F' ∧
      (∀ b, IsCompact (F' ⁻¹' Set.Iic b)) ∧
      IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) F' c ∧
      (∀ x ∈ vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
          (SmoothForm.degreeOneEquiv σ).contMDiff '' K, F' x < c) ∧
      ((symplecticForm I M).HasContractibleAlmostExistence Set.univ F' c →
        (magneticSymplecticForm σ).HasContractibleAlmostExistence Set.univ F c) := by
  set τ := vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
    (SmoothForm.degreeOneEquiv σ).contMDiff
  refine ⟨F ∘ τ.symm, hF.comp τ.symm.contMDiff, fun b ↦ ?_,
    (τ.symm.isRegularValue_comp_iff (by simp)).2 hreg, ?_, fun hae ↦ ?_⟩
  · -- The sublevel sets of `F ∘ τ⁻¹` are the images under `τ` of those of `F`.
    rw [Set.preimage_comp, ← τ.image_eq_preimage_symm]
    exact (hFc b).image τ.continuous
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hK x hx
  · rw [hasContractibleAlmostExistence_magneticSymplecticForm_iff,
      Set.image_univ_of_surjective (EquivLike.surjective _)]
    exact hae

end CotangentBundle

end TauCeti
