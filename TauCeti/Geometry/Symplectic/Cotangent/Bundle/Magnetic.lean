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

A one-form `σ` on a manifold `M` twists the canonical symplectic form `ω = -dλ` of the cotangent
bundle `T*M` by the exact magnetic term `π^*dσ`, where `π : T*M → M` is the projection. The result
is the **exact magnetic symplectic form**

`ω_σ = ω + π^*dσ`

(`TauCeti.CotangentBundle.magneticSymplecticForm`), which models a charged particle in the
magnetic field `dσ`. It is the twisted symplectic form `ω + π^*β` of
`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Twisted` for the exact magnetic term `β = dσ`
(`TauCeti.CotangentBundle.magneticSymplecticForm_eq_twistedSymplecticForm`). It changes the
symplectic form exactly when `σ` is not closed
(`TauCeti.CotangentBundle.magneticSymplecticForm_eq_symplecticForm_iff`).

The magnetic term is removed by translating the fibres: the translation `τ(p) = p - σ_x` of a
covector `p` over `x` pulls `ω` back to `ω_σ`
(`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm`), so `τ`
is a symplectomorphism from `(T*M, ω_σ)` to `(T*M, ω)`
(`TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph_neg`). In
particular `ω_σ` is symplectic (`TauCeti.CotangentBundle.isSymplectic_magneticSymplecticForm`). The
translation covers the identity of `M` (`TauCeti.vectorBundleTranslateDiffeomorph_apply`), so it
changes neither the projection to `M` of a map into `T*M` nor hence its degree over `M`, and it
carries the zero section to the graph of `-σ`.

Barraud, Damian, Humilière and Oancea work with the opposite canonical form `ω_src = dλ = -ω`
(their `ω_Q = Σ dp_i ∧ dq_i` of §1.2, written `d(p dq)` in §4.2), the exact magnetic form
`ω_src + π^*dσ` and the translation `Ψ_σ(q, p) = (q, p + σ_q)` of the proof of their Corollary D,
which is a symplectomorphism from `ω_src + π^*dσ` to `ω_src`
(`TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph`). The fibre
negation `ν(q, p) = (q, -p)` (`TauCeti.CotangentBundle.fiberNeg`) translates between the two
conventions. It covers the identity of `M`, so it carries `ω_src + π^*dσ` to `ω + π^*dσ`
(`TauCeti.CotangentBundle.isSymplectomorphism_fiberNeg`, for every magnetic term `β` in place of
`dσ`), and it conjugates their translation `Ψ_σ` into the translation `Ψ'_σ(q, p) = (q, p - σ_q)`
used here, `ν ∘ Ψ_σ = Ψ'_σ ∘ ν`
(`TauCeti.CotangentBundle.vectorBundleTranslateDiffeomorph_trans_fiberNeg`).

Consequently the contractible almost existence property in an exact magnetic cotangent bundle is
the same property in the standard one. A level `F⁻¹(c)` has it for `ω_σ` in a set `W` exactly
when the level `c` of `F ∘ τ⁻¹`, which is `τ(F⁻¹(c))`, has it for `ω` in `τ(W)`
(`TauCeti.CotangentBundle.hasContractibleAlmostExistence_magneticSymplecticForm_iff`). This is
how Barraud, Damian, Humilière and Oancea transport their almost existence theorems for domains
of cotangent bundles to exact magnetic cotangent bundles (their Corollary D): the domain `U` is
replaced by `τ(U)`, whose maps from closed manifolds have the same projections to `M`.
The translated function `F ∘ τ⁻¹` is again smooth with compact sublevel sets and the same regular
values, and it is below `c` on `τ(K)` when `F` is on `K`
(`exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm` in
`TauCeti.CotangentBundle`), so an almost existence theorem for `ω` stated for such functions, as
Theorems A and C are, gives the same theorem for `ω_σ`.

## Main declarations

* `TauCeti.CotangentBundle.magneticSymplecticForm`: the exact magnetic symplectic form
  `ω + π^*dσ`.
* `TauCeti.CotangentBundle.magneticSymplecticForm_eq_twistedSymplecticForm`: it is the twisted
  symplectic form with magnetic term `dσ`.
* `TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm`: the
  fibre translation by `-σ` pulls `ω` back to `ω_σ`.
* `TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph_neg`: the fibre
  translation by `-σ` is a symplectomorphism from `ω_σ` to `ω`.
* `TauCeti.CotangentBundle.isSymplectic_magneticSymplecticForm`: `ω_σ` is symplectic.
* `TauCeti.CotangentBundle.isSymplectomorphism_fiberNeg`: the fibre negation is a symplectomorphism
  from `-ω + π^*β` to `ω + π^*β`.
* `TauCeti.CotangentBundle.isSymplectomorphism_vectorBundleTranslateDiffeomorph`: the fibre
  translation by `σ` is a symplectomorphism from `-ω + π^*dσ` to `-ω`.
* `TauCeti.CotangentBundle.vectorBundleTranslateDiffeomorph_trans_fiberNeg`: the fibre negation
  conjugates the translation by `σ` into the translation by `-σ`.
* `TauCeti.CotangentBundle.hasContractibleAlmostExistence_magneticSymplecticForm_iff`: almost
  existence for `ω_σ` is almost existence for `ω` after the fibre translation.
* `exists_hasContractibleAlmostExistence_magneticSymplecticForm_of_symplecticForm` in
  `TauCeti.CotangentBundle`: for a smooth function `F` with compact sublevel sets, regular value
  `c` and below `c` on `K`, there is a smooth function `F'` (namely `F ∘ τ⁻¹`) with compact
  sublevel sets, regular value `c` and below `c` on `τ(K)`, whose almost existence at `c` for `ω`
  gives that of `F` for `ω_σ`.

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

/-- **The fibre translation by `-σ` removes the magnetic term.** Translating the fibres of the
cotangent bundle by `-σ`, `p ↦ p - σ_x`, pulls the canonical symplectic form back to the exact
magnetic symplectic form `ω + π^*dσ`. So this translation is a symplectomorphism from
`(T*M, ω_σ)` to `(T*M, ω)`. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm (σ : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff).contMDiff (symplecticForm I M) =
      magneticSymplecticForm σ := by
  rw [← twistedSymplecticForm_zero,
    mpullback_vectorBundleTranslateDiffeomorph_twistedSymplecticForm, map_neg, zero_sub, neg_neg,
    magneticSymplecticForm_eq_twistedSymplecticForm]

/-- The exact magnetic symplectic form is closed and nondegenerate. -/
theorem isSymplectic_magneticSymplecticForm (σ : SmoothForm I M ℝ 1) :
    (magneticSymplecticForm σ).IsSymplectic :=
  isSymplectic_twistedSymplecticForm (SmoothForm.isClosed_mextDerivₗ σ)

/-! ### The source's sign convention -/

/-- **The fibre negation carries the twisted form of the opposite convention to the twisted
form.** The fibre negation `ν(q, p) = (q, -p)` pulls `ω + π^*β` back to `-ω + π^*β`: it reverses
the canonical form and, covering the identity of `M`, keeps the magnetic term. -/
theorem mpullback_fiberNeg_twistedSymplecticForm (β : SmoothTwoForm I M) :
    SmoothForm.mpullback _ (fiberNeg I M).contMDiff (twistedSymplecticForm β) =
      -symplecticForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) β := by
  rw [twistedSymplecticForm_def, map_add, mpullback_fiberNeg_symplecticForm,
    SmoothForm.mpullback_mpullback]
  -- The fibre negation covers the identity of `M`.
  have hproj : (TotalSpace.proj : CotangentBundle I M → M) ∘ fiberNeg I M = TotalSpace.proj :=
    funext fun p ↦ by rw [Function.comp_apply, fiberNeg_apply]
  simp only [hproj]

/-- **The fibre negation is a symplectomorphism from `-ω + π^*β` to `ω + π^*β`.** For `β = dσ`
this identifies the exact magnetic form `ω_src + π^*dσ` of Barraud–Damian–Humilière–Oancea, whose
canonical form is `ω_src = dλ = -ω` (their §1.2 and §4.2), with the exact magnetic form
`ω + π^*dσ` (`TauCeti.CotangentBundle.magneticSymplecticForm`). -/
theorem isSymplectomorphism_fiberNeg (β : SmoothTwoForm I M) :
    SmoothTwoForm.IsSymplectomorphism
      (-symplecticForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) β)
      (twistedSymplecticForm β) (fiberNeg I M) :=
  SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq.2 (mpullback_fiberNeg_twistedSymplecticForm β)

/-- **The magnetic fibre translation is a symplectomorphism**: the translation `p ↦ p - σ_x` of
the fibres is a symplectomorphism from `(T*M, ω + π^*dσ)` to `(T*M, ω)`, covering the identity of
`M`. It pulls the Liouville form `λ` back to `λ - π^*σ`
(`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_liouvilleForm` with
`α = -σ`). -/
theorem isSymplectomorphism_vectorBundleTranslateDiffeomorph_neg (σ : SmoothForm I M ℝ 1) :
    (magneticSymplecticForm σ).IsSymplectomorphism (symplecticForm I M)
      (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
        (SmoothForm.degreeOneEquiv (-σ)).contMDiff) :=
  SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq.2
    (mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm σ)

/-- **The fibre translation in the source's convention.** The translation `Ψ_σ(q, p) = (q, p + σ_q)`
of Barraud–Damian–Humilière–Oancea (the proof of their Corollary D) is a symplectomorphism from
their exact magnetic form `ω_src + π^*dσ` to their canonical form `ω_src`, where `ω_src = -ω`
(their §1.2 and §4.2). -/
theorem isSymplectomorphism_vectorBundleTranslateDiffeomorph (σ : SmoothForm I M ℝ 1) :
    SmoothTwoForm.IsSymplectomorphism
      (-symplecticForm I M +
        SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _)
          (mextDerivₗ I 1 σ))
      (-symplecticForm I M) (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
        (SmoothForm.degreeOneEquiv σ).contMDiff) := by
  rw [SmoothTwoForm.isSymplectomorphism_iff_mpullback_eq, map_neg,
    mpullback_vectorBundleTranslateDiffeomorph_symplecticForm, neg_sub, neg_add_eq_sub]

/-- **The fibre negation conjugates the two magnetic fibre translations**: `ν ∘ Ψ_σ = Ψ'_σ ∘ ν`,
where `ν(q, p) = (q, -p)` is the fibre negation, `Ψ_σ(q, p) = (q, p + σ_q)` is the fibre
translation of Barraud–Damian–Humilière–Oancea (the proof of their Corollary D) and
`Ψ'_σ(q, p) = (q, p - σ_q)` is the magnetic fibre translation of the convention `ω = -dλ`. Since
`ν` is an involution (`TauCeti.CotangentBundle.fiberNeg_symm`), `Ψ'_σ = ν ∘ Ψ_σ ∘ ν⁻¹`. -/
theorem vectorBundleTranslateDiffeomorph_trans_fiberNeg (σ : SmoothForm I M ℝ 1) :
    (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv σ)
        (SmoothForm.degreeOneEquiv σ).contMDiff).trans (fiberNeg I M) =
      (fiberNeg I M).trans (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
        (SmoothForm.degreeOneEquiv (-σ)).contMDiff) := by
  rw [fiberNeg_def, fiberDilation_def,
    vectorBundleTranslateDiffeomorph_trans_vectorBundleScalarDiffeomorph]
  -- Both translations add `-σ_x`: the sections `(-1) • σ` and `-σ` agree.
  congr 1
  exact Diffeomorph.ext fun p ↦ by simp

variable [FiniteDimensional ℝ E]

/-- **Almost existence transfers from `ω_σ` to `ω`.** This is the reduction step behind
Barraud–Damian–Humilière–Oancea, Corollary D (almost existence in an exact magnetic cotangent
bundle); it does not itself prove almost existence. Let `τ` be the fibre translation
`p ↦ p - σ_x`, which covers the identity of `M`. A level `F⁻¹(c)` has the contractible almost
existence property in `W` for the magnetic form `ω_σ` exactly when the level `c` of `F ∘ τ⁻¹`,
the hypersurface `τ(F⁻¹(c))`, has it in `τ(W)` for the canonical form `ω`. -/
theorem hasContractibleAlmostExistence_magneticSymplecticForm_iff (σ : SmoothForm I M ℝ 1)
    {W : Set (CotangentBundle I M)} {F : CotangentBundle I M → ℝ} {c : ℝ} :
    (magneticSymplecticForm σ).HasContractibleAlmostExistence W F c ↔
      (symplecticForm I M).HasContractibleAlmostExistence
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff '' W)
        (F ∘ (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff).symm) c :=
  (isSymplectic_symplecticForm.isNondegenerate.hasContractibleAlmostExistence_image_iff _
    (mpullback_vectorBundleTranslateDiffeomorph_neg_symplecticForm σ)).symm

/-- **Corollary D of Barraud–Damian–Humilière–Oancea, reduced to almost existence for `ω`.** Let
`τ` be the fibre translation `p ↦ p - σ_x`, which covers the identity of `M`, and let `F` be a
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
      (∀ x ∈ vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
          (SmoothForm.degreeOneEquiv (-σ)).contMDiff '' K, F' x < c) ∧
      ((symplecticForm I M).HasContractibleAlmostExistence Set.univ F' c →
        (magneticSymplecticForm σ).HasContractibleAlmostExistence Set.univ F c) := by
  set τ := vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (-σ))
    (SmoothForm.degreeOneEquiv (-σ)).contMDiff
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
