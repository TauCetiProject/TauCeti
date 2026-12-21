/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.NormalForm
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Matrix slices and zero terms of a complete isotropic splitting

Let `D` be a complete rational isotropic splitting of a framed hermitian space `V` of signs `s` on
`n` over an empty core `V₀` along `p`, and let `T` be a framed hermitian space of signs `s′` on
`n′`. Because the core is empty, the pair Weil representation `ω_{1, b}` on `Hom(V₀, T)` acts
trivially on `(1, h)`. Consequently:

* the adelic Levi element `m(m, 1)` together with `h ∈ G(s′)` transforms the matrix slices of `D`
  under `ω_{υ₁^|p|, b}` by `(b_{|n′|}(det m))⁻¹ · |det m|^{|n′|/2}` and the substitution
  `X ↦ h⁻¹ X m` (`TauCeti.IsotropicSplitting.homSlice_pairWeilRep_adelicLevi_of_isEmpty`), so
  `ω_{υ₁^|p|, b}(1, h)` acts on matrix slices by `X ↦ h⁻¹ X`
  (`TauCeti.IsotropicSplitting.homSlice_pairWeilRep_one_of_isEmpty`);
* when both quotient measures `μ` and `ν₀` are right-invariant probability measures, the theta
  expansion of `ω_{υ₁^|p|, b}(1, h) f` expresses `θ(ω_{υ₁^|p|, b}(1, h) f)` as the convergent sum
  of `θ₀(f[h⁻¹ x_T⁻¹ ξ])` over rational `n′ × p` matrices `ξ`
  (`TauCeti.IsotropicSplitting.hasSum_apply_homSlice_pairWeilRep_one_of_isEmpty`);
* an element `g ∈ G(s)` carrying the adelic frame `k` of `D` to `k m` scales the norm of the zero
  term of `ω_{a, b}(g g′, 1) f` by `√|det m|^{|n′|}`
  (`TauCeti.IsotropicSplitting.norm_zeroTerm_homSource_pairWeilRep_mul_of_isEmpty`);
* for any isotropic splitting `D` of `V` along `p`, a complete splitting `D′` of `V` along `r`, an
  archimedean left inverse `Z` of the frame `k′_∞` of `D′`, and a compact set `K ⊆ G(s)`, the zero
  term along `D′` of `ω_{a, b}(g · m(δ_x, 1), 1) f` is bounded by
  `R · ‖f‖ · (2^{d_∞})^{|n′| ∑ u_i}` (where `d_∞ = #InfinitePlace(E)`) uniformly for `g ∈ K` and
  `x, u : p → ℕ` with `Z g_∞ k_∞ δ(x)_∞ = Z g_∞ k_∞ δ(u)_∞`
  (`TauCeti.IsotropicSplitting.exists_norm_zeroTerm_homSource_pairWeilRep_dyadic_le`).

## Main results

* `TauCeti.IsotropicSplitting.homSlice_pairWeilRep_adelicLevi_of_isEmpty`: the Levi law for matrix
  slices of a complete splitting.
* `TauCeti.IsotropicSplitting.homSlice_pairWeilRep_one_of_isEmpty`: `G(s′)` acts by substitution
  on matrix slices of a complete splitting.
* `TauCeti.IsotropicSplitting.hasSum_apply_homSlice_pairWeilRep_one_of_isEmpty`: the theta
  expansion of `ω_{υ₁^|p|, b}(1, h) f` in matrix slices.
* `TauCeti.IsotropicSplitting.norm_zeroTerm_homSource_pairWeilRep_mul_of_isEmpty`: parabolic
  scaling of the norm of the zero term of a complete splitting.
* `TauCeti.IsotropicSplitting.exists_norm_zeroTerm_homSource_pairWeilRep_dyadic_le`: uniform
  torus bound for the zero term along a complete splitting `D′`.

## Provenance

Adapted from `New.SiegelWeil.mixedValue_splitWeil_levi`, `New.SiegelWeil.mixedValue_splitWeil`,
`New.SiegelWeil.hasSum_mixedValue_theta_splitWeil`, `New.SiegelWeil.norm_zeroTerm_parabolic_mul`,
and `New.SiegelWeil.exists_zeroTerm_normalisedTorus_le` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the theorems are stated for `mixedValue` and
`Lagrangian.zeroTerm` with the normalised torus factor factored out; here they are stated directly
on `TauCeti.IsotropicSplitting.homSlice` and `(D.homSource T).zeroTerm`, with the three slice
results fixing `a = υ₁^|p|` (generalizing `b` to an arbitrary norm-one automorphic character) and
the two zero-term norm results holding for arbitrary norm-one automorphic characters `a`, `b`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

private theorem isFiniteMeasure_of_isEmpty [IsEmpty n₀]
    (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀) : IsFiniteMeasure ν₀ := by
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  have h := hθ₀.integral_norm_sq_eq_one
  simp only [Subsingleton.elim (Quotient.out _)
    (0 : (n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])), integral_const, Measure.real_def,
    htop, ENNReal.toReal_top, zero_smul] at h
  norm_num at h

include hθ h₄ h₇ hθ₀ in
/-- **Levi law for the matrix slices of a complete splitting.** When the core `V₀` is empty,
`ω_{υ₁^|p|, b}(m(m, 1), h)` acts on the matrix slices of `D` by
`(b_{|n′|}(det m))⁻¹ · |det m|^{|n′|/2}` composed with the substitution `X ↦ h⁻¹ X m`. -/
theorem homSlice_pairWeilRep_adelicLevi_of_isEmpty [IsEmpty n₀]
    (b : normOneAutomorphicCharacters E) (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (h : adelicUnitaryGroup E s') (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s'
        (normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (D.adelicLevi (m, 1), h) f) =
      (((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n') •
        D.homSlice T W μ θ θ₀
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
              X.1 * (m.1 : Matrix p p _),
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
              X.2 * (m.2 : Matrix p p _)) f := by
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_of_isEmpty T W hθ₀
  have : ν₀.IsAddRightInvariant :=
    ⟨fun g ↦ by
      have hg : g = 0 := Quotient.inductionOn g fun x ↦ by rw [Subsingleton.elim x 0]; rfl
      rw [hg]; simp⟩
  have htriv : ∀ φ : W.spaceOfData (pairSigns s' s₀),
      W.pairWeilRep s₀ s' 1 b h₄ h₇ (1, h) φ = φ := fun φ ↦ by
    rw [pairWeilRep_apply, pairCharacter_apply]
    have hon : adelicUnitaryGroup.onHom E s₀ s' (1, h) = 1 := Subsingleton.elim _ _
    simp [hon]
  have h1 := D.homSlice_pairWeilRep_adelicLevi T W μ hθ h₄ h₇ hθ₀ 1 b m 1 h X f
  simpa only [one_mul, htriv] using h1

include hθ h₄ h₇ hθ₀ in
/-- **Substitution law for a complete splitting.** When the core `V₀` is empty,
`ω_{υ₁^|p|, b}(1, h)` acts on the matrix slices of `D` by `X ↦ h⁻¹ X`. -/
theorem homSlice_pairWeilRep_one_of_isEmpty [IsEmpty n₀]
    (b : normOneAutomorphicCharacters E) (h : adelicUnitaryGroup E s')
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s'
        (normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (1, h) f) =
      D.homSlice T W μ θ θ₀
        ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) * X.1,
          (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
            X.2) f := by
  have h1 := D.homSlice_pairWeilRep_adelicLevi_of_isEmpty T W μ hθ h₄ h₇ hθ₀ b 1 h X f
  rw [Prod.mk_one_one, map_one] at h1
  simpa using h1

include hθ h₄ h₇ hθ₀ in
/-- **Theta expansion of `ω_{υ₁^|p|, b}(1, h) f` for a complete splitting.** When the core `V₀` is
empty and both quotient measures `μ` and `ν₀` are right-invariant probability measures (with right
invariance of `ν₀` automatic on the empty core), `θ(ω_{υ₁^|p|, b}(1, h) f)` is the convergent sum
of `θ₀(f[h⁻¹ x_T⁻¹ ξ])` over all rational `n′ × p` matrices `ξ`. -/
theorem hasSum_apply_homSlice_pairWeilRep_one_of_isEmpty [IsEmpty n₀]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₀]
    (b : normOneAutomorphicCharacters E) (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    HasSum (fun ξ : Matrix n' p E ↦
      θ₀ (D.homSlice T W μ θ θ₀
        ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
            (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)),
          (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
            (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))) f))
      (θ (W.pairWeilRep s s' (normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (1, h) f)) := by
  have : ν₀.IsAddRightInvariant :=
    ⟨fun g ↦ by
      have hg : g = 0 := Quotient.inductionOn g fun x ↦ by rw [Subsingleton.elim x 0]; rfl
      rw [hg]; simp⟩
  have h1 := D.hasSum_apply_homSlice T W μ hθ h₄ h₇ hθ₀
    (W.pairWeilRep s s' (normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (1, h) f)
  simpa only [D.homSlice_pairWeilRep_one_of_isEmpty T W μ hθ h₄ h₇ hθ₀ b h _ f] using h1

include hθ h₄ h₇ hθ₀ in
/-- **Parabolic scaling of the zero term norm for a complete splitting.** When the core `V₀` is
empty and `g ∈ G(s)` maps the adelic frame `k` of `D` to `k m` with `m ∈ GL_p(𝔸)`, a left factor
`g` multiplies the norm of the zero term of `ω_{a, b}(g′, 1) f` by `√|det m|^{|n′|}`. -/
theorem norm_zeroTerm_homSource_pairWeilRep_mul_of_isEmpty [IsEmpty n₀]
    (a b : normOneAutomorphicCharacters E) {g : adelicUnitaryGroup E s}
    {m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((m.1 : Matrix p p (InfiniteAdeleRing E)),
        (m.2 : Matrix p p 𝔸ᶠ[E])) v))
    (g' : adelicUnitaryGroup E s) (f : W.spaceOfData (pairSigns s' s)) :
    ‖(D.homSource T).zeroTerm W μ θ θ₀ (W.pairWeilRep s s' a b h₄ h₇ (g * g', 1) f)‖ =
      √((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) ^
          Fintype.card n' *
        ‖(D.homSource T).zeroTerm W μ θ θ₀ (W.pairWeilRep s s' a b h₄ h₇ (g', 1) f)‖ := by
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_of_isEmpty T W hθ₀
  have : ν₀.IsAddRightInvariant :=
    ⟨fun g ↦ by
      have hg : g = 0 := Quotient.inductionOn g fun x ↦ by rw [Subsingleton.elim x 0]; rfl
      rw [hg]; simp⟩
  set a' : normOneAutomorphicCharacters E :=
    a * (normOneAutomorphicRestriction W.υ ^ Fintype.card p)⁻¹
  have ha : a = a' * normOneAutomorphicRestriction W.υ ^ Fintype.card p := by
    simp [a', mul_assoc]
  have hcore : ∀ w, ∃ c, g • D.coreVec w = D.coreVec ((1 : adelicUnitaryGroup E s₀) • w) +
      D.kVec c := fun w ↦ ⟨0, by simp [Subsingleton.elim w 0]⟩
  have hmul : W.pairWeilRep s s' a b h₄ h₇ (g * g', 1) f =
      W.pairWeilRep s s' a b h₄ h₇ (g, 1) (W.pairWeilRep s s' a b h₄ h₇ (g', 1) f) := by
    have hprod : (g * g', (1 : adelicUnitaryGroup E s')) = (g, 1) * (g', 1) := by simp
    rw [hprod, map_mul]
    rfl
  have htriv : ∀ φ : W.spaceOfData (pairSigns s' s₀),
      W.pairWeilRep s₀ s' a' b h₄ h₇ (1, 1) φ = φ := fun φ ↦ by
    rw [Prod.mk_one_one, map_one]; rfl
  rw [hmul, ha,
    D.zeroTerm_homSource_pairWeilRep_of_smul_kVec T W μ hθ h₄ h₇ hθ₀ a' b hk hcore 1,
    htriv, norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hunit : ‖((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
      (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)‖ = 1 := by
    simp [_root_.mul_apply, norm_pow, norm_inv, W.isSplitting.norm_apply]
  rw [hunit, inv_one, one_mul, ← ha]

include hθ h₄ h₇ in
/-- **Uniform torus bound for the zero term along a complete splitting.** Let `D` be an isotropic
splitting of `V` along `p`, let `D′` be a complete splitting of `V` along `r`, let `Z` be an
archimedean `r × n` matrix with `Z k′_∞ = 1`, and let `K ⊆ G(s)` be compact. For `x : p → ℕ`, let
`δ(x) = diag(2_∞ ^ x i) ∈ GL_p(𝔸)`. There is `R : ℝ≥0` such that for all `g ∈ K`, all
`x, u : p → ℕ` with `Z g_∞ k_∞ δ(x)_∞ = Z g_∞ k_∞ δ(u)_∞`, and all `f`,
`‖ev_{D′}(ω_{a, b}(g · m(δ(x), 1), 1) f)‖ ≤ R · ‖f‖ · (2^{d_∞})^{|n′| ∑ u_i}`, where
`d_∞ = #InfinitePlace(E)`. -/
theorem exists_norm_zeroTerm_homSource_pairWeilRep_dyadic_le
    {n₀' r : Type*} [Fintype n₀'] [DecidableEq n₀'] [Fintype r] [DecidableEq r]
    [IsEmpty n₀'] {s₀' : n₀' → ℤˣ} {V₀' : FramedHermitianSpace E s₀'}
    (D' : IsotropicSplitting V.gram V₀'.gram r)
    (μ' : Measure (((n' × r → InfiniteAdeleRing E) × (n' × r → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × r)).rationalVectors.range))
    [μ'.IsAddRightInvariant]
    {θ₀' : W.spaceOfData (pairSigns s' s₀') →L[ℂ] ℂ}
    {ν₀' : Measure (((n' × n₀' → InfiniteAdeleRing E) × (n' × n₀' → 𝔸ᶠ[E])) ⧸
      (V₀'.hom T).rationalVectors.range)}
    (hθ₀' : IsThetaFunctional (V₀'.hom T).rationalVectors ν₀' θ₀')
    (a b : normOneAutomorphicCharacters E)
    (Z : Matrix r n (InfiniteAdeleRing E)) (hZ : Z * D'.infiniteSplitting.k = 1)
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K) :
    ∃ R : ℝ≥0, ∀ g ∈ K, ∀ x u : p → ℕ,
      Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
          D.infiniteSplitting.k *
          ((GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
            (GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ (x i : ℤ))).1 : Matrix p p _) =
        Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
          D.infiniteSplitting.k *
          ((GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
            (GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ (u i : ℤ))).1 : Matrix p p _) →
      ∀ f : W.spaceOfData (pairSigns s' s),
        ‖(D'.homSource T).zeroTerm W μ' θ θ₀' (W.pairWeilRep s s' a b h₄ h₇
          (g * D.adelicLevi (GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
            (GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ (x i : ℤ)), 1), 1) f)‖ ≤
          R * ‖f‖ * (((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ ∑ i, u i) ^ Fintype.card n' := by
  let e := GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
  let δ : (p → ℕ) → GL p 𝔸[E] := fun x ↦ GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ (x i : ℤ)
  obtain ⟨R₁, hR₁⟩ := D.exists_ideleNorm_iwasawa_det_le D' Z hZ hK
  obtain ⟨R₂, -, hR₂⟩ := ContRepresentation.exists_norm_apply_le_of_isCompact
    (π := (W.pairWeilRep s s' a b h₄ h₇).toContRepresentation)
    (fun v ↦ by
      simpa only [ContinuousRep.toContRepresentation_apply] using
        (W.pairWeilRep s s' a b h₄ h₇).continuous_orbit v)
    ((adelicUnitaryGroup.isCompact_maxCompact s).prod
      (isCompact_singleton (x := (1 : adelicUnitaryGroup E s'))))
  refine ⟨(√R₁ ^ Fintype.card n' * (‖(D'.homSource T).zeroTerm W μ' θ θ₀'‖ * R₂)).toNNReal,
    fun g hg x u hu f ↦ ?_⟩
  obtain ⟨κ, hκ, m, -, -, hm₁, hm₂⟩ :=
    D'.exists_mem_maxCompact_mul_mul_k_eq_k_mul h₄ h₇ (0 : r → ℕ)
      (g * D.adelicLevi (e (δ x), 1))
  have hsqrt_m := hR₁ g hg κ hκ x u m hm₁ hm₂ hu
  have hkm : ∀ v, (g * D.adelicLevi (e (δ x), 1) * κ) • D'.kVec v =
      D'.kVec (Prod.adelicMulVec ((m.1 : Matrix r r _), (m.2 : Matrix r r _)) v) := fun v ↦ by
    rw [adelicUnitaryGroup.smul_eq_mulVec, D'.kVec_apply, D'.kVec_apply, Prod.adelicMulVec_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [mulVec_mulVec, hm₁, mulVec_mulVec]
    · rw [mulVec_mulVec, hm₂, mulVec_mulVec]
  have hscale := D'.norm_zeroTerm_homSource_pairWeilRep_mul_of_isEmpty T W μ' hθ h₄ h₇ hθ₀' a b
    hkm κ⁻¹ f
  rw [mul_inv_cancel_right] at hscale
  calc ‖(D'.homSource T).zeroTerm W μ' θ θ₀' (W.pairWeilRep s s' a b h₄ h₇
          (g * D.adelicLevi (e (δ x), 1), 1) f)‖
    _ = √((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℝ≥0) : ℝ) ^
            Fintype.card n' *
          ‖(D'.homSource T).zeroTerm W μ' θ θ₀' (W.pairWeilRep s s' a b h₄ h₇ (κ⁻¹, 1) f)‖ :=
        hscale
    _ ≤ (((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ (∑ i, u i) * √R₁) ^ Fintype.card n' *
          (‖(D'.homSource T).zeroTerm W μ' θ θ₀'‖ * (R₂ * ‖f‖)) := by
        refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_m _) ?_ (norm_nonneg _)
          (by positivity)
        have hrep := hR₂ (κ⁻¹, 1) ⟨inv_mem hκ, rfl⟩ f
        rw [ContinuousRep.toContRepresentation_apply] at hrep
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hrep (norm_nonneg _))
    _ = (√R₁ ^ Fintype.card n' * (‖(D'.homSource T).zeroTerm W μ' θ θ₀'‖ * R₂)) * ‖f‖ *
          (((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ ∑ i, u i) ^ Fintype.card n' := by
        rw [mul_pow]; ring
    _ ≤ ((√R₁ ^ Fintype.card n' * (‖(D'.homSource T).zeroTerm W μ' θ θ₀'‖ * R₂)).toNNReal : ℝ) *
          ‖f‖ * (((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ ∑ i, u i) ^ Fintype.card n' := by
        gcongr
        exact Real.le_coe_toNNReal _

end TauCeti.IsotropicSplitting
