/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.NormalForm
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Matrix slices and zero terms of a complete isotropic splitting

Let `D` be a complete rational isotropic splitting of a framed hermitian space `V` of signs `s` on
`n` over an empty core `V₀` along `p`, and let `T` be a framed hermitian space of signs `s′` on
`n′`. Throughout, `E` contains primitive fourth and seventh roots of unity, `θ` is a bounded form
on the data of `Hom(V, T)` invariant under the rational vectors of `Hom(V, T)`, and `μ` is a
right-invariant measure on the quotient of the adelic `n′ × p` matrices by the rational ones, along
which the zero terms and matrix slices are taken. Only
`TauCeti.IsotropicSplitting.apply_homSlice_eq_of_isEmpty` differs: it needs neither the roots of
unity nor the invariance of `μ`, but takes `μ` finite.

Because the core is empty, the pair Weil representation `ω_{1, b}` on `Hom(V₀, T)` acts
trivially on `(1, h)`, and every nonzero form `θ₀` on the data of `Hom(V₀, T)` is a theta functional
for some finite measure on the core quotient, a point
(`TauCeti.ReproducingModel.exists_isThetaFunctional_of_ne_zero`). So the only assumption on `θ₀` in
the results below is `θ₀ ≠ 0`. Consequently:

* the adelic Levi element `m(m, 1)` together with `h ∈ G(s′)` transforms the matrix slices of `D`
  under `ω_{υ₁^|p|, b}` by `(b_{|n′|}(det m))⁻¹ · |det m|^{|n′|/2}` and the substitution
  `X ↦ h⁻¹ X m` (`TauCeti.IsotropicSplitting.homSlice_pairWeilRep_adelicLevi_of_isEmpty`), so
  `ω_{υ₁^|p|, b}(1, h)` acts on matrix slices by `X ↦ h⁻¹ X`
  (`TauCeti.IsotropicSplitting.homSlice_pairWeilRep_one_of_isEmpty`);
* when `μ` is moreover a probability measure, the theta expansion of
  `ω_{υ₁^|p|, b}(1, h) f` expresses `θ(ω_{υ₁^|p|, b}(1, h) f)` as the convergent sum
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
* `TauCeti.IsotropicSplitting.apply_homSlice_eq_of_isEmpty`: `θ₀(f[X])` is the same for every
  nonzero form `θ₀` on the data of `Hom(V₀, T)`.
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
the two zero-term norm results holding for arbitrary norm-one automorphic characters `a`, `b`. The
form `θ₀` on the data of the zero space is any nonzero form.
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
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : θ₀ ≠ 0)

include hθ h₄ h₇ hθ₀ in
/-- **Levi law for the matrix slices of a complete splitting.** When the core `V₀` is empty,
`ω_{υ₁^|p|, b}(m(m, 1), h)` acts on the matrix slices of `D` by
`(b_{|n′|}(det m))⁻¹ · |det m|^{|n′|/2}` composed with the substitution `X ↦ h⁻¹ X m`.
Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational
vectors of `Hom(V, T)`, `μ` is right-invariant and `θ₀ ≠ 0`. -/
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
  obtain ⟨ν₀, _, _, hν₀⟩ :=
    exists_isThetaFunctional_of_ne_zero (φ := (V₀.hom T).rationalVectors) hθ₀
  have htriv : ∀ φ : W.spaceOfData (pairSigns s' s₀),
      W.pairWeilRep s₀ s' 1 b h₄ h₇ (1, h) φ = φ := fun φ ↦ by
    rw [pairWeilRep_of_isEmpty]
    simp [pairCharacter_apply]
  have h1 := D.homSlice_pairWeilRep_adelicLevi T W μ hθ h₄ h₇ hν₀ 1 b m 1 h X f
  simpa only [one_mul, htriv] using h1

include hθ h₄ h₇ hθ₀ in
/-- **Substitution law for a complete splitting.** When the core `V₀` is empty,
`ω_{υ₁^|p|, b}(1, h)` acts on the matrix slices of `D` by `X ↦ h⁻¹ X`.
Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational
vectors of `Hom(V, T)`, `μ` is right-invariant and `θ₀ ≠ 0`. -/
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

omit [μ.IsAddRightInvariant] in
include hθ in
/-- When the core `V₀` is empty, `μ` is finite and `θ` is invariant under the rational vectors of
`Hom(V, T)`, `θ₀(f[X])` is the same for every nonzero form `θ₀` on the data of `Hom(V₀, T)`: it is
the mean of the theta values of the translate of `f` along the frame `k`. -/
theorem apply_homSlice_eq_of_isEmpty [IsEmpty n₀] [IsFiniteMeasure μ]
    {θ₀ θ₀' : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ} (hθ₀ : θ₀ ≠ 0) (hθ₀' : θ₀' ≠ 0)
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    θ₀ (D.homSlice T W μ θ θ₀ X f) = θ₀' (D.homSlice T W μ θ θ₀' X f) := by
  have hv (ℓ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ) (v) : ℓ v = v 0 * ℓ vacuum := by
    conv_lhs => rw [eq_apply_zero_smul_vacuum v, map_smul, smul_eq_mul]
  have hvac {ℓ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) : ℓ vacuum ≠ 0 :=
    fun h ↦ hℓ <| ContinuousLinearMap.ext fun v ↦ by rw [hv, h, mul_zero, _root_.zero_apply]
  -- If a map has the theta values of the zero term for one form, a multiple has them for the other.
  have h_exists {ℓ ℓ' : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ} (hℓ' : ℓ' ≠ 0)
      (h : ∃ L, (D.homSource T).HasZeroTermValues W μ θ ℓ L) :
      ∃ L, (D.homSource T).HasZeroTermValues W μ θ ℓ' L := by
    obtain ⟨L, hL⟩ := h
    refine ⟨(ℓ vacuum / ℓ' vacuum) • L, (hasZeroTermValues_iff _ _ _).2 fun f y ↦ ?_⟩
    rw [← (hasZeroTermValues_iff _ _ _).1 hL f y, Subsingleton.elim y 0,
      HeisenbergDatum.Representation.zero_apply, HeisenbergDatum.Representation.zero_apply,
      _root_.smul_apply, map_smul, smul_eq_mul, hv ℓ' (L f), hv ℓ (L f)]
    field_simp [hvac hℓ']
  rw [homSlice_apply, homSlice_apply]
  by_cases h : ∃ L, (D.homSource T).HasZeroTermValues W μ θ θ₀ L
  · have h₁ := (D.homSource T).apply_dataHeisenbergRep_zeroTerm_of_exists W μ h
    have h₂ := (D.homSource T).apply_dataHeisenbergRep_zeroTerm_of_exists W μ (h_exists hθ₀' h)
    simpa only [HeisenbergDatum.Representation.zero_apply] using (h₁ _ 0).trans (h₂ _ 0).symm
  · rw [zeroTerm_eq_zero_of_not_exists _ _ _ h,
      zeroTerm_eq_zero_of_not_exists _ _ _ fun h' ↦ h (h_exists hθ₀ h')]
    simp

include hθ h₄ h₇ hθ₀ in
/-- **Theta expansion of `ω_{υ₁^|p|, b}(1, h) f` for a complete splitting.** When the core `V₀` is
empty and `μ` is a right-invariant probability measure, `θ(ω_{υ₁^|p|, b}(1, h) f)` is the convergent
sum of `θ₀(f[h⁻¹ x_T⁻¹ ξ])` over all rational `n′ × p` matrices `ξ`, for every nonzero form `θ₀` on
the data of `Hom(V₀, T)`. Here `E` contains primitive fourth and seventh roots of unity and `θ` is
invariant under the rational vectors of `Hom(V, T)`. -/
theorem hasSum_apply_homSlice_pairWeilRep_one_of_isEmpty [IsEmpty n₀]
    [IsProbabilityMeasure μ]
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
  -- Evaluation at the point of `Hom(V₀, T)` is a theta functional for the Haar probability measure.
  let ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := ⟨Measure.addHaarMeasure_self⟩
  have h_eval : (evalCLM 0 : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ) ≠ 0 :=
    (isThetaFunctional_evalCLM_zero ν₀).ne_zero
  have h1 := D.hasSum_apply_homSlice T W μ hθ h₄ h₇
    (isThetaFunctional_evalCLM_zero ν₀)
    (W.pairWeilRep s s' (normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (1, h) f)
  simpa only [D.homSlice_pairWeilRep_one_of_isEmpty T W μ hθ h₄ h₇ h_eval b h _ f,
    D.apply_homSlice_eq_of_isEmpty T W μ h_eval hθ₀] using h1

include hθ h₄ h₇ hθ₀ in
/-- **Parabolic scaling of the zero term norm for a complete splitting.** When the core `V₀` is
empty and `g ∈ G(s)` maps the adelic frame `k` of `D` to `k m` with `m ∈ GL_p(𝔸)`, a left factor
`g` multiplies the norm of the zero term of `ω_{a, b}(g′, 1) f` by `√|det m|^{|n′|}`.
Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational
vectors of `Hom(V, T)`, `μ` is right-invariant and `θ₀ ≠ 0`. -/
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
  obtain ⟨ν₀, _, _, hν₀⟩ :=
    exists_isThetaFunctional_of_ne_zero (φ := (V₀.hom T).rationalVectors) hθ₀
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
    D.zeroTerm_homSource_pairWeilRep_of_smul_kVec T W μ hθ h₄ h₇ hν₀ a' b hk hcore 1,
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
archimedean `r × n` matrix with `Z k′_∞ = 1`, let `θ₀′` be a nonzero form on the data of
`Hom(V₀′, T)`, and let `K ⊆ G(s)` be compact. For `x : p → ℕ`, let
`δ(x) = diag(2_∞ ^ x i) ∈ GL_p(𝔸)`. There is `R : ℝ≥0` such that for all `g ∈ K`, all
`x, u : p → ℕ` with `Z g_∞ k_∞ δ(x)_∞ = Z g_∞ k_∞ δ(u)_∞`, and all `f`,
`‖ev_{D′}(ω_{a, b}(g · m(δ(x), 1), 1) f)‖ ≤ R · ‖f‖ · (2^{d_∞})^{|n′| ∑ u_i}`, where
`d_∞ = #InfinitePlace(E)`. Here `E` contains primitive fourth and seventh roots of unity, `θ` is
invariant under the rational vectors of `Hom(V, T)`, and the measure `μ′` defining `ev_{D′}` is
right-invariant. -/
theorem exists_norm_zeroTerm_homSource_pairWeilRep_dyadic_le
    {n₀' r : Type*} [Fintype n₀'] [DecidableEq n₀'] [Fintype r] [DecidableEq r]
    [IsEmpty n₀'] {s₀' : n₀' → ℤˣ} {V₀' : FramedHermitianSpace E s₀'}
    (D' : IsotropicSplitting V.gram V₀'.gram r)
    (μ' : Measure (((n' × r → InfiniteAdeleRing E) × (n' × r → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × r)).rationalVectors.range))
    [μ'.IsAddRightInvariant]
    {θ₀' : W.spaceOfData (pairSigns s' s₀') →L[ℂ] ℂ} (hθ₀' : θ₀' ≠ 0)
    (a b : normOneAutomorphicCharacters E)
    (Z : Matrix r n (InfiniteAdeleRing E)) (hZ : Z * D'.infiniteSplitting.k = 1)
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K) :
    ∃ R : ℝ≥0, ∀ g ∈ K, ∀ x u : p → ℕ,
      Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
          D.infiniteSplitting.k *
          ((dyadicDiagonal E fun i ↦ (x i : ℤ)).1 : Matrix p p _) =
        Z * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
          D.infiniteSplitting.k *
          ((dyadicDiagonal E fun i ↦ (u i : ℤ)).1 : Matrix p p _) →
      ∀ f : W.spaceOfData (pairSigns s' s),
        ‖(D'.homSource T).zeroTerm W μ' θ θ₀' (W.pairWeilRep s s' a b h₄ h₇
          (g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1), 1) f)‖ ≤
          R * ‖f‖ * (((2 : ℝ) ^ Fintype.card (InfinitePlace E)) ^ ∑ i, u i) ^ Fintype.card n' := by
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
      (g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1))
  have hsqrt_m := hR₁ g hg κ hκ x u m hm₁ hm₂ hu
  have hkm : ∀ v, (g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1) * κ) • D'.kVec v =
      D'.kVec (Prod.adelicMulVec ((m.1 : Matrix r r _), (m.2 : Matrix r r _)) v) := fun v ↦ by
    rw [adelicUnitaryGroup.smul_eq_mulVec, D'.kVec_apply, D'.kVec_apply, Prod.adelicMulVec_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [mulVec_mulVec, hm₁, mulVec_mulVec]
    · rw [mulVec_mulVec, hm₂, mulVec_mulVec]
  have hscale := D'.norm_zeroTerm_homSource_pairWeilRep_mul_of_isEmpty T W μ' hθ h₄ h₇ hθ₀' a b
    hkm κ⁻¹ f
  rw [mul_inv_cancel_right] at hscale
  calc ‖(D'.homSource T).zeroTerm W μ' θ θ₀' (W.pairWeilRep s s' a b h₄ h₇
          (g * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1), 1) f)‖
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
