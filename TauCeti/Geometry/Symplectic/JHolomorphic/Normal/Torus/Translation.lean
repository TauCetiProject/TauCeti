/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.LocalDiffeomorph

/-!
# Translations of a torus acting on the realizations of its normal operator

Let `C = ℂ ⧸ Λ` be a torus, for a discrete subgroup `Λ` of `ℂ`, and `a ∈ C`. Translation by `a`
is a diffeomorphism `τ_a : x ↦ a + x` of `C` (`Diffeomorph.constVAdd`). On the double cover
`ℂ ⧸ ker ι` of a torus cut out by a sign character `ι`, the deck transformation is such a
translation, by the class of a lattice vector `ω₀` with `ι ω₀ = 1`, and `a + a = 0`. This file lets
translations act on the two spaces between which the normal Cauchy–Riemann operator of a torus is
realized (`TauCeti.torusCauchyRiemannSobolevL`), and shows that they commute with that operator
when its coefficients are invariant.

**Sections.** On the Sobolev sections `W^{k,p}(C, ℂ)` of the trivial line, `τ_a` acts by
pulling back, `σ ↦ σ ∘ τ_a` (`TauCeti.SobolevSection.compDiffeomorphL`), complex linearly
(`TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`). When `a + a = 0` this is an
involution (`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_involutive`). Translations of
sections compose (`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_add`), so translation by
`n • a` is the `n`-th power of translation by `a`
(`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_nsmul`); on a cyclic cover this makes the deck
transformation an endomorphism of finite order.

**One-forms.** The tangent bundle of `C` is canonically trivial and the derivative of `τ_a` is the
identity in this trivialization, so a one-form `θ` pulls back to `x ↦ θ (a + x)`. On the Sobolev
one-forms `W^{k,p}(C, T^*C ⊗ F)` with values in a finite-dimensional complex vector space `F` this
is `TauCeti.torusOneFormTranslateL`: if `θ` represents `w`, then `x ↦ θ (a + x)` represents its
image (`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`). It is the precomposition of
one-forms with the local diffeomorphism `τ_a` (`TauCeti.torusOneFormCompL`), which reads one-forms
as sections of a trivial bundle and pulls these back. The pullback of a `(0,1)`-form is a
`(0,1)`-form, since the complex structure of `C` is multiplication by `i` at every point, so the
translation restricts to the Sobolev `(0,1)`-forms `W^{k,p}(C, Λ^{0,1} ⊗ F)`
(`TauCeti.torusZeroOneTranslateL`, an instance of `TauCeti.torusZeroOneCompL`), where it is
complex linear (`TauCeti.torusZeroOneTranslateL_almostComplexStructure`). Translations compose
(`TauCeti.torusOneFormTranslateL_add`, `TauCeti.torusZeroOneTranslateL_add`), so translation by
an element with `a + a = 0` is an involution (`TauCeti.torusZeroOneTranslateL_involutive`), and
translation by `n • a` is the `n`-th power of translation by `a`
(`TauCeti.torusZeroOneTranslateL_nsmul`).

**The operator.** If the coefficients `ν` and `μ` of `D = ∂bar + ν + μ conj` are invariant under
`τ_a`, then `D (σ ∘ τ_a) = (D σ) ∘ τ_a` (`TauCeti.torusCauchyRiemannOperator_comp_add_left`; for
`∂bar` itself this is
`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left`), and for
`1 ≤ p < ∞` the realizations `W^{1,p}(C, ℂ) → Lᵖ(C, Λ^{0,1})` satisfy `D ∘ τ_a^* = τ_a^* ∘ D`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`), an instance of
`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`. More generally, if the
coefficients of `D'` translated by `a` are those of `D`, then `D ∘ τ_a^* = τ_a^* ∘ D'`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add`); for instance `D'` is
`∂bar + ν - μ conj` when `ν` is invariant and `μ` changes sign under `τ_a`.

So on the double cover of a torus, with coefficients pulled back from the torus, the deck
translation is a continuous involution of both spaces that commutes with multiplication by `i`
and with the realization of the normal operator. These are the hypotheses on the involutions under
which canonical determinant signs multiply along eigenspaces
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). The identification
of the `±1`-eigenspaces with the realizations twisted by sign characters is not made here.

## Main definitions

* `TauCeti.torusOneFormTranslateL`: the action of a translation on Sobolev one-forms.
* `TauCeti.torusZeroOneTranslateL`: its action on Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.SobolevSection.Represents.torusOneFormTranslateL`: the action on representatives.
* `TauCeti.torusZeroOneTranslateL_involutive`: translation by an element of order two is an
  involution of the `(0,1)`-forms.
* `TauCeti.SobolevSection.compDiffeomorphL_constVAdd_involutive`: the same on sections.
* `TauCeti.SobolevSection.compDiffeomorphL_constVAdd_nsmul`, `TauCeti.torusZeroOneTranslateL_nsmul`:
  translation by `n • a` is the `n`-th power of translation by `a`.
* `TauCeti.torusZeroOneTranslateL_almostComplexStructure`: translations of `(0,1)`-forms are
  complex linear.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left`: `∂bar`
  commutes with translations.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`: translations commute with the
  realization of a normal operator with invariant coefficients.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add`: translations intertwine
  the realizations of two normal operators whose coefficients differ by the translation.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set MeasureTheory ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-! ### Translations of the torus

Translation `τ_a : x ↦ a + x` of `ℂ ⧸ Λ` by `a` is the translation diffeomorphism
`Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a` of the additive self-action, whose `_apply`, `_zero`, `_add`
and `_symm` lemmas are its laws. -/

/-- **The deck involution on sections.** Pulling Sobolev sections back along the translation by
an element `a` with `a + a = 0`, such as the deck transformation of a double cover of a torus, is
an involution. -/
theorem SobolevSection.compDiffeomorphL_constVAdd_involutive {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {a : ℂ ⧸ Λ} (ha : a + a = 0) :
    Function.Involutive (compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) μ p k) :=
    fun w ↦ by
  rw [← ContinuousLinearMap.comp_apply,
    compDiffeomorphL_comp_self fun x ↦ by simp [← add_assoc, ha],
    ContinuousLinearMap.id_apply]

/-- **Translations of sections compose**: pulling Sobolev sections back along the translation by
`a + b` is pulling back along the translation by `b`, then along the translation by `a`. -/
theorem SobolevSection.compDiffeomorphL_constVAdd_add {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (a b : ℂ ⧸ Λ) :
    compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ (a + b)) μ p k =
      (compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) μ p k).comp
        (compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ b) μ p k) := by
  rw [add_comm, Diffeomorph.constVAdd_add, compDiffeomorphL_trans]

/-- **Iterated translations of sections**: pulling Sobolev sections back along the translation by
`n • a` is the `n`-th power of pulling back along the translation by `a`. On a cyclic cover of a
torus, with `a` the class of a generator of the deck group, this makes the deck transformation an
endomorphism of finite order. -/
theorem SobolevSection.compDiffeomorphL_constVAdd_nsmul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k n : ℕ) (a : ℂ ⧸ Λ) :
    compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ (n • a)) μ p k =
      compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) μ p k ^ n := by
  induction n with
  | zero =>
    rw [zero_nsmul, Diffeomorph.constVAdd_zero, compDiffeomorphL_refl, pow_zero,
      ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [succ_nsmul, compDiffeomorphL_constVAdd_add, ih, pow_succ, ContinuousLinearMap.mul_def]

/-! ### The operator commutes with translations -/

/-- **The normal operator commutes with translations.** If the coefficients `ν'` and `μ'`
translated by `a` are `ν` and `μ`, then `D (σ ∘ τ_a) = (D' σ) ∘ τ_a` for every function `σ`,
where `D` and `D'` are the operators with coefficients `ν`, `μ` and `ν'`, `μ'`, with the one-forms
at `x` and at `a + x` both read on the tangent space `ℂ`. For coefficients invariant under
translation by `a`, `D'` is `D`. -/
theorem torusCauchyRiemannOperator_comp_add_left {ν μ ν' μ' : ℂ ⧸ Λ → ℂ} {a : ℂ ⧸ Λ}
    (hν : ∀ x, ν' (a + x) = ν x) (hμ : ∀ x, μ' (a + x) = μ x) (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ (fun y ↦ σ (a + y)) x =
      torusCauchyRiemannOperator Λ ν' μ' σ (a + x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hσ : (fun w : ℂ ↦ σ ((c : ℂ ⧸ Λ) + (w : ℂ ⧸ Λ))) = fun w ↦ σ ((w + c : ℂ) : ℂ ⧸ Λ) :=
    funext fun w ↦ by rw [QuotientAddGroup.mk_add, add_comm]
  refine (torusCauchyRiemannOperator_quotientMk_apply (ν := ν) (μ := μ) _ z v).trans
    (Eq.trans ?_ (torusCauchyRiemannOperator_quotientMk_apply (ν := ν') (μ := μ') σ (c + z) v).symm)
  rw [hσ, conjWirtingerDeriv_comp_add_right (fun w : ℂ ↦ σ w), add_comm z c,
    QuotientAddGroup.mk_add, hν, hμ]

/-- `∂bar` commutes with translations of the torus: `∂bar (σ ∘ τ_a) = (∂bar σ) ∘ τ_a`, the
one-forms at `x` and at `a + x` both read on the tangent space `ℂ`. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left
    (σ : ℂ ⧸ Λ → ℂ) (a x : ℂ ⧸ Λ) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction (fun y ↦ σ (a + y)) x =
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (a + x) := by
  have h := torusCauchyRiemannOperator_comp_add_left (ν := 0) (μ := 0) (ν' := 0) (μ' := 0) (a := a)
    (fun _ ↦ rfl) (fun _ ↦ rfl) σ x
  ext v
  have hv := congr($h v)
  rw [torusCauchyRiemannOperator_apply (fun y ↦ σ (a + y)) x v,
    torusCauchyRiemannOperator_apply σ (a + x) v] at hv
  simp only [Pi.zero_apply, zero_mul, add_zero] at hv
  exact hv

/-! ### Translations of one-forms -/

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Translation of Sobolev one-forms.** The pullback `θ ↦ (x ↦ θ (a + x))` of one-forms on
`ℂ ⧸ Λ` along the translation `τ_a`, as a continuous linear map of `W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F)`
(`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`): precomposition with `τ_a`
(`TauCeti.torusOneFormCompL`). The derivative of `τ_a` is the identity of `ℂ`, so no derivative
enters. -/
def torusOneFormTranslateL (a : ℂ ⧸ Λ) :
    SobolevSection A.tangentHom volume p k →L[ℝ] SobolevSection A.tangentHom volume p k :=
  torusOneFormCompL A A p k _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).isLocalDiffeomorph
    (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).surjective

variable {A p k}

/-- **Translation of one-forms, read as sections of a trivial bundle**
(`TauCeti.torusOneFormSobolevEquiv`), is the pullback along the translation
(`TauCeti.SobolevSection.compDiffeomorphL`). -/
theorem torusOneFormSobolevEquiv_torusOneFormTranslateL (a : ℂ ⧸ Λ)
    (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormSobolevEquiv A p k (torusOneFormTranslateL A p k a w) =
      SobolevSection.compDiffeomorphL _ _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p k
        (torusOneFormSobolevEquiv A p k w) := by
  rw [SobolevSection.compDiffeomorphL_eq_compLocalDiffeomorphL]
  exact torusOneFormSobolevEquiv_torusOneFormCompL _ _ _ w

/-- **Translation of a representative.** If the one-form `θ` represents `w`, then
`x ↦ θ (a + x)` represents the translate of `w` by `a`. -/
theorem SobolevSection.Represents.torusOneFormTranslateL (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (torusOneFormTranslateL A p k a w).Represents fun x ↦ θ (a + x) := by
  have h := hθ.torusOneFormCompL (A' := A) (p := p) (k := k)
    (hf := (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).isLocalDiffeomorph)
    (hfs := (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).surjective)
  simp only [Diffeomorph.constVAdd_apply, vadd_eq_add] at h
  exact h

/-- The translate of `w` by `a` is the Sobolev one-form represented by `x ↦ θ (a + x)`, for any
one-form `θ` representing `w`. -/
theorem torusOneFormTranslateL_apply_eq_iff (a : ℂ ⧸ Λ)
    {w w' : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F}
    (hθ : w.Represents θ) :
    torusOneFormTranslateL A p k a w = w' ↔ w'.Represents fun x ↦ θ (a + x) :=
  ⟨fun h ↦ h ▸ SobolevSection.Represents.torusOneFormTranslateL a hθ,
    fun h ↦ SobolevSection.eq_of_ae_eq_coord (SobolevSection.Represents.torusOneFormTranslateL a hθ)
      h⟩

variable (A p k) in
/-- Translation by `0` is the identity. -/
@[simp]
theorem torusOneFormTranslateL_zero :
    torusOneFormTranslateL A p k (0 : ℂ ⧸ Λ) = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  exact SobolevSection.eq_of_ae_eq_coord (SobolevSection.Represents.torusOneFormTranslateL 0 hθ)
    (by simpa only [ContinuousLinearMap.id_apply, zero_add] using hθ)

variable (A p k) in
/-- **Translations compose**: translating by `a + b` is translating by `b`, then by `a`. -/
theorem torusOneFormTranslateL_add (a b : ℂ ⧸ Λ) :
    torusOneFormTranslateL A p k (a + b) =
      (torusOneFormTranslateL A p k a).comp (torusOneFormTranslateL A p k b) := by
  ext1 w
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  have h := SobolevSection.Represents.torusOneFormTranslateL a
    (SobolevSection.Represents.torusOneFormTranslateL b hθ)
  simp only [← add_assoc, add_comm b a] at h
  exact SobolevSection.eq_of_ae_eq_coord
    (SobolevSection.Represents.torusOneFormTranslateL (a + b) hθ) h

/-! ### Translations of `(0,1)`-forms -/

/-- **Translations preserve `(0,1)`-forms.** -/
theorem torusOneFormTranslateL_mem_zeroOneSobolevSections (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} (hw : w ∈ zeroOneSobolevSections A volume p k) :
    torusOneFormTranslateL A p k a w ∈ zeroOneSobolevSections A volume p k :=
  torusOneFormCompL_mem_zeroOneSobolevSections hw

variable (A p k) in
/-- **Translation of Sobolev `(0,1)`-forms.** The pullback `θ ↦ (x ↦ θ (a + x))` along the
translation `τ_a`, as a continuous linear map of the Sobolev `(0,1)`-forms
`W^{k,p}(ℂ ⧸ Λ, Λ^{0,1} ⊗ F)`: the restriction of `TauCeti.torusOneFormTranslateL`
(`TauCeti.torusZeroOneCompL`). -/
def torusZeroOneTranslateL (a : ℂ ⧸ Λ) :
    zeroOneSobolevSections A volume p k →L[ℝ] zeroOneSobolevSections A volume p k :=
  torusZeroOneCompL A A p k _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).isLocalDiffeomorph
    (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).surjective

@[simp]
theorem coe_torusZeroOneTranslateL (a : ℂ ⧸ Λ) (w : zeroOneSobolevSections A volume p k) :
    (torusZeroOneTranslateL A p k a w : SobolevSection A.tangentHom volume p k) =
      torusOneFormTranslateL A p k a w :=
  coe_torusZeroOneCompL w

variable (A p k) in
/-- Translation of `(0,1)`-forms by `0` is the identity. -/
@[simp]
theorem torusZeroOneTranslateL_zero :
    torusZeroOneTranslateL A p k (0 : ℂ ⧸ Λ) = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  exact Subtype.ext (by simp)

variable (A p k) in
/-- **Translations of `(0,1)`-forms compose**: translating by `a + b` is translating by `b`, then
by `a`. -/
theorem torusZeroOneTranslateL_add (a b : ℂ ⧸ Λ) :
    torusZeroOneTranslateL A p k (a + b) =
      (torusZeroOneTranslateL A p k a).comp (torusZeroOneTranslateL A p k b) := by
  ext1 w
  exact Subtype.ext (by simp [torusOneFormTranslateL_add])

variable (A p k) in
/-- **The deck involution.** Translation by an element `a` with `a + a = 0`, such as the deck
transformation of a double cover of a torus, is an involution of the Sobolev `(0,1)`-forms. -/
theorem torusZeroOneTranslateL_involutive {a : ℂ ⧸ Λ} (ha : a + a = 0) :
    Function.Involutive (torusZeroOneTranslateL A p k a) := fun w ↦ by
  rw [← ContinuousLinearMap.comp_apply, ← torusZeroOneTranslateL_add, ha,
    torusZeroOneTranslateL_zero, ContinuousLinearMap.id_apply]

variable (A p k) in
/-- **Iterated translations of `(0,1)`-forms**: translating by `n • a` is the `n`-th power of
translating by `a`. -/
theorem torusZeroOneTranslateL_nsmul (n : ℕ) (a : ℂ ⧸ Λ) :
    torusZeroOneTranslateL A p k (n • a) = torusZeroOneTranslateL A p k a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, torusZeroOneTranslateL_zero, pow_zero, ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [succ_nsmul, add_comm, torusZeroOneTranslateL_add, ih, pow_succ',
      ContinuousLinearMap.mul_def]

/-- **Translations of `(0,1)`-forms are complex linear**: they commute with multiplication by `i`
(`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusZeroOneTranslateL_almostComplexStructure (a : ℂ ⧸ Λ)
    (w : zeroOneSobolevSections A volume p k) :
    torusZeroOneTranslateL A p k a (zeroOneSobolevSections.almostComplexStructure A volume p k w) =
      zeroOneSobolevSections.almostComplexStructure A volume p k
        (torusZeroOneTranslateL A p k a w) :=
  torusZeroOneCompL_almostComplexStructure w

end OneForm

/-! ### Translations commute with the realization of the normal operator -/

section Operator

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)

include hν hμ in
/-- **Translations intertwine realizations of normal operators.** If the coefficients `ν'` and
`μ'` translated by `a` are `ν` and `μ`, then for `1 ≤ p < ∞` the realizations
`W^{1,p}(ℂ ⧸ Λ, ℂ) → Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` of `D = ∂bar + ν + μ conj` and `D' = ∂bar + ν' + μ' conj`
(`TauCeti.torusCauchyRiemannSobolevL`) satisfy `D ∘ τ_a^* = τ_a^* ∘ D'` for the pullbacks along
`τ_a` of sections (`TauCeti.SobolevSection.compDiffeomorphL`) and of `(0,1)`-forms
(`TauCeti.torusZeroOneTranslateL`). -/
theorem torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') {a : ℂ ⧸ Λ}
    (hνa : ∀ x, ν' (a + x) = ν x) (hμa : ∀ x, μ' (a + x) = μ x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1) =
      (torusZeroOneTranslateL A p 0 a).comp (torusCauchyRiemannSobolevL A hν' hμ' p) := by
  rw [SobolevSection.compDiffeomorphL_eq_compLocalDiffeomorphL]
  refine torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL hν' hμ' hν hμ _ _ (fun σ x ↦ ?_) hp
  -- The type of `torusCauchyRiemannOperator Λ ν μ σ y` depends on `y`, so `simp` cannot rewrite
  -- the point `τ_a x` and `rw` does; `simp` rewrites the translate under the binder.
  rw [Diffeomorph.constVAdd_apply, vadd_eq_add]
  simpa only [Diffeomorph.constVAdd_apply, vadd_eq_add]
    using torusCauchyRiemannOperator_comp_add_left hνa hμa σ x

include hν hμ in
/-- **Translations commute with the realization of the normal operator.** If the coefficients `ν`
and `μ` are invariant under translation by `a`, then for `1 ≤ p < ∞` the realization
`W^{1,p}(ℂ ⧸ Λ, ℂ) → Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` of `∂bar + ν + μ conj`
(`TauCeti.torusCauchyRiemannSobolevL`) intertwines the pullbacks along `τ_a` of sections
(`TauCeti.SobolevSection.compDiffeomorphL`) and of `(0,1)`-forms
(`TauCeti.torusZeroOneTranslateL`). -/
theorem torusCauchyRiemannSobolevL_comp_compDiffeomorphL {a : ℂ ⧸ Λ}
    (hνa : ∀ x, ν (a + x) = ν x) (hμa : ∀ x, μ (a + x) = μ x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1) =
      (torusZeroOneTranslateL A p 0 a).comp (torusCauchyRiemannSobolevL A hν hμ p) :=
  torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add hν hμ hν hμ hνa hμa hp

end Operator

end TauCeti
