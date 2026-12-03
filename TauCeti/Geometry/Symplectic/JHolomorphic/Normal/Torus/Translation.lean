/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Translations of a torus acting on the realizations of its normal operator

Let `C = ℂ ⧸ Λ` be a torus, for a discrete subgroup `Λ` of `ℂ`, and `a ∈ C`. Translation by `a`
is a diffeomorphism `τ_a : x ↦ a + x` of `C` (`TauCeti.torusTranslate`). On the double cover
`ℂ ⧸ ker ι` of a torus cut out by a sign character `ι`, the deck transformation is such a
translation, by the class of a lattice vector `ω₀` with `ι ω₀ = 1`, and `a + a = 0`. This file lets
translations act on the two spaces between which the normal Cauchy–Riemann operator of a torus is
realized (`TauCeti.torusCauchyRiemannSobolevL`), and shows that they commute with that operator
when its coefficients are invariant.

**Sections.** On the Sobolev sections `W^{k,p}(C, ℂ)` of the trivial line, `τ_a` acts by
pulling back, `σ ↦ σ ∘ τ_a` (`TauCeti.SobolevSection.compDiffeomorphL`), complex linearly
(`TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`). When `a + a = 0` this is an
involution (`TauCeti.SobolevSection.compDiffeomorphL_torusTranslate_involutive`).

**One-forms.** The tangent bundle of `C` is canonically trivial and the derivative of `τ_a` is the
identity in this trivialization, so a one-form `θ` pulls back to `x ↦ θ (a + x)`. On the Sobolev
one-forms `W^{k,p}(C, T^*C ⊗ F)` with values in a finite-dimensional complex vector space `F` this
is `TauCeti.torusOneFormTranslateL`: if `θ` represents `w`, then `x ↦ θ (a + x)` represents its
image (`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`). It is built by reading
one-forms as sections of a trivial bundle, through the identification of `T_x^*C ⊗ F` with the
model fibre `ℂ →L[ℝ] F`, which is a smooth bundle isomorphism on `C`
(`AddSubgroup.contMDiffAt_oneForm_quotient_iff`), and pulling these sections back along `τ_a`.
The pullback of a `(0,1)`-form is a `(0,1)`-form, since the complex structure of `C` is
multiplication by `i` at every point, so the translation restricts to the Sobolev `(0,1)`-forms
`W^{k,p}(C, Λ^{0,1} ⊗ F)` (`TauCeti.torusZeroOneTranslateL`), where it is complex linear
(`TauCeti.torusZeroOneTranslateL_almostComplexStructure`). Translations compose
(`TauCeti.torusOneFormTranslateL_add`, `TauCeti.torusZeroOneTranslateL_add`), so translation by
an element with `a + a = 0` is an involution (`TauCeti.torusZeroOneTranslateL_involutive`).

**The operator.** If the coefficients `ν` and `μ` of `D = ∂bar + ν + μ conj` are invariant under
`τ_a`, then `D (σ ∘ τ_a) = (D σ) ∘ τ_a` (`TauCeti.torusCauchyRiemannOperator_comp_add_left`), and
for `1 ≤ p < ∞` the realizations `W^{1,p}(C, ℂ) → Lᵖ(C, Λ^{0,1})` satisfy `D ∘ τ_a^* = τ_a^* ∘ D`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`), by density of `C¹` sections.

So on the double cover of a torus, with coefficients pulled back from the torus, the deck
translation is a continuous involution of both spaces that commutes with multiplication by `i`
and with the realization of the normal operator. These are the hypotheses on the involutions under
which canonical determinant signs multiply along eigenspaces
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). The identification
of the `±1`-eigenspaces with the realizations twisted by sign characters is not made here.

## Main definitions

* `TauCeti.torusTranslate`: translation of `ℂ ⧸ Λ` by an element, as a diffeomorphism.
* `TauCeti.torusOneFormTranslateL`: its action on Sobolev one-forms.
* `TauCeti.torusZeroOneTranslateL`: its action on Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.SobolevSection.Represents.torusOneFormTranslateL`: the action on representatives.
* `TauCeti.torusZeroOneTranslateL_involutive`: translation by an element of order two is an
  involution of the `(0,1)`-forms.
* `TauCeti.SobolevSection.compDiffeomorphL_torusTranslate_involutive`: the same on sections.
* `TauCeti.torusZeroOneTranslateL_almostComplexStructure`: translations of `(0,1)`-forms are
  complex linear.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`: translations commute with the
  realization of a normal operator with invariant coefficients.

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

/-! ### Translations of the torus -/

/-- **Translation** `x ↦ a + x` of `ℂ ⧸ Λ` by an element `a`, as a smooth diffeomorphism. -/
def torusTranslate (a : ℂ ⧸ Λ) : (ℂ ⧸ Λ) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ) :=
  letI : ContMDiffVAdd 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ℂ ⧸ Λ) (ℂ ⧸ Λ) := ⟨contMDiff_add 𝓘(ℝ, ℂ) ∞⟩
  Diffeomorph.vadd 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a

@[simp]
theorem torusTranslate_apply (a x : ℂ ⧸ Λ) : torusTranslate a x = a + x :=
  (rfl)

/-- **The deck involution on sections.** Pulling Sobolev sections back along the translation by
an element `a` with `a + a = 0`, such as the deck transformation of a double cover of a torus, is
an involution. -/
theorem SobolevSection.compDiffeomorphL_torusTranslate_involutive {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {a : ℂ ⧸ Λ} (ha : a + a = 0) :
    Function.Involutive (compDiffeomorphL A A (torusTranslate a) μ p k) := fun w ↦ by
  rw [← ContinuousLinearMap.comp_apply,
    compDiffeomorphL_comp_self fun x ↦ by simp [← add_assoc, ha],
    ContinuousLinearMap.id_apply]

/-! ### The operator commutes with translations -/

/-- **The normal operator commutes with translations.** If the coefficients `ν` and `μ` are
invariant under translation by `a`, then `D (σ ∘ τ_a) = (D σ) ∘ τ_a` for every function `σ`, with
the one-forms at `x` and at `a + x` both read on the tangent space `ℂ`. -/
theorem torusCauchyRiemannOperator_comp_add_left {ν μ : ℂ ⧸ Λ → ℂ} {a : ℂ ⧸ Λ}
    (hν : ∀ x, ν (a + x) = ν x) (hμ : ∀ x, μ (a + x) = μ x) (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ (fun y ↦ σ (a + y)) x =
      torusCauchyRiemannOperator Λ ν μ σ (a + x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hσ : (fun w : ℂ ↦ σ ((c : ℂ ⧸ Λ) + (w : ℂ ⧸ Λ))) = fun w ↦ σ ((w + c : ℂ) : ℂ ⧸ Λ) :=
    funext fun w ↦ by rw [QuotientAddGroup.mk_add, add_comm]
  refine (torusCauchyRiemannOperator_quotientMk_apply (ν := ν) (μ := μ) _ z v).trans
    (Eq.trans ?_ (torusCauchyRiemannOperator_quotientMk_apply (ν := ν) (μ := μ) σ (c + z) v).symm)
  rw [hσ, conjWirtingerDeriv_comp_add_right (fun w : ℂ ↦ σ w), add_comm z c,
    QuotientAddGroup.mk_add, hν, hμ]

/-! ### One-forms as sections of a trivial bundle -/

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (F) in
/-- The model fibre `ℂ →L[ℝ] F` of `F`-valued one-forms on `ℂ ⧸ Λ`, identified with `Fin 2 → F` by
the values at `1` and `i`. Only its invertibility is used. -/
private def oneFormEquiv : (ℂ →L[ℝ] F) ≃L[ℝ] (Fin 2 → F) :=
  .ofContinuousLinearMap
    (.pi ![ContinuousLinearMap.apply ℝ F (1 : ℂ), ContinuousLinearMap.apply ℝ F Complex.I])
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ F Complex.reCLM).comp (.proj 0) +
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ F Complex.imCLM).comp (.proj 1))
    (by ext u i; fin_cases i <;> simp)
    (by
      ext θ z
      have h : θ z = θ ((z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I) := by
        simp [Complex.re_add_im]
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.id_apply]
      rw [h, map_add, map_smul, map_smul]
      simp)

variable (Λ F) in
/-- The fibre at `x` of `F`-valued one-forms on `ℂ ⧸ Λ`, identified with the fibre `Fin 2 → F` of
a trivial bundle through `oneFormEquiv`: the tangent space at `x` is `ℂ`. -/
private def torusOneFormEquiv (x : ℂ ⧸ Λ) :
    (TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) F x) ≃L[ℝ] Trivial (ℂ ⧸ Λ) (Fin 2 → F) x :=
  oneFormEquiv F

/-- `torusOneFormEquiv` is a smooth bundle isomorphism: a one-form on `ℂ ⧸ Λ` is smooth exactly when
it is smooth as a function to `ℂ →L[ℝ] F` (`AddSubgroup.contMDiffAt_oneForm_quotient_iff`). -/
private theorem contMDiff_torusOneFormEquiv :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, (ℂ →L[ℝ] F) →L[ℝ] (Fin 2 → F))) ∞ fun x : ℂ ⧸ Λ ↦
      TotalSpace.mk' ((ℂ →L[ℝ] F) →L[ℝ] (Fin 2 → F)) (E := fun x ↦
        (TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) F x) →L[ℝ] Trivial (ℂ ⧸ Λ) (Fin 2 → F) x) x
        (torusOneFormEquiv Λ F x : (TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) F x) →L[ℝ]
          Trivial (ℂ ⧸ Λ) (Fin 2 → F) x) := by
  refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦ Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  intro x
  exact (oneFormEquiv F : (ℂ →L[ℝ] F) →L[ℝ] (Fin 2 → F)).contDiff.contMDiff.contMDiffAt.comp x
    (AddSubgroup.contMDiffAt_oneForm_quotient_iff.1 (hs x))

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- Sobolev one-forms on `ℂ ⧸ Λ` as Sobolev sections of the trivial bundle with fibre `Fin 2 → F`
(`TauCeti.SobolevSection.bundleEquivL`). -/
private def torusOneFormSobolevEquiv := SobolevSection.bundleEquivL A.tangentHom
  (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)) volume p k
  contMDiff_torusOneFormEquiv

/-! ### Translations of one-forms -/

/-- **Translation of Sobolev one-forms.** The pullback `θ ↦ (x ↦ θ (a + x))` of one-forms on
`ℂ ⧸ Λ` along the translation `τ_a`, as a continuous linear map of `W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F)`
(`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`). The derivative of `τ_a` is the
identity of `ℂ`, so no derivative enters. -/
def torusOneFormTranslateL (a : ℂ ⧸ Λ) :
    SobolevSection A.tangentHom volume p k →L[ℝ] SobolevSection A.tangentHom volume p k :=
  (torusOneFormSobolevEquiv A p k).symm.toContinuousLinearMap.comp
    ((SobolevSection.compDiffeomorphL _ _ (torusTranslate a) volume p k).comp
      (torusOneFormSobolevEquiv A p k).toContinuousLinearMap)

variable {A p k}

/-- **Translation of a representative.** If the one-form `θ` represents `w`, then
`x ↦ θ (a + x)` represents the translate of `w` by `a`. -/
theorem SobolevSection.Represents.torusOneFormTranslateL (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (torusOneFormTranslateL A p k a w).Represents fun x ↦ θ (a + x) := by
  have h₁ : (torusOneFormSobolevEquiv A p k w).Represents fun x ↦ torusOneFormEquiv Λ F x (θ x) :=
    fun i ↦ by
      have h := chartValueL_bundleMapL_ae_coord
        (h := A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F))
        (hΦ := contMDiff_torusOneFormEquiv) hθ i
      rwa [← bundleEquivL_apply] at h
  have h₂ := Represents.compDiffeomorphL (A := A.tangentHom.ofBaseSet
    (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F))) (φ := torusTranslate a) h₁
  intro i
  have h₃ := chartValueL_bundleEquivL_symm_ae_coord (Φ := torusOneFormEquiv Λ F)
    (hΦ := contMDiff_torusOneFormEquiv) h₂ i
  -- `torusOneFormEquiv Λ F x` is `oneFormEquiv F` at every point.
  have hθ' : (fun x ↦ (torusOneFormEquiv Λ F x).symm
      (((fun x ↦ torusOneFormEquiv Λ F x (θ x)) ∘ torusTranslate a) x)) = fun x ↦ θ (a + x) :=
    funext fun x ↦ (oneFormEquiv F).symm_apply_apply _
  rw [hθ'] at h₃
  exact h₃

/-- Every Sobolev one-form on `ℂ ⧸ Λ` is represented by a function to `ℂ →L[ℝ] F`: the tangent
space at every point is `ℂ`. -/
private theorem exists_represents_oneForm (w : SobolevSection A.tangentHom volume p k) :
    ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
  SobolevSection.exists_ae_eq_coord w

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
  obtain ⟨θ, hθ⟩ := exists_represents_oneForm w
  refine (torusOneFormTranslateL_apply_eq_iff 0 hθ).2 ?_
  simpa only [ContinuousLinearMap.id_apply, zero_add] using hθ

variable (A p k) in
/-- **Translations compose**: translating by `a + b` is translating by `b`, then by `a`. -/
theorem torusOneFormTranslateL_add (a b : ℂ ⧸ Λ) :
    torusOneFormTranslateL A p k (a + b) =
      (torusOneFormTranslateL A p k a).comp (torusOneFormTranslateL A p k b) := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_represents_oneForm w
  refine (torusOneFormTranslateL_apply_eq_iff (a + b) hθ).2 ?_
  have h := SobolevSection.Represents.torusOneFormTranslateL a
    (SobolevSection.Represents.torusOneFormTranslateL b hθ)
  simp only [← add_assoc, add_comm b a] at h
  exact h

/-! ### Translations of `(0,1)`-forms -/

omit [FiniteDimensional ℂ F] in
/-- On `ℂ ⧸ Λ` the complex structure is multiplication by `i` at every point, so being a
`(0,1)`-form does not depend on the point at which a value in `ℂ →L[ℝ] F` is read. -/
private theorem isZeroOneForm_iff_forall {x : ℂ ⧸ Λ}
    (η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) F x) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ)).IsZeroOneForm η ↔
      ∀ v : ℂ, η (Complex.I • v) = -(Complex.I • η v) :=
  isZeroOneForm_iff.trans (forall_congr' fun v ↦ by
    -- The tangent space at `x` is `ℂ`; restate `v` as a complex number.
    obtain ⟨w, rfl⟩ : ∃ w : ℂ, w = v := ⟨v, rfl⟩
    have hJ : (ofComplexManifold ℂ (ℂ ⧸ Λ)).toEndomorphism x w = Complex.I • w :=
      ofComplexManifold_apply x w
    beta_reduce
    rw [hJ])

/-- **Translations preserve `(0,1)`-forms.** -/
theorem torusOneFormTranslateL_mem_zeroOneSobolevSections (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} (hw : w ∈ zeroOneSobolevSections A volume p k) :
    torusOneFormTranslateL A p k a w ∈ zeroOneSobolevSections A volume p k := by
  obtain ⟨θ, hθ⟩ := exists_represents_oneForm w
  -- `w` is its own `(0,1)`-projection, so it is represented by the `(0,1)`-part of `θ`.
  have hθ₀ : w.Represents fun x ↦
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ) F) (θ x) := by
    intro i
    have h := chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
    rwa [zeroOnePartSobolevL_coe (⟨w, hw⟩ : zeroOneSobolevSections A volume p k)] at h
  refine mem_zeroOneSobolevSections_of_isZeroOneForm
    (SobolevSection.Represents.torusOneFormTranslateL a hθ₀) fun x ↦ ?_
  exact (isZeroOneForm_iff_forall _).2 ((isZeroOneForm_iff_forall _).1
    (isZeroOneForm_zeroOnePart (x := a + x) (V := Trivial (ℂ ⧸ Λ) F) (θ (a + x))))

variable (A p k) in
/-- **Translation of Sobolev `(0,1)`-forms.** The pullback `θ ↦ (x ↦ θ (a + x))` along the
translation `τ_a`, as a continuous linear map of the Sobolev `(0,1)`-forms
`W^{k,p}(ℂ ⧸ Λ, Λ^{0,1} ⊗ F)`: the restriction of `TauCeti.torusOneFormTranslateL`
(`TauCeti.torusOneFormTranslateL_mem_zeroOneSobolevSections`). -/
def torusZeroOneTranslateL (a : ℂ ⧸ Λ) :
    zeroOneSobolevSections A volume p k →L[ℝ] zeroOneSobolevSections A volume p k :=
  ((torusOneFormTranslateL A p k a).comp (zeroOneSobolevSections A volume p k).subtypeL).codRestrict
    _ fun w ↦ torusOneFormTranslateL_mem_zeroOneSobolevSections a w.property

@[simp]
theorem coe_torusZeroOneTranslateL (a : ℂ ⧸ Λ) (w : zeroOneSobolevSections A volume p k) :
    (torusZeroOneTranslateL A p k a w : SobolevSection A.tangentHom volume p k) =
      torusOneFormTranslateL A p k a w :=
  (rfl)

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

/-- **Translations of `(0,1)`-forms are complex linear**: they commute with multiplication by `i`
(`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusZeroOneTranslateL_almostComplexStructure (a : ℂ ⧸ Λ)
    (w : zeroOneSobolevSections A volume p k) :
    torusZeroOneTranslateL A p k a (zeroOneSobolevSections.almostComplexStructure A volume p k w) =
      zeroOneSobolevSections.almostComplexStructure A volume p k
        (torusZeroOneTranslateL A p k a w) := by
  obtain ⟨θ, hθ⟩ := exists_represents_oneForm (w : SobolevSection A.tangentHom volume p k)
  rw [zeroOneSobolevSections.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  have h₁ := SobolevSection.Represents.torusOneFormTranslateL a
    fun i ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i)
  have h₂ : ((zeroOneSobolevSections.complexStructureL A volume p k
      (torusZeroOneTranslateL A p k a w) : SobolevSection A.tangentHom volume p k)).Represents
        (Complex.I • fun x ↦ θ (a + x)) := fun i ↦
    zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord
      (SobolevSection.Represents.torusOneFormTranslateL a hθ i)
  exact Subtype.ext (SobolevSection.eq_of_ae_eq_coord h₁ h₂)

end OneForm

/-! ### Translations commute with the realization of the normal operator -/

section Operator

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)

/-- The translate `x ↦ σ (a + x)` of a `C¹` section of the trivial line over `ℂ ⧸ Λ`. -/
private def translateSection (a : ℂ ⧸ Λ)
    (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯ :=
  ⟨fun x ↦ σ (a + x), Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
    (Trivial.contMDiff_mk_iff.1 σ.contMDiff).2.comp
      ((torusTranslate a).contMDiff.of_le (by exact_mod_cast le_top))⟩⟩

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
        (SobolevSection.compDiffeomorphL A A (torusTranslate a) volume p 1) =
      (torusZeroOneTranslateL A p 0 a).comp (torusCauchyRiemannSobolevL A hν hμ p) := by
  -- Both sides are continuous, so it suffices to compare them on the dense `C¹` sections.
  refine ContinuousLinearMap.ext fun w ↦ congrFun (Continuous.ext_on
    (SobolevSection.denseRange_ofContMDiffSection A volume p 1 hp)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_) w
  rintro _ ⟨σ, rfl⟩
  have hσ := SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 σ
  -- The pullback of the Sobolev section of `σ` is the Sobolev section of its translate.
  have hC : SobolevSection.compDiffeomorphL A A (torusTranslate a) volume p 1
      (SobolevSection.ofContMDiffSection A volume p 1 σ) =
        SobolevSection.ofContMDiffSection A volume p 1 (translateSection a σ) :=
    (SobolevSection.compDiffeomorphL_apply_eq_iff hσ).2
      (SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 (translateSection a σ))
  -- On smooth sections the realization is the operator itself.
  have hD (τ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
      ((torusCauchyRiemannSobolevL A hν hμ p (SobolevSection.ofContMDiffSection A volume p 1 τ) :
        SobolevSection A.tangentHom volume p 0)).Represents
          (torusCauchyRiemannOperator Λ ν μ τ) := fun i ↦ by
    rw [torusCauchyRiemannSobolevL_def]
    exact (FiniteBundleAtlas.ae_image_tangentHom_iff A volume i).2
      (IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae A _ _ volume p τ i)
  have hDσ' := hD (translateSection a σ)
  have hτ : torusCauchyRiemannOperator Λ ν μ (translateSection a σ) =
      fun x ↦ torusCauchyRiemannOperator Λ ν μ σ (a + x) :=
    funext (torusCauchyRiemannOperator_comp_add_left hνa hμa σ)
  rw [hτ] at hDσ'
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
  rw [hC]
  exact Subtype.ext (SobolevSection.eq_of_ae_eq_coord hDσ'
    (SobolevSection.Represents.torusOneFormTranslateL a (hD σ)))

end Operator

end TauCeti
