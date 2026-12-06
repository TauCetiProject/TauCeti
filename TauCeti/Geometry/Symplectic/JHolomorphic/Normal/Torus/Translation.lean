/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SMul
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
is a diffeomorphism `τ_a : x ↦ a + x` of `C` (`Diffeomorph.constVAdd`). On the double cover
`ℂ ⧸ ker ι` of a torus cut out by a sign character `ι`, the deck transformation is such a
translation, by the class of a lattice vector `ω₀` with `ι ω₀ = 1`, and `a + a = 0`. This file lets
translations act on the two spaces between which the normal Cauchy–Riemann operator of a torus is
realized (`TauCeti.torusCauchyRiemannSobolevL`), and shows that they commute with that operator
when its coefficients are invariant.

**Sections.** On the Sobolev sections `W^{k,p}(C, ℂ)` of the trivial line, `τ_a` acts by
pulling back, `σ ↦ σ ∘ τ_a` (`TauCeti.SobolevSection.compDiffeomorphL`), complex linearly
(`TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`). When `a + a = 0` this is an
involution (`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_involutive`).

**One-forms.** The tangent bundle of `C` is canonically trivial and the derivative of `τ_a` is the
identity in this trivialization, so a one-form `θ` pulls back to `x ↦ θ (a + x)`. On the Sobolev
one-forms `W^{k,p}(C, T^*C ⊗ F)` with values in a finite-dimensional complex vector space `F` this
is `TauCeti.torusOneFormTranslateL`: if `θ` represents `w`, then `x ↦ θ (a + x)` represents its
image (`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`). It is built by reading
one-forms as sections of a trivial bundle (`TauCeti.torusOneFormSobolevEquiv`), through the
identification of `T_x^*C ⊗ F` with the model fibre `ℂ →L[ℝ] F`, which is a smooth bundle
isomorphism on `C` (`AddSubgroup.contMDiffAt_oneForm_quotient_iff`), and pulling these sections
back along `τ_a`.
The pullback of a `(0,1)`-form is a `(0,1)`-form, since the complex structure of `C` is
multiplication by `i` at every point, so the translation restricts to the Sobolev `(0,1)`-forms
`W^{k,p}(C, Λ^{0,1} ⊗ F)` (`TauCeti.torusZeroOneTranslateL`), where it is complex linear
(`TauCeti.torusZeroOneTranslateL_almostComplexStructure`). Translations compose
(`TauCeti.torusOneFormTranslateL_add`, `TauCeti.torusZeroOneTranslateL_add`), so translation by
an element with `a + a = 0` is an involution (`TauCeti.torusZeroOneTranslateL_involutive`).

**The operator.** If the coefficients `ν` and `μ` of `D = ∂bar + ν + μ conj` are invariant under
`τ_a`, then `D (σ ∘ τ_a) = (D σ) ∘ τ_a` (`TauCeti.torusCauchyRiemannOperator_comp_add_left`; for
`∂bar` itself this is
`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left`), and for
`1 ≤ p < ∞` the realizations `W^{1,p}(C, ℂ) → Lᵖ(C, Λ^{0,1})` satisfy `D ∘ τ_a^* = τ_a^* ∘ D`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`), by density of `C¹` sections.

So on the double cover of a torus, with coefficients pulled back from the torus, the deck
translation is a continuous involution of both spaces that commutes with multiplication by `i`
and with the realization of the normal operator. These are the hypotheses on the involutions under
which canonical determinant signs multiply along eigenspaces
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). The identification
of the `±1`-eigenspaces with the realizations twisted by sign characters is not made here.

## Main definitions

* `TauCeti.torusOneFormSobolevEquiv`: Sobolev one-forms as Sobolev sections of a trivial
  bundle.
* `TauCeti.torusOneFormTranslateL`: the action of a translation on Sobolev one-forms.
* `TauCeti.torusZeroOneTranslateL`: its action on Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.SobolevSection.Represents.torusOneFormTranslateL`: the action on representatives.
* `TauCeti.torusZeroOneTranslateL_involutive`: translation by an element of order two is an
  involution of the `(0,1)`-forms.
* `TauCeti.SobolevSection.compDiffeomorphL_constVAdd_involutive`: the same on sections.
* `TauCeti.torusZeroOneTranslateL_almostComplexStructure`: translations of `(0,1)`-forms are
  complex linear.
* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left`: `∂bar`
  commutes with translations.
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

/-- `∂bar` commutes with translations of the torus: `∂bar (σ ∘ τ_a) = (∂bar σ) ∘ τ_a`, the
one-forms at `x` and at `a + x` both read on the tangent space `ℂ`. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left
    (σ : ℂ ⧸ Λ → ℂ) (a x : ℂ ⧸ Λ) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction (fun y ↦ σ (a + y)) x =
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (a + x) := by
  have h := torusCauchyRiemannOperator_comp_add_left (ν := 0) (μ := 0) (a := a) (fun _ ↦ rfl)
    (fun _ ↦ rfl) σ x
  ext v
  have hv := congr($h v)
  rw [torusCauchyRiemannOperator_apply (fun y ↦ σ (a + y)) x v,
    torusCauchyRiemannOperator_apply σ (a + x) v] at hv
  simp only [Pi.zero_apply, zero_mul, add_zero] at hv
  exact hv

/-! ### One-forms as sections of a trivial bundle -/

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (F) in
/-- The model fibre `ℂ →L[ℝ] F` of `F`-valued one-forms on `ℂ ⧸ Λ`, identified with `Fin 2 → F` by
the values at the basis `1`, `i` of `ℂ` (`Complex.basisOneI`). Only its invertibility is used. -/
private def oneFormModelEquiv : (ℂ →L[ℝ] F) ≃L[ℝ] (Fin 2 → F) :=
  (Complex.basisOneI.equivFunL.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans
    (ContinuousLinearEquiv.piRing (Fin 2))

variable (Λ F) in
/-- The fibre at `x` of `F`-valued one-forms on `ℂ ⧸ Λ`, identified with the fibre `Fin 2 → F` of
a trivial bundle. The tangent space at `x` is `ℂ` and the fibres of the trivial bundles are `F` and
`Fin 2 → F` by definition, so this is `oneFormModelEquiv F` at every point. -/
private def torusOneFormEquiv (x : ℂ ⧸ Λ) :
    (TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) F x) ≃L[ℝ] Trivial (ℂ ⧸ Λ) (Fin 2 → F) x :=
  oneFormModelEquiv F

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
  have hL := (ContinuousLinearMap.contDiff (n := ∞)
    (oneFormModelEquiv F : (ℂ →L[ℝ] F) →L[ℝ] (Fin 2 → F))).contMDiff
  -- The fibres are the model fibres by definition, so `torusOneFormEquiv Λ F x` is
  -- `oneFormModelEquiv F` read on them.
  exact hL.contMDiffAt.comp x (AddSubgroup.contMDiffAt_oneForm_quotient_iff.1 (hs x))

omit [FiniteDimensional ℂ F] in
/-- `oneFormModelEquiv` reads a linear map `ℂ → F` by its values at the basis `1`, `i`. -/
private theorem oneFormModelEquiv_apply (θ : ℂ →L[ℝ] F) :
    oneFormModelEquiv F θ = ![θ 1, θ Complex.I] := by
  have key (i : Fin 2) :
      Complex.basisOneI.equivFunL.symm (Pi.single i 1) = Complex.basisOneI i := by
    rw [← Complex.basisOneI.equivFunL_symm_apply_repr (Complex.basisOneI i),
      Module.Basis.repr_self, Finsupp.single_eq_pi_single]
  ext i
  fin_cases i <;> simp [oneFormModelEquiv, ContinuousLinearEquiv.piRing, key]

omit [FiniteDimensional ℂ F] in
/-- `torusOneFormEquiv` reads a one-form by its values at the basis `1`, `i` of `ℂ`. -/
private theorem torusOneFormEquiv_apply (x : ℂ ⧸ Λ) (θ : ℂ →L[ℝ] F) :
    torusOneFormEquiv Λ F x θ = ![θ 1, θ Complex.I] :=
  oneFormModelEquiv_apply θ

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Sobolev one-forms on a torus as sections of a trivial bundle.** The tangent bundle of
`ℂ ⧸ Λ` is canonically trivial, so reading a one-form `θ` by its values `θ 1` and `θ i` at the
basis `1`, `i` of `ℂ` identifies `W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F)` with the Sobolev sections of the
trivial bundle with fibre `Fin 2 → F` (`TauCeti.SobolevSection.bundleEquivL`;
`TauCeti.SobolevSection.Represents.torusOneFormSobolevEquiv`). Operations on sections of trivial
bundles, such as pulling back along a map of tori, thereby act on one-forms. -/
def torusOneFormSobolevEquiv :
    SobolevSection A.tangentHom volume p k ≃L[ℝ] SobolevSection
      (A.tangentHom.ofBaseSet (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)))
      volume p k :=
  SobolevSection.bundleEquivL A.tangentHom
    (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)) volume p k
    contMDiff_torusOneFormEquiv

variable {A p k}

/-- If the one-form `θ` represents `w`, then the section `x ↦ (θ x 1, θ x i)` of the trivial
bundle with fibre `Fin 2 → F` represents its image under `TauCeti.torusOneFormSobolevEquiv`. -/
theorem SobolevSection.Represents.torusOneFormSobolevEquiv
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (TauCeti.torusOneFormSobolevEquiv A p k w).Represents fun x ↦ ![θ x 1, θ x Complex.I] := by
  have h : (TauCeti.torusOneFormSobolevEquiv A p k w).Represents
      fun x ↦ torusOneFormEquiv Λ F x (θ x) := fun i ↦ by
    have h := chartValueL_bundleMapL_ae_coord
      (h := A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F))
      (hΦ := contMDiff_torusOneFormEquiv) hθ i
    rwa [← bundleEquivL_apply] at h
  rwa [funext fun x ↦ torusOneFormEquiv_apply x (θ x)] at h

/-- If the section `x ↦ (θ x 1, θ x i)` of the trivial bundle with fibre `Fin 2 → F` represents
`v`, then the one-form `θ` represents the inverse image of `v` under
`TauCeti.torusOneFormSobolevEquiv`. -/
theorem SobolevSection.Represents.torusOneFormSobolevEquiv_symm
    {v : SobolevSection
      (A.tangentHom.ofBaseSet (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)))
      volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F}
    (hθ : v.Represents fun x ↦ ![θ x 1, θ x Complex.I]) :
    ((TauCeti.torusOneFormSobolevEquiv A p k).symm v).Represents θ := fun i ↦ by
  rw [← funext fun x ↦ torusOneFormEquiv_apply x (θ x)] at hθ
  have h := chartValueL_bundleEquivL_symm_ae_coord (Φ := torusOneFormEquiv Λ F)
    (hΦ := contMDiff_torusOneFormEquiv) hθ i
  rwa [funext fun x ↦ (torusOneFormEquiv Λ F x).symm_apply_apply (θ x)] at h

variable (A p k)

/-! ### Translations of one-forms -/

/-- **Translation of Sobolev one-forms.** The pullback `θ ↦ (x ↦ θ (a + x))` of one-forms on
`ℂ ⧸ Λ` along the translation `τ_a`, as a continuous linear map of `W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F)`
(`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`). The derivative of `τ_a` is the
identity of `ℂ`, so no derivative enters. -/
def torusOneFormTranslateL (a : ℂ ⧸ Λ) :
    SobolevSection A.tangentHom volume p k →L[ℝ] SobolevSection A.tangentHom volume p k :=
  (torusOneFormSobolevEquiv A p k).symm.toContinuousLinearMap.comp
    ((SobolevSection.compDiffeomorphL _ _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p k).comp
      (torusOneFormSobolevEquiv A p k).toContinuousLinearMap)

/-- Read as sections of a trivial bundle (`TauCeti.torusOneFormSobolevEquiv`), the translation of
one-forms by `a` is the pullback of sections along `τ_a`. -/
theorem torusOneFormSobolevEquiv_torusOneFormTranslateL (a : ℂ ⧸ Λ)
    (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormSobolevEquiv A p k (torusOneFormTranslateL A p k a w) =
      SobolevSection.compDiffeomorphL _ _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p k
        (torusOneFormSobolevEquiv A p k w) := by
  simp [torusOneFormTranslateL]

variable {A p k}

/-- **Translation of a representative.** If the one-form `θ` represents `w`, then
`x ↦ θ (a + x)` represents the translate of `w` by `a`. -/
theorem SobolevSection.Represents.torusOneFormTranslateL (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (torusOneFormTranslateL A p k a w).Represents fun x ↦ θ (a + x) := by
  have h := Represents.compDiffeomorphL (A := A.tangentHom.ofBaseSet
    (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)))
    (φ := Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) hθ.torusOneFormSobolevEquiv
  rw [show ((fun x ↦ ![θ x 1, θ x Complex.I]) ∘ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) =
      fun x ↦ ![θ (a + x) 1, θ (a + x) Complex.I] from
    funext fun x ↦ by rw [Function.comp_apply, Diffeomorph.constVAdd_apply, vadd_eq_add]] at h
  exact h.torusOneFormSobolevEquiv_symm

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
  refine (torusOneFormTranslateL_apply_eq_iff 0 hθ).2 ?_
  simpa only [ContinuousLinearMap.id_apply, zero_add] using hθ

variable (A p k) in
/-- **Translations compose**: translating by `a + b` is translating by `b`, then by `a`. -/
theorem torusOneFormTranslateL_add (a b : ℂ ⧸ Λ) :
    torusOneFormTranslateL A p k (a + b) =
      (torusOneFormTranslateL A p k a).comp (torusOneFormTranslateL A p k b) := by
  ext1 w
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  refine (torusOneFormTranslateL_apply_eq_iff (a + b) hθ).2 ?_
  have h := SobolevSection.Represents.torusOneFormTranslateL a
    (SobolevSection.Represents.torusOneFormTranslateL b hθ)
  simp only [← add_assoc, add_comm b a] at h
  exact h

/-! ### Translations of `(0,1)`-forms -/

/-- **Translations preserve `(0,1)`-forms.** -/
theorem torusOneFormTranslateL_mem_zeroOneSobolevSections (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} (hw : w ∈ zeroOneSobolevSections A volume p k) :
    torusOneFormTranslateL A p k a w ∈ zeroOneSobolevSections A volume p k := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  -- `w` is its own `(0,1)`-projection, so it is represented by the `(0,1)`-part of `θ`.
  have hθ₀ : w.Represents fun x ↦
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ) F) (θ x) := by
    intro i
    have h := chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
    rwa [zeroOnePartSobolevL_coe (⟨w, hw⟩ : zeroOneSobolevSections A volume p k)] at h
  refine mem_zeroOneSobolevSections_of_isZeroOneForm
    (SobolevSection.Represents.torusOneFormTranslateL a hθ₀) fun x ↦ ?_
  -- The complex structure of `ℂ ⧸ Λ` is multiplication by `i` at `x` and at `a + x` alike.
  exact isZeroOneForm_ofComplexManifold_iff.2 (isZeroOneForm_ofComplexManifold_iff.1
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
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom volume p k)
  rw [zeroOneSobolevSections.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  have h₁ := SobolevSection.Represents.torusOneFormTranslateL a
    fun i ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i)
  simp only [Pi.smul_apply] at h₁
  have h₂ : ((zeroOneSobolevSections.complexStructureL A volume p k
      (torusZeroOneTranslateL A p k a w) : SobolevSection A.tangentHom volume p k)).Represents
        (Complex.I • fun x ↦ θ (a + x)) := fun i ↦
    zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord
      (SobolevSection.Represents.torusOneFormTranslateL a hθ i)
  rw [Pi.smul_def] at h₂
  refine Subtype.ext ?_
  rw [coe_torusZeroOneTranslateL]
  exact SobolevSection.eq_of_ae_eq_coord h₁ h₂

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
      ((contMDiff_add_left (I := 𝓘(ℝ, ℂ)) (n := ∞) (a := a)).of_le (by exact_mod_cast le_top))⟩⟩

@[simp]
private theorem translateSection_apply (a : ℂ ⧸ Λ)
    (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) (x : ℂ ⧸ Λ) :
    translateSection a σ x = σ (a + x) :=
  (rfl)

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
      (torusZeroOneTranslateL A p 0 a).comp (torusCauchyRiemannSobolevL A hν hμ p) := by
  -- Both sides are continuous, so it suffices to compare them on the dense `C¹` sections.
  refine ContinuousLinearMap.ext fun w ↦ congrFun (Continuous.ext_on
    (SobolevSection.denseRange_ofContMDiffSection A volume p 1 hp)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_) w
  rintro _ ⟨σ, rfl⟩
  have hσ := SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 σ
  -- The pullback of the Sobolev section of `σ` is the Sobolev section of its translate.
  have hC : SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1
      (SobolevSection.ofContMDiffSection A volume p 1 σ) =
        SobolevSection.ofContMDiffSection A volume p 1 (translateSection a σ) :=
    (SobolevSection.compDiffeomorphL_apply_eq_iff hσ).2 <| by
      rw [show ⇑σ ∘ ⇑(Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) = ⇑(translateSection a σ) from
        funext fun x ↦ by rw [Function.comp_apply, Diffeomorph.constVAdd_apply, vadd_eq_add,
          translateSection_apply]]
      exact SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 (translateSection a σ)
  have hDσ' := represents_torusCauchyRiemannSobolevL_ofContMDiffSection A hν hμ p
    (translateSection a σ)
  have hτ : torusCauchyRiemannOperator Λ ν μ (translateSection a σ) =
      fun x ↦ torusCauchyRiemannOperator Λ ν μ σ (a + x) := by
    rw [show ⇑(translateSection a σ) = fun y ↦ σ (a + y) from funext (translateSection_apply a σ)]
    exact funext (torusCauchyRiemannOperator_comp_add_left hνa hμa σ)
  rw [hτ] at hDσ'
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
  rw [hC]
  refine Subtype.ext ?_
  rw [coe_torusZeroOneTranslateL]
  exact SobolevSection.eq_of_ae_eq_coord hDσ'
    (SobolevSection.Represents.torusOneFormTranslateL a
      (represents_torusCauchyRiemannSobolevL_ofContMDiffSection A hν hμ p σ))

end Operator

end TauCeti
