/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Pulling the normal operator of a torus back along a finite cover

Let `Λ' ≤ Λ` be discrete subgroups of `ℂ`, so that the projection `π : ℂ ⧸ Λ' → ℂ ⧸ Λ`
(`AddSubgroup.quotientMapOfLE`) is a surjective local diffeomorphism
(`AddSubgroup.isLocalDiffeomorph_quotientMapOfLE`): for full lattices, a finite covering map of
tori, such as the double cover `ℂ ⧸ ker ι → ℂ ⧸ Λ` cut out by a sign character `ι` of `Λ`. Its deck
transformations are the translations `τ_a : x ↦ a + x` of `ℂ ⧸ Λ'` by the classes `a` of the
elements of `Λ`. This file shows that `π` carries the realization
`W^{1,p}(ℂ ⧸ Λ, ℂ) → Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` of a normal operator `D = ∂bar + ν + μ conj`
(`TauCeti.torusCauchyRiemannSobolevL`) into the realization on `ℂ ⧸ Λ'` of the pulled-back
operator, and identifies the source and target of the first with the deck-invariant parts of those
of the second.

**Sections.** On the Sobolev sections of the trivial line, the pullback along `π` is
`TauCeti.SobolevSection.compLocalDiffeomorphL`: it is injective, complex linear
(`TauCeti.SobolevSection.compLocalDiffeomorphL_almostComplexStructure`), and its range consists of
the sections invariant under the deck translations; for a double cover it is the `1`-eigenspace of
the deck involution
(`TauCeti.SobolevSection.range_compLocalDiffeomorphL_quotientMapOfLE_eq_eigenspace`).

**One-forms.** The tangent bundles of the two tori are canonically trivial and the derivative of
`π` is the identity in these trivializations, so a one-form `θ` on `ℂ ⧸ Λ` pulls back to
`x ↦ θ (π x)`. On Sobolev one-forms with values in a finite-dimensional complex vector space `F`
this is `TauCeti.torusOneFormCoverL`: if `θ` represents `w`, then `x ↦ θ (π x)` represents its
image (`TauCeti.SobolevSection.Represents.torusOneFormCoverL`). It is built by reading one-forms as
sections of a trivial bundle (`TauCeti.torusOneFormSobolevEquiv`) and pulling these back along
`π`, so it inherits injectivity (`TauCeti.torusOneFormCoverL_injective`) and descent: a one-form
on `ℂ ⧸ Λ'` fixed by translation by the class of every element of `Λ`
(`TauCeti.torusOneFormTranslateL`) is a pullback (`TauCeti.mem_range_torusOneFormCoverL_iff`).
Pullbacks of `(0,1)`-forms are `(0,1)`-forms, so the same holds for the Sobolev `(0,1)`-forms
(`TauCeti.torusZeroOneCoverL`, `TauCeti.mem_range_torusZeroOneCoverL_iff`), on which the pullback
is complex linear (`TauCeti.torusZeroOneCoverL_almostComplexStructure`). For a double cover,
whose fibres are the pairs `{x, a + x}` for the class `a` of one element of `Λ \ Λ'`, the pullbacks
of `(0,1)`-forms are the `1`-eigenspace of translation by `a`
(`TauCeti.range_torusZeroOneCoverL_eq_eigenspace`).

**The operator.** If `ν' = ν ∘ π` and `μ' = μ ∘ π`, then `D' (σ ∘ π) = (D σ) ∘ π` for the normal
operator `D'` with coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'`
(`TauCeti.torusCauchyRiemannOperator_comp_quotientMapOfLE`), and for `1 ≤ p < ∞` the realizations
satisfy `D' ∘ π^* = π^* ∘ D` (`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`), by
density of `C¹` sections.

So on a double cover, the restriction of `D'` to the `1`-eigenspaces of the deck involution, the
factor `D₊` of the product formula
`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul` for its canonical
determinant sign, is conjugate to `D` through complex-linear isomorphisms onto those eigenspaces.

## Main definitions

* `TauCeti.torusOneFormCoverL`: the pullback of Sobolev one-forms along `ℂ ⧸ Λ' → ℂ ⧸ Λ`.
* `TauCeti.torusZeroOneCoverL`: its restriction to Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.SobolevSection.Represents.torusOneFormCoverL`: the pullback on representatives.
* `TauCeti.torusOneFormCoverL_injective`, `TauCeti.torusZeroOneCoverL_injective`: the pullbacks
  are injective.
* `TauCeti.mem_range_torusOneFormCoverL_iff`, `TauCeti.mem_range_torusZeroOneCoverL_iff`: the
  pullbacks are the forms invariant under the deck translations.
* `TauCeti.range_torusZeroOneCoverL_eq_eigenspace`,
  `TauCeti.SobolevSection.range_compLocalDiffeomorphL_quotientMapOfLE_eq_eigenspace`: on a double
  cover, the pullbacks are the `1`-eigenspaces of the deck involution.
* `TauCeti.torusZeroOneCoverL_almostComplexStructure`: the pullback of `(0,1)`-forms is complex
  linear.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`: the realizations of a normal
  operator and of its pullback intertwine the pullbacks of sections and of `(0,1)`-forms.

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

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] (h : Λ' ≤ Λ)

/-! ### Sections -/

/-- **On a double cover, the pulled-back sections are the `1`-eigenspace of the deck
involution.** If every element of `Λ` lies in `Λ'` or in `g₀ + Λ'`, the pullbacks along
`ℂ ⧸ Λ' → ℂ ⧸ Λ` of the Sobolev sections of the trivial bundle with fibre `F`
(`TauCeti.SobolevSection.compLocalDiffeomorphL`) are the sections fixed by the pullback along the
translation by the class of `g₀`. -/
theorem SobolevSection.range_compLocalDiffeomorphL_quotientMapOfLE_eq_eigenspace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F))
    (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') F (Trivial (ℂ ⧸ Λ') F)) (μ : Measure ℂ)
    [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {g₀ : ℂ} (hg₀Λ : g₀ ∈ Λ)
    (hg₀ : ∀ g ∈ Λ, g ∈ Λ' ∨ g - g₀ ∈ Λ') :
    LinearMap.range (compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE h)
      (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' h)
      (AddSubgroup.quotientMapOfLE_surjective h)
      μ p k : SobolevSection A μ p k →ₗ[ℝ] SobolevSection A' μ p k) =
      Module.End.eigenspace (compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞
        (g₀ : ℂ ⧸ Λ')) μ p k : Module.End ℝ (SobolevSection A' μ p k)) 1 :=
  range_compLocalDiffeomorphL_eq_eigenspace _ _
    (fun x ↦ by
      rw [Diffeomorph.constVAdd_apply, vadd_eq_add]
      exact AddSubgroup.quotientMapOfLE_coe_add h ⟨g₀, hg₀Λ⟩ x)
    fun _ _ hx ↦ by
      rw [Diffeomorph.constVAdd_apply, vadd_eq_add]
      exact AddSubgroup.eq_or_eq_add_of_quotientMapOfLE_eq h hg₀ hx

/-! ### One-forms -/

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') F (Trivial (ℂ ⧸ Λ') F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Pullback of Sobolev one-forms along a cover of tori.** For discrete subgroups `Λ' ≤ Λ` of
`ℂ`, the pullback `θ ↦ (x ↦ θ (π x))` of one-forms along the projection
`π : ℂ ⧸ Λ' → ℂ ⧸ Λ`, as a continuous linear map
`W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F) → W^{k,p}(ℂ ⧸ Λ', T^*C' ⊗ F)`
(`TauCeti.SobolevSection.Represents.torusOneFormCoverL`). The derivative of `π` is the identity of
`ℂ`, so no derivative enters. -/
def torusOneFormCoverL :
    SobolevSection A.tangentHom volume p k →L[ℝ] SobolevSection A'.tangentHom volume p k :=
  (torusOneFormSobolevEquiv A' p k).symm.toContinuousLinearMap.comp
    ((SobolevSection.compLocalDiffeomorphL _ _ (AddSubgroup.quotientMapOfLE h)
      (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' h)
      (AddSubgroup.quotientMapOfLE_surjective h)
      volume p k).comp (torusOneFormSobolevEquiv A p k).toContinuousLinearMap)

variable {h A A' p k}

/-- **The pullback of a representative.** If the one-form `θ` represents `w`, then
`x ↦ θ (π x)` represents the pullback of `w` along `π : ℂ ⧸ Λ' → ℂ ⧸ Λ`. -/
theorem SobolevSection.Represents.torusOneFormCoverL {w : SobolevSection A.tangentHom volume p k}
    {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (torusOneFormCoverL h A A' p k w).Represents fun x ↦ θ (AddSubgroup.quotientMapOfLE h x) := by
  have h' := Represents.torusOneFormSobolevEquiv_symm (A := A') (Represents.compLocalDiffeomorphL
    (A := A'.tangentHom.ofBaseSet (A'.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)))
    (hf := AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' h)
    (hfs := AddSubgroup.quotientMapOfLE_surjective h) hθ.torusOneFormSobolevEquiv)
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h'
  exact h'

/-- The pullback of `w` is the Sobolev one-form represented by `x ↦ θ (π x)`, for any one-form
`θ` representing `w`. -/
theorem torusOneFormCoverL_apply_eq_iff {w : SobolevSection A.tangentHom volume p k}
    {w' : SobolevSection A'.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F}
    (hθ : w.Represents θ) :
    torusOneFormCoverL h A A' p k w = w' ↔
      w'.Represents fun x ↦ θ (AddSubgroup.quotientMapOfLE h x) :=
  ⟨fun h' ↦ h' ▸ SobolevSection.Represents.torusOneFormCoverL hθ,
    fun h' ↦ SobolevSection.eq_of_ae_eq_coord (SobolevSection.Represents.torusOneFormCoverL hθ)
      h'⟩

variable (h A A' p k) in
/-- **The pullback of one-forms is injective**: a one-form on `ℂ ⧸ Λ` whose pullback to
`ℂ ⧸ Λ'` vanishes almost everywhere vanishes almost everywhere. -/
theorem torusOneFormCoverL_injective : Function.Injective (torusOneFormCoverL h A A' p k) :=
  (torusOneFormSobolevEquiv A' p k).symm.injective.comp
    (SobolevSection.compLocalDiffeomorphL_injective.comp
      (torusOneFormSobolevEquiv A p k).injective)

/-- **Pulled-back one-forms are invariant under the deck translations**: translating the pullback
of a one-form by the class of an element of `Λ` (`TauCeti.torusOneFormTranslateL`) returns it. -/
@[simp]
theorem torusOneFormTranslateL_torusOneFormCoverL (g : Λ)
    (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormTranslateL A' p k ((g : ℂ) : ℂ ⧸ Λ') (torusOneFormCoverL h A A' p k w) =
      torusOneFormCoverL h A A' p k w := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord w
  have h' := SobolevSection.Represents.torusOneFormTranslateL ((g : ℂ) : ℂ ⧸ Λ')
    (SobolevSection.Represents.torusOneFormCoverL (h := h) (A' := A') hθ)
  have hfun : (fun x ↦ θ (AddSubgroup.quotientMapOfLE h (((g : ℂ) : ℂ ⧸ Λ') + x))) =
      fun x ↦ θ (AddSubgroup.quotientMapOfLE h x) :=
    funext fun x ↦ by rw [AddSubgroup.quotientMapOfLE_coe_add]
  rw [hfun] at h'
  exact ((torusOneFormCoverL_apply_eq_iff hθ).2 h').symm

/-- Translation of one-forms read as sections of a trivial bundle is the pullback along the
translation (`TauCeti.SobolevSection.compDiffeomorphL`). -/
private theorem torusOneFormSobolevEquiv_torusOneFormTranslateL (a : ℂ ⧸ Λ')
    (w : SobolevSection A'.tangentHom volume p k) :
    torusOneFormSobolevEquiv A' p k (torusOneFormTranslateL A' p k a w) =
      SobolevSection.compDiffeomorphL _ _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p k
        (torusOneFormSobolevEquiv A' p k w) := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord w
  have h' := (SobolevSection.Represents.torusOneFormTranslateL a hθ).torusOneFormSobolevEquiv
  refine SobolevSection.eq_of_ae_eq_coord h' ?_
  have h'' := SobolevSection.Represents.compDiffeomorphL
    (A := A'.tangentHom.ofBaseSet (A'.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)))
    (φ := Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) (SobolevSection.Represents.torusOneFormSobolevEquiv hθ)
  rwa [show ((fun x ↦ oneFormModelEquiv F (θ x)) ∘ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) =
    fun x ↦ oneFormModelEquiv F (θ (a + x)) from
      funext fun x ↦ by rw [Function.comp_apply, Diffeomorph.constVAdd_apply, vadd_eq_add]] at h''

/-- **One-forms invariant under the deck translations are pullbacks.** A Sobolev one-form on
`ℂ ⧸ Λ'` fixed by translation by the class of every element of `Λ` is the pullback of a Sobolev
one-form on `ℂ ⧸ Λ`. -/
theorem exists_torusOneFormCoverL_eq_of_forall_torusOneFormTranslateL_eq
    {w : SobolevSection A'.tangentHom volume p k}
    (hw : ∀ g : Λ, torusOneFormTranslateL A' p k ((g : ℂ) : ℂ ⧸ Λ') w = w) :
    ∃ v, torusOneFormCoverL h A A' p k v = w := by
  -- A discrete subgroup of `ℂ` is countable.
  have : Countable Λ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨v, hv⟩ := SobolevSection.exists_compLocalDiffeomorphL_eq_of_forall_compDiffeomorphL_eq
    (B := A.tangentHom.ofBaseSet (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)))
    (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' h)
      (AddSubgroup.quotientMapOfLE_surjective h)
    (g := fun g : Λ ↦ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ ((g : ℂ) : ℂ ⧸ Λ'))
    (fun _ _ hx ↦ by
      simpa only [Diffeomorph.constVAdd_apply, vadd_eq_add]
        using AddSubgroup.exists_coe_add_eq_of_quotientMapOfLE_eq h hx)
    (w := torusOneFormSobolevEquiv A' p k w)
    fun g ↦ by rw [← torusOneFormSobolevEquiv_torusOneFormTranslateL, hw g]
  refine ⟨(torusOneFormSobolevEquiv A p k).symm v, ?_⟩
  -- Unfold the pullback: read `v` back as a one-form, read it again, and pull it back.
  simp only [torusOneFormCoverL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hv, ContinuousLinearEquiv.symm_apply_apply]

/-- **The pulled-back one-forms are the deck-invariant one-forms.** A Sobolev one-form on
`ℂ ⧸ Λ'` is the pullback of a Sobolev one-form on `ℂ ⧸ Λ` exactly when translation by the class
of every element of `Λ` fixes it. -/
theorem mem_range_torusOneFormCoverL_iff {w : SobolevSection A'.tangentHom volume p k} :
    w ∈ LinearMap.range (torusOneFormCoverL h A A' p k :
      SobolevSection A.tangentHom volume p k →ₗ[ℝ] SobolevSection A'.tangentHom volume p k) ↔
      ∀ g : Λ, torusOneFormTranslateL A' p k ((g : ℂ) : ℂ ⧸ Λ') w = w := by
  refine ⟨?_, exists_torusOneFormCoverL_eq_of_forall_torusOneFormTranslateL_eq⟩
  rintro ⟨v, rfl⟩ g
  exact torusOneFormTranslateL_torusOneFormCoverL g v

/-! ### `(0,1)`-forms -/

/-- **Pullbacks preserve `(0,1)`-forms.** -/
theorem torusOneFormCoverL_mem_zeroOneSobolevSections {w : SobolevSection A.tangentHom volume p k}
    (hw : w ∈ zeroOneSobolevSections A volume p k) :
    torusOneFormCoverL h A A' p k w ∈ zeroOneSobolevSections A' volume p k := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  -- `w` is its own `(0,1)`-projection, so it is represented by the `(0,1)`-part of `θ`.
  have hθ₀ : w.Represents fun x ↦
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ) F) (θ x) := by
    intro i
    have h' := chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
    rwa [zeroOnePartSobolevL_coe (⟨w, hw⟩ : zeroOneSobolevSections A volume p k)] at h'
  refine mem_zeroOneSobolevSections_of_isZeroOneForm
    (SobolevSection.Represents.torusOneFormCoverL hθ₀) fun x ↦ ?_
  -- The complex structures of `ℂ ⧸ Λ'` and `ℂ ⧸ Λ` are both multiplication by `i`.
  exact isZeroOneForm_ofComplexManifold_iff.2 (isZeroOneForm_ofComplexManifold_iff.1
    (isZeroOneForm_zeroOnePart (x := AddSubgroup.quotientMapOfLE h x) (V := Trivial (ℂ ⧸ Λ) F)
      (θ (AddSubgroup.quotientMapOfLE h x))))

omit [FiniteDimensional ℂ F] in
/-- The `(0,1)`-parts of a one-form at a point of `ℂ ⧸ Λ'` and at its image in `ℂ ⧸ Λ` agree:
both complex structures are multiplication by `i`. -/
private theorem zeroOnePart_quotientMapOfLE (x : ℂ ⧸ Λ') (η : ℂ →L[ℝ] F) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ') F) η =
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := AddSubgroup.quotientMapOfLE h x)
        (V := Trivial (ℂ ⧸ Λ) F) η := by
  refine ContinuousLinearMap.ext fun v : ℂ ↦ ?_
  have h₁ := zeroOnePart_apply (j := ofComplexManifold ℂ (ℂ ⧸ Λ')) (V := Trivial (ℂ ⧸ Λ') F)
    (x := x) η v
  have h₂ := zeroOnePart_apply (j := ofComplexManifold ℂ (ℂ ⧸ Λ)) (V := Trivial (ℂ ⧸ Λ) F)
    (x := AddSubgroup.quotientMapOfLE h x) η v
  rw [ofComplexManifold_apply] at h₁ h₂
  exact h₁.trans h₂.symm

/-- **The pullback commutes with the `(0,1)`-projections** (`TauCeti.zeroOnePartSobolevL`) of the
two tori, whose complex structures are both multiplication by `i`. -/
theorem torusOneFormCoverL_zeroOnePartSobolevL (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormCoverL h A A' p k (zeroOnePartSobolevL A volume p k w) =
      (zeroOnePartSobolevL A' volume p k (torusOneFormCoverL h A A' p k w) :
        SobolevSection A'.tangentHom volume p k) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  have h₁ := SobolevSection.Represents.torusOneFormCoverL (h := h) (A' := A')
    (θ := fun x ↦ (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ) F) (θ x))
    fun i ↦ chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
  have h₂ : (zeroOnePartSobolevL A' volume p k (torusOneFormCoverL h A A' p k w) :
      SobolevSection A'.tangentHom volume p k).Represents fun x ↦
        (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ') F)
          (θ (AddSubgroup.quotientMapOfLE h x)) := fun i ↦
    chartValueL_zeroOnePartSobolevL_ae_coord (SobolevSection.Represents.torusOneFormCoverL hθ i)
  have hpt : (fun x ↦ (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x)
      (V := Trivial (ℂ ⧸ Λ') F) (θ (AddSubgroup.quotientMapOfLE h x))) = fun x ↦
        (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := AddSubgroup.quotientMapOfLE h x)
          (V := Trivial (ℂ ⧸ Λ) F) (θ (AddSubgroup.quotientMapOfLE h x)) :=
    funext fun x ↦ zeroOnePart_quotientMapOfLE x _
  rw [hpt] at h₂
  exact SobolevSection.eq_of_ae_eq_coord h₁ h₂

variable (h A A' p k) in
/-- **Pullback of Sobolev `(0,1)`-forms along a cover of tori.** The pullback
`θ ↦ (x ↦ θ (π x))` along `π : ℂ ⧸ Λ' → ℂ ⧸ Λ` as a continuous linear map
`W^{k,p}(ℂ ⧸ Λ, Λ^{0,1} ⊗ F) → W^{k,p}(ℂ ⧸ Λ', Λ^{0,1} ⊗ F)`: the restriction of
`TauCeti.torusOneFormCoverL` (`TauCeti.torusOneFormCoverL_mem_zeroOneSobolevSections`). -/
def torusZeroOneCoverL :
    zeroOneSobolevSections A volume p k →L[ℝ] zeroOneSobolevSections A' volume p k :=
  ((torusOneFormCoverL h A A' p k).comp (zeroOneSobolevSections A volume p k).subtypeL).codRestrict
    _ fun w ↦ torusOneFormCoverL_mem_zeroOneSobolevSections w.property

@[simp]
theorem coe_torusZeroOneCoverL (w : zeroOneSobolevSections A volume p k) :
    (torusZeroOneCoverL h A A' p k w : SobolevSection A'.tangentHom volume p k) =
      torusOneFormCoverL h A A' p k w :=
  (rfl)

variable (h A A' p k) in
/-- **The pullback of `(0,1)`-forms is injective.** -/
theorem torusZeroOneCoverL_injective : Function.Injective (torusZeroOneCoverL h A A' p k) :=
  fun w₁ w₂ h' ↦ Subtype.ext (torusOneFormCoverL_injective h A A' p k (by
    rw [← coe_torusZeroOneCoverL, ← coe_torusZeroOneCoverL, h']))

/-- **Pulled-back `(0,1)`-forms are invariant under the deck translations.** -/
theorem torusZeroOneTranslateL_torusZeroOneCoverL (g : Λ)
    (w : zeroOneSobolevSections A volume p k) :
    torusZeroOneTranslateL A' p k ((g : ℂ) : ℂ ⧸ Λ') (torusZeroOneCoverL h A A' p k w) =
      torusZeroOneCoverL h A A' p k w :=
  Subtype.ext (by
    rw [coe_torusZeroOneTranslateL, coe_torusZeroOneCoverL]
    exact torusOneFormTranslateL_torusOneFormCoverL g (w : SobolevSection A.tangentHom volume p k))

/-- **The pulled-back `(0,1)`-forms are the deck-invariant `(0,1)`-forms.** A Sobolev
`(0,1)`-form on `ℂ ⧸ Λ'` is the pullback of a Sobolev `(0,1)`-form on `ℂ ⧸ Λ` exactly when
translation by the class of every element of `Λ` (`TauCeti.torusZeroOneTranslateL`) fixes it. -/
theorem mem_range_torusZeroOneCoverL_iff {w : zeroOneSobolevSections A' volume p k} :
    w ∈ LinearMap.range (torusZeroOneCoverL h A A' p k :
      zeroOneSobolevSections A volume p k →ₗ[ℝ] zeroOneSobolevSections A' volume p k) ↔
      ∀ g : Λ, torusZeroOneTranslateL A' p k ((g : ℂ) : ℂ ⧸ Λ') w = w := by
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨v, rfl⟩ g
    exact torusZeroOneTranslateL_torusZeroOneCoverL g v
  obtain ⟨v, hv⟩ := exists_torusOneFormCoverL_eq_of_forall_torusOneFormTranslateL_eq (h := h)
    (A := A) fun g ↦ (coe_torusZeroOneTranslateL _ w).symm.trans (congrArg Subtype.val (hw g))
  -- The one-form `v` is a `(0,1)`-form: its `(0,1)`-part has the same pullback, the
  -- `(0,1)`-part of the `(0,1)`-form `w`, and the pullback is injective.
  have hv₀ : v ∈ zeroOneSobolevSections A volume p k := by
    refine coe_zeroOnePartSobolevL_eq_self_iff.1 (torusOneFormCoverL_injective h A A' p k ?_)
    rw [torusOneFormCoverL_zeroOnePartSobolevL, hv, zeroOnePartSobolevL_coe]
  refine ⟨⟨v, hv₀⟩, Subtype.ext ?_⟩
  rw [ContinuousLinearMap.coe_coe, coe_torusZeroOneCoverL]
  exact hv

/-- **On a double cover, the pulled-back `(0,1)`-forms are the `1`-eigenspace of the deck
involution.** If every element of `Λ` lies in `Λ'` or in `g₀ + Λ'`, a Sobolev `(0,1)`-form on
`ℂ ⧸ Λ'` is a pullback from `ℂ ⧸ Λ` exactly when translation by the class of `g₀` fixes it. -/
theorem range_torusZeroOneCoverL_eq_eigenspace {g₀ : ℂ} (hg₀Λ : g₀ ∈ Λ)
    (hg₀ : ∀ g ∈ Λ, g ∈ Λ' ∨ g - g₀ ∈ Λ') :
    LinearMap.range (torusZeroOneCoverL h A A' p k :
      zeroOneSobolevSections A volume p k →ₗ[ℝ] zeroOneSobolevSections A' volume p k) =
      Module.End.eigenspace (torusZeroOneTranslateL A' p k (g₀ : ℂ ⧸ Λ') :
        Module.End ℝ (zeroOneSobolevSections A' volume p k)) 1 := by
  ext w
  rw [mem_range_torusZeroOneCoverL_iff, Module.End.mem_eigenspace_iff, one_smul]
  refine ⟨fun hw ↦ hw ⟨g₀, hg₀Λ⟩, fun hw g ↦ ?_⟩
  rcases hg₀ g g.property with hg | hg
  · rw [(QuotientAddGroup.eq_zero_iff (g : ℂ)).2 hg, torusZeroOneTranslateL_zero,
      ContinuousLinearMap.id_apply]
  · rw [show ((g : ℂ) : ℂ ⧸ Λ') = (g₀ : ℂ ⧸ Λ') from QuotientAddGroup.eq_iff_sub_mem.2 hg]
    exact hw

/-- **The pullback of `(0,1)`-forms is complex linear**: it commutes with multiplication by `i`
(`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusZeroOneCoverL_almostComplexStructure (w : zeroOneSobolevSections A volume p k) :
    torusZeroOneCoverL h A A' p k (zeroOneSobolevSections.almostComplexStructure A volume p k w) =
      zeroOneSobolevSections.almostComplexStructure A' volume p k
        (torusZeroOneCoverL h A A' p k w) := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom volume p k)
  rw [zeroOneSobolevSections.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  have h₁ := SobolevSection.Represents.torusOneFormCoverL (h := h) (A' := A')
    fun i ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i)
  simp only [Pi.smul_apply] at h₁
  have h₂ : ((zeroOneSobolevSections.complexStructureL A' volume p k
      (torusZeroOneCoverL h A A' p k w) : SobolevSection A'.tangentHom volume p k)).Represents
        (Complex.I • fun x ↦ θ (AddSubgroup.quotientMapOfLE h x)) := fun i ↦
    zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord
      (SobolevSection.Represents.torusOneFormCoverL hθ i)
  rw [Pi.smul_def] at h₂
  refine Subtype.ext ?_
  rw [coe_torusZeroOneCoverL]
  exact SobolevSection.eq_of_ae_eq_coord h₁ h₂

end OneForm

/-! ### The pullback of the realization of the normal operator -/

section Operator

/-- **The normal operator commutes with the covering map.** If `ν' = ν ∘ π` and `μ' = μ ∘ π` for
the projection `π : ℂ ⧸ Λ' → ℂ ⧸ Λ`, then `D' (σ ∘ π) = (D σ) ∘ π` for every function `σ` on
`ℂ ⧸ Λ`, where `D = ∂bar + ν + μ conj` on `ℂ ⧸ Λ` and `D'` is the operator with coefficients `ν'`,
`μ'` on `ℂ ⧸ Λ'`: both lift to the same operator on `ℂ`. -/
theorem torusCauchyRiemannOperator_comp_quotientMapOfLE {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
    (hν' : ∀ x, ν' x = ν (AddSubgroup.quotientMapOfLE h x))
    (hμ' : ∀ x, μ' x = μ (AddSubgroup.quotientMapOfLE h x)) (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ') :
    torusCauchyRiemannOperator Λ' ν' μ' (fun y ↦ σ (AddSubgroup.quotientMapOfLE h y)) x =
      torusCauchyRiemannOperator Λ ν μ σ (AddSubgroup.quotientMapOfLE h x) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine (torusCauchyRiemannOperator_quotientMk_apply (ν := ν') (μ := μ') _ z v).trans
    (Eq.trans ?_ (torusCauchyRiemannOperator_quotientMk_apply (ν := ν) (μ := μ) σ z v).symm)
  simp only [hν', hμ', AddSubgroup.quotientMapOfLE_apply_mk]

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}
  {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
  (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

/-- The pullback `x ↦ σ (π x)` of a `C¹` section of the trivial line over `ℂ ⧸ Λ` along
`π : ℂ ⧸ Λ' → ℂ ⧸ Λ`. -/
private def coverSection (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ') ℂ⟯ :=
  ⟨fun x ↦ σ (AddSubgroup.quotientMapOfLE h x), Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
    (Trivial.contMDiff_mk_iff.1 σ.contMDiff).2.comp
      ((AddSubgroup.isLocalDiffeomorph_quotientMapOfLE (I := 𝓘(ℝ, ℂ)) (n := ∞) Λ' h).contMDiff.of_le
        (by exact_mod_cast le_top))⟩⟩

@[simp]
private theorem coverSection_apply
    (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) (x : ℂ ⧸ Λ') :
    coverSection h σ x = σ (AddSubgroup.quotientMapOfLE h x) :=
  (rfl)

include hν hμ in
/-- **The covering map intertwines the realizations of the normal operator and of its
pullback.** If `ν' = ν ∘ π` and `μ' = μ ∘ π` for the projection `π : ℂ ⧸ Λ' → ℂ ⧸ Λ`, then for
`1 ≤ p < ∞` the realizations `W^{1,p} → Lᵖ` (`TauCeti.torusCauchyRiemannSobolevL`) of
`∂bar + ν' + μ' conj` on `ℂ ⧸ Λ'` and of `∂bar + ν + μ conj` on `ℂ ⧸ Λ` intertwine the pullbacks
along `π` of sections (`TauCeti.SobolevSection.compLocalDiffeomorphL`) and of `(0,1)`-forms
(`TauCeti.torusZeroOneCoverL`). -/
theorem torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL
    (hν' : ∀ x, ν' x = ν (AddSubgroup.quotientMapOfLE h x))
    (hμ' : ∀ x, μ' x = μ (AddSubgroup.quotientMapOfLE h x)) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A' hν's hμ's p).comp
        (SobolevSection.compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE h)
          (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' h)
          (AddSubgroup.quotientMapOfLE_surjective h) volume p 1) =
      (torusZeroOneCoverL h A A' p 0).comp (torusCauchyRiemannSobolevL A hν hμ p) := by
  -- Both sides are continuous, so it suffices to compare them on the dense `C¹` sections.
  refine ContinuousLinearMap.ext fun w ↦ congrFun (Continuous.ext_on
    (SobolevSection.denseRange_ofContMDiffSection A volume p 1 hp)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_) w
  rintro _ ⟨σ, rfl⟩
  -- The pullback of the Sobolev section of `σ` is the Sobolev section of its pullback.
  have hC : SobolevSection.compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE h)
      (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' h)
      (AddSubgroup.quotientMapOfLE_surjective h)
      volume p 1 (SobolevSection.ofContMDiffSection A volume p 1 σ) =
        SobolevSection.ofContMDiffSection A' volume p 1 (coverSection h σ) :=
    (SobolevSection.compLocalDiffeomorphL_apply_eq_iff
      (SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 σ)).2
      (SobolevSection.chartValueL_ofContMDiffSection_ae A' volume p 1 (coverSection h σ))
  have hDσ' := represents_torusCauchyRiemannSobolevL_ofContMDiffSection A' hν's hμ's p
    (coverSection h σ)
  have hπ : torusCauchyRiemannOperator Λ' ν' μ' (coverSection h σ) =
      fun x ↦ torusCauchyRiemannOperator Λ ν μ σ (AddSubgroup.quotientMapOfLE h x) :=
    funext (torusCauchyRiemannOperator_comp_quotientMapOfLE h hν' hμ' σ)
  rw [hπ] at hDσ'
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
  rw [hC]
  refine Subtype.ext ?_
  rw [coe_torusZeroOneCoverL]
  exact SobolevSection.eq_of_ae_eq_coord hDσ'
    (SobolevSection.Represents.torusOneFormCoverL
      (represents_torusCauchyRiemannSobolevL_ofContMDiffSection A hν hμ p σ))

end Operator

end TauCeti
