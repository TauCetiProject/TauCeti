/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ContinuousLinearMapEquivFinTwo
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Sobolev one-forms on tori and precomposition with local diffeomorphisms

Let `Λ` and `Λ'` be discrete subgroups of `ℂ` and `f : ℂ ⧸ Λ' → ℂ ⧸ Λ` a smooth surjective local
diffeomorphism, such as a translation of a torus (`Λ' = Λ`, `Diffeomorph.constVAdd`) or the
projection of a cover (`Λ' ≤ Λ`, `AddSubgroup.quotientMapOfLE`). This file lets `f` act, by
precomposition, on the Sobolev one-forms and `(0,1)`-forms of the two tori. Its action on the
realizations of normal Cauchy–Riemann operators is in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.LocalDiffeomorph`.

**One-forms.** The tangent bundles of the two tori are canonically trivial, with fibre `ℂ`. On the
Sobolev one-forms `W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F)` with values in a finite-dimensional complex vector
space `F`, precomposition `θ ↦ (x ↦ θ (f x))`, with both one-forms read on `ℂ`, is
`TauCeti.torusOneFormCompL`: if `θ` represents `w`, then `x ↦ θ (f x)` represents its image
(`TauCeti.SobolevSection.Represents.torusOneFormCompL`). When the derivative of `f` is the identity
of `ℂ`, as for translations and covers, this is the pullback of one-forms along `f`. It is built by
reading one-forms as sections of a trivial bundle (`TauCeti.torusOneFormSobolevEquiv`), through
the identification of `T_x^*C ⊗ F` with the model fibre `ℂ →L[ℝ] F`, which is a smooth bundle
isomorphism on `ℂ ⧸ Λ` (`AddSubgroup.contMDiffAt_oneForm_quotient_iff`), and pulling these
sections back along `f` (`TauCeti.SobolevSection.compLocalDiffeomorphL`); so it is injective
(`TauCeti.torusOneFormCompL_injective`), precompositions compose
(`TauCeti.torusOneFormCompL_comp_torusOneFormCompL`), and precomposition with the identity is the
identity (`TauCeti.torusOneFormCompL_eq_id`).

**`(0,1)`-forms.** The complex structures of both tori are multiplication by `i` at every point, so
precomposition commutes with the `(0,1)`-projections
(`TauCeti.torusOneFormCompL_zeroOnePartSobolevL`) and restricts to the Sobolev `(0,1)`-forms
(`TauCeti.torusZeroOneCompL`), where it is complex linear
(`TauCeti.torusZeroOneCompL_almostComplexStructure`). The composition and identity laws restrict
to `(0,1)`-forms (`TauCeti.torusZeroOneCompL_comp_torusZeroOneCompL`,
`TauCeti.torusZeroOneCompL_eq_id`), and precomposing with `f` and then with a right inverse of `f`
is the identity (`TauCeti.torusZeroOneCompL_comp_torusZeroOneCompL_eq_id`). So for a
diffeomorphism `f` it is an isomorphism (`TauCeti.torusZeroOneCompEquiv`) with inverse the
precomposition with `f⁻¹`.

## Main definitions

* `TauCeti.torusOneFormSobolevEquiv`: Sobolev one-forms as Sobolev sections of a trivial bundle.
* `TauCeti.torusOneFormCompL`: precomposition of Sobolev one-forms with `f`.
* `TauCeti.torusZeroOneCompL`: its restriction to Sobolev `(0,1)`-forms.
* `TauCeti.torusZeroOneCompEquiv`: for a diffeomorphism `f`, the precomposition of `(0,1)`-forms
  as an isomorphism.

## Main results

* `TauCeti.SobolevSection.Represents.torusOneFormCompL`: precomposition on representatives.
* `TauCeti.torusOneFormCompL_injective`, `TauCeti.torusZeroOneCompL_injective`: precomposition is
  injective.
* `TauCeti.torusZeroOneCompL_almostComplexStructure`: precomposition of `(0,1)`-forms is complex
  linear.
* `TauCeti.torusOneFormCompL_comp_torusOneFormCompL`, `TauCeti.torusOneFormCompL_eq_id`:
  precompositions of one-forms compose, and precomposition with the identity is the identity.
* `TauCeti.torusZeroOneCompL_comp_torusZeroOneCompL`, `TauCeti.torusZeroOneCompL_eq_id`: the same
  for `(0,1)`-forms.
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ']

/-! ### One-forms as sections of a trivial bundle -/

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (Λ F) in
/-- The fibre at `x` of `F`-valued one-forms on `ℂ ⧸ Λ`, identified with the fibre `Fin 2 → F` of
a trivial bundle. The tangent space at `x` is `ℂ` and the fibres of the trivial bundles are `F` and
`Fin 2 → F` by definition, so this is `Complex.continuousLinearMapEquivFinTwo F` at every point. -/
private def torusOneFormEquiv (x : ℂ ⧸ Λ) :
    (TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) F x) ≃L[ℝ] Trivial (ℂ ⧸ Λ) (Fin 2 → F) x :=
  Complex.continuousLinearMapEquivFinTwo F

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
    (Complex.continuousLinearMapEquivFinTwo F : (ℂ →L[ℝ] F) →L[ℝ] (Fin 2 → F))).contMDiff
  -- The fibres are the model fibres by definition, so `torusOneFormEquiv Λ F x` is
  -- `Complex.continuousLinearMapEquivFinTwo F` read on them.
  exact hL.contMDiffAt.comp x (AddSubgroup.contMDiffAt_oneForm_quotient_iff.1 (hs x))

omit [FiniteDimensional ℂ F] in
/-- `torusOneFormEquiv` reads a one-form by its values at the basis `1`, `i` of `ℂ`. -/
private theorem torusOneFormEquiv_apply (x : ℂ ⧸ Λ) (θ : ℂ →L[ℝ] F) :
    torusOneFormEquiv Λ F x θ = ![θ 1, θ Complex.I] :=
  Complex.continuousLinearMapEquivFinTwo_apply θ

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Sobolev one-forms on `ℂ ⧸ Λ` as Sobolev sections of a trivial bundle.** The isomorphism
`W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F) ≃ W^{k,p}(ℂ ⧸ Λ, Fin 2 → F)` reading a one-form `θ` through its values
`θ x 1` and `θ x i` at the basis `1`, `i` of every tangent space
(`Complex.continuousLinearMapEquivFinTwo`;
`TauCeti.SobolevSection.Represents.torusOneFormSobolevEquiv`), built by
`TauCeti.SobolevSection.bundleEquivL`. Precomposition with a local diffeomorphism of tori acts on
one-forms through it (`TauCeti.torusOneFormCompL`); this is the pullback of one-forms only for maps
whose derivative is the identity of `ℂ`, such as translations and covers `ℂ ⧸ Λ' → ℂ ⧸ Λ`. -/
def torusOneFormSobolevEquiv : SobolevSection A.tangentHom volume p k ≃L[ℝ]
    SobolevSection (A.tangentHom.ofBaseSet
      (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F))) volume p k :=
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

end OneForm

/-! ### Precomposing one-forms with a local diffeomorphism -/

section Comp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') F (Trivial (ℂ ⧸ Λ') F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)
  (f : ℂ ⧸ Λ' → ℂ ⧸ Λ) (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (hfs : Function.Surjective f)

/-- **Precomposition of Sobolev one-forms with a local diffeomorphism of tori.** For a smooth
surjective local diffeomorphism `f : ℂ ⧸ Λ' → ℂ ⧸ Λ`, the continuous linear map
`W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F) → W^{k,p}(ℂ ⧸ Λ', T^*C' ⊗ F)` sending a one-form `θ` to
`x ↦ θ (f x)`, with both one-forms read on the tangent space `ℂ`
(`TauCeti.SobolevSection.Represents.torusOneFormCompL`). When the derivative of `f` is the
identity of `ℂ`, as for translations and for the covers `ℂ ⧸ Λ' → ℂ ⧸ Λ`, this is the pullback of
one-forms along `f`. -/
def torusOneFormCompL :
    SobolevSection A.tangentHom volume p k →L[ℝ] SobolevSection A'.tangentHom volume p k :=
  (torusOneFormSobolevEquiv A' p k).symm.toContinuousLinearMap.comp
    ((SobolevSection.compLocalDiffeomorphL _ _ f hf hfs volume p k).comp
      (torusOneFormSobolevEquiv A p k).toContinuousLinearMap)

variable {A A' p k}

/-- **Precomposition of one-forms, read as sections of a trivial bundle**
(`TauCeti.torusOneFormSobolevEquiv`), is the pullback along `f`
(`TauCeti.SobolevSection.compLocalDiffeomorphL`). -/
theorem torusOneFormSobolevEquiv_torusOneFormCompL (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormSobolevEquiv A' p k (torusOneFormCompL A A' p k f hf hfs w) =
      SobolevSection.compLocalDiffeomorphL _ _ f hf hfs volume p k
        (torusOneFormSobolevEquiv A p k w) := by
  simp only [torusOneFormCompL, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

variable {f hf hfs}

/-- **Precomposition of a representative.** If the one-form `θ` represents `w`, then
`x ↦ θ (f x)` represents the precomposition of `w` with `f`. -/
theorem SobolevSection.Represents.torusOneFormCompL {w : SobolevSection A.tangentHom volume p k}
    {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (torusOneFormCompL A A' p k f hf hfs w).Represents fun x ↦ θ (f x) :=
  (Represents.compLocalDiffeomorphL (A := A'.tangentHom.ofBaseSet
    (A'.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F))) (hf := hf) (hfs := hfs)
    hθ.torusOneFormSobolevEquiv).torusOneFormSobolevEquiv_symm

/-- The precomposition of `w` with `f` is the Sobolev one-form represented by `x ↦ θ (f x)`, for
any one-form `θ` representing `w`. -/
theorem torusOneFormCompL_apply_eq_iff {w : SobolevSection A.tangentHom volume p k}
    {w' : SobolevSection A'.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F}
    (hθ : w.Represents θ) :
    torusOneFormCompL A A' p k f hf hfs w = w' ↔ w'.Represents fun x ↦ θ (f x) :=
  ⟨fun h' ↦ h' ▸ hθ.torusOneFormCompL,
    fun h' ↦ SobolevSection.eq_of_ae_eq_coord hθ.torusOneFormCompL h'⟩

variable (A A' p k f hf hfs) in
/-- **Precomposition of one-forms is injective**: a one-form on `ℂ ⧸ Λ` whose precomposition with
`f` vanishes almost everywhere vanishes almost everywhere. -/
theorem torusOneFormCompL_injective : Function.Injective (torusOneFormCompL A A' p k f hf hfs) :=
  (torusOneFormSobolevEquiv A' p k).symm.injective.comp
    (SobolevSection.compLocalDiffeomorphL_injective.comp
      (torusOneFormSobolevEquiv A p k).injective)

variable {Λ'' : AddSubgroup ℂ} [DiscreteTopology Λ'']
  {A'' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ'') F (Trivial (ℂ ⧸ Λ'') F)}

/-- **Precompositions of one-forms compose**: precomposing with `f` and then with `g` is
precomposing with `h`, for `h = f ∘ g`. -/
theorem torusOneFormCompL_comp_torusOneFormCompL {g : ℂ ⧸ Λ'' → ℂ ⧸ Λ'}
    (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) (hgs : Function.Surjective g)
    {h : ℂ ⧸ Λ'' → ℂ ⧸ Λ} (hh : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h)
    (hhs : Function.Surjective h) (hfg : ∀ x, f (g x) = h x) :
    (torusOneFormCompL A' A'' p k g hg hgs).comp (torusOneFormCompL A A' p k f hf hfs) =
      torusOneFormCompL A A'' p k h hh hhs := by
  obtain rfl : f ∘ g = h := funext hfg
  ext1 w
  apply (torusOneFormSobolevEquiv A'' p k).injective
  rw [ContinuousLinearMap.comp_apply, torusOneFormSobolevEquiv_torusOneFormCompL,
    torusOneFormSobolevEquiv_torusOneFormCompL, torusOneFormSobolevEquiv_torusOneFormCompL,
    ← ContinuousLinearMap.comp_apply, SobolevSection.compLocalDiffeomorphL_comp]

/-- **Precomposition of one-forms with a map fixing every point is the identity.** -/
theorem torusOneFormCompL_eq_id {g : ℂ ⧸ Λ → ℂ ⧸ Λ} (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (hgs : Function.Surjective g) (hg_id : ∀ x, g x = x) :
    torusOneFormCompL A A p k g hg hgs = ContinuousLinearMap.id ℝ _ := by
  obtain rfl : g = id := funext hg_id
  ext1 w
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  exact SobolevSection.eq_of_ae_eq_coord (hθ.torusOneFormCompL (A' := A) (hf := hg) (hfs := hgs))
    hθ

/-! ### Precomposing `(0,1)`-forms with a local diffeomorphism -/

/-- The `(0,1)`-projection of a one-form represented by `θ` is represented by the complex
antilinear part of `θ`. -/
private theorem represents_zeroOnePartSobolevL {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
    {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)}
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (zeroOnePartSobolevL A volume p k w : SobolevSection A.tangentHom volume p k).Represents
      fun x ↦ ContinuousLinearMap.complexAntilinearPartL (θ x) := fun i ↦ by
  have hi := chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
  rwa [funext fun x ↦ zeroOnePart_ofComplexManifold (M := ℂ ⧸ Λ) (x := x) (θ x)] at hi

/-- **Precomposition commutes with the `(0,1)`-projections** (`TauCeti.zeroOnePartSobolevL`) of the
two tori, whose complex structures are both multiplication by `i`. -/
theorem torusOneFormCompL_zeroOnePartSobolevL (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormCompL A A' p k f hf hfs (zeroOnePartSobolevL A volume p k w) =
      (zeroOnePartSobolevL A' volume p k (torusOneFormCompL A A' p k f hf hfs w) :
        SobolevSection A'.tangentHom volume p k) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  exact SobolevSection.eq_of_ae_eq_coord (represents_zeroOnePartSobolevL hθ).torusOneFormCompL
    (represents_zeroOnePartSobolevL hθ.torusOneFormCompL)

/-- **Precomposition preserves `(0,1)`-forms**: it commutes with the `(0,1)`-projections, which
fix exactly the `(0,1)`-forms. -/
theorem torusOneFormCompL_mem_zeroOneSobolevSections {w : SobolevSection A.tangentHom volume p k}
    (hw : w ∈ zeroOneSobolevSections A volume p k) :
    torusOneFormCompL A A' p k f hf hfs w ∈ zeroOneSobolevSections A' volume p k :=
  coe_zeroOnePartSobolevL_eq_self_iff.1 (by
    rw [← torusOneFormCompL_zeroOnePartSobolevL, coe_zeroOnePartSobolevL_eq_self_iff.2 hw])

variable (A A' p k f hf hfs) in
/-- **Precomposition of Sobolev `(0,1)`-forms with a local diffeomorphism of tori.** The map
`θ ↦ (x ↦ θ (f x))` as a continuous linear map
`W^{k,p}(ℂ ⧸ Λ, Λ^{0,1} ⊗ F) → W^{k,p}(ℂ ⧸ Λ', Λ^{0,1} ⊗ F)`: the restriction of
`TauCeti.torusOneFormCompL` (`TauCeti.torusOneFormCompL_mem_zeroOneSobolevSections`). -/
def torusZeroOneCompL :
    zeroOneSobolevSections A volume p k →L[ℝ] zeroOneSobolevSections A' volume p k :=
  ((torusOneFormCompL A A' p k f hf hfs).comp
    (zeroOneSobolevSections A volume p k).subtypeL).codRestrict
    _ fun w ↦ torusOneFormCompL_mem_zeroOneSobolevSections w.property

@[simp]
theorem coe_torusZeroOneCompL (w : zeroOneSobolevSections A volume p k) :
    (torusZeroOneCompL A A' p k f hf hfs w : SobolevSection A'.tangentHom volume p k) =
      torusOneFormCompL A A' p k f hf hfs w :=
  (rfl)

variable (A A' p k f hf hfs) in
/-- **Precomposition of `(0,1)`-forms is injective.** -/
theorem torusZeroOneCompL_injective : Function.Injective (torusZeroOneCompL A A' p k f hf hfs) :=
  fun w₁ w₂ h' ↦ Subtype.ext (torusOneFormCompL_injective A A' p k f hf hfs (by
    rw [← coe_torusZeroOneCompL, ← coe_torusZeroOneCompL, h']))

/-- **Precomposition of `(0,1)`-forms is complex linear**: it commutes with multiplication by `i`
(`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusZeroOneCompL_almostComplexStructure (w : zeroOneSobolevSections A volume p k) :
    torusZeroOneCompL A A' p k f hf hfs
        (zeroOneSobolevSections.almostComplexStructure A volume p k w) =
      zeroOneSobolevSections.almostComplexStructure A' volume p k
        (torusZeroOneCompL A A' p k f hf hfs w) := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom volume p k)
  rw [zeroOneSobolevSections.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  have h₁ := SobolevSection.Represents.torusOneFormCompL (A' := A') (hf := hf) (hfs := hfs)
    fun i ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i)
  simp only [Pi.smul_apply] at h₁
  have h₂ : ((zeroOneSobolevSections.complexStructureL A' volume p k
      (torusZeroOneCompL A A' p k f hf hfs w) : SobolevSection A'.tangentHom volume p k)).Represents
        (Complex.I • fun x ↦ θ (f x)) := fun i ↦
    zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord
      (SobolevSection.Represents.torusOneFormCompL hθ i)
  rw [Pi.smul_def] at h₂
  refine Subtype.ext ?_
  rw [coe_torusZeroOneCompL]
  exact SobolevSection.eq_of_ae_eq_coord h₁ h₂

/-- **Precompositions of `(0,1)`-forms compose**: precomposing with `f` and then with `g` is
precomposing with `h`, for `h = f ∘ g`. -/
theorem torusZeroOneCompL_comp_torusZeroOneCompL {g : ℂ ⧸ Λ'' → ℂ ⧸ Λ'}
    (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) (hgs : Function.Surjective g)
    {h : ℂ ⧸ Λ'' → ℂ ⧸ Λ} (hh : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h)
    (hhs : Function.Surjective h) (hfg : ∀ x, f (g x) = h x) :
    (torusZeroOneCompL A' A'' p k g hg hgs).comp (torusZeroOneCompL A A' p k f hf hfs) =
      torusZeroOneCompL A A'' p k h hh hhs := by
  ext1 w
  refine Subtype.ext ?_
  rw [ContinuousLinearMap.comp_apply, coe_torusZeroOneCompL, coe_torusZeroOneCompL,
    coe_torusZeroOneCompL, ← ContinuousLinearMap.comp_apply,
    torusOneFormCompL_comp_torusOneFormCompL hg hgs hh hhs hfg]

/-- **Precomposition of `(0,1)`-forms with a map fixing every point is the identity.** -/
theorem torusZeroOneCompL_eq_id {g : ℂ ⧸ Λ → ℂ ⧸ Λ} (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (hgs : Function.Surjective g) (hg_id : ∀ x, g x = x) :
    torusZeroOneCompL A A p k g hg hgs = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  refine Subtype.ext ?_
  rw [coe_torusZeroOneCompL, torusOneFormCompL_eq_id hg hgs hg_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

/-- **Precomposing `(0,1)`-forms with `f` and then with a right inverse `g` of `f` is the
identity.** -/
theorem torusZeroOneCompL_comp_torusZeroOneCompL_eq_id {g : ℂ ⧸ Λ → ℂ ⧸ Λ'}
    (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) (hgs : Function.Surjective g)
    (hfg : ∀ x, f (g x) = x) :
    (torusZeroOneCompL A' A p k g hg hgs).comp (torusZeroOneCompL A A' p k f hf hfs) =
      ContinuousLinearMap.id ℝ _ := by
  rw [torusZeroOneCompL_comp_torusZeroOneCompL hg hgs (Diffeomorph.refl _ _ _).isLocalDiffeomorph
      (Diffeomorph.refl _ _ _).surjective hfg,
    torusZeroOneCompL_eq_id (g := Diffeomorph.refl _ _ _) _ _ fun _ ↦ by simp]

end Comp

/-! ### Precomposing `(0,1)`-forms with a diffeomorphism -/

section Diffeomorph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') F (Trivial (ℂ ⧸ Λ') F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Precomposition of Sobolev `(0,1)`-forms with a diffeomorphism of tori** as an isomorphism
`W^{k,p}(ℂ ⧸ Λ, Λ^{0,1} ⊗ F) ≃ W^{k,p}(ℂ ⧸ Λ', Λ^{0,1} ⊗ F)`, `θ ↦ (x ↦ θ (f x))`
(`TauCeti.torusZeroOneCompL`), with inverse the precomposition with `f⁻¹`. -/
def torusZeroOneCompEquiv (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ)) :
    zeroOneSobolevSections A volume p k ≃L[ℝ] zeroOneSobolevSections A' volume p k :=
  .ofContinuousLinearMap (torusZeroOneCompL A A' p k f f.isLocalDiffeomorph f.surjective)
    (torusZeroOneCompL A' A p k f.symm f.symm.isLocalDiffeomorph f.symm.surjective)
    (torusZeroOneCompL_comp_torusZeroOneCompL_eq_id _ _ f.symm_apply_apply)
    (torusZeroOneCompL_comp_torusZeroOneCompL_eq_id _ _ f.apply_symm_apply)

@[simp]
theorem coe_torusZeroOneCompEquiv (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ)) :
    ⇑(torusZeroOneCompEquiv A A' p k f) =
      torusZeroOneCompL A A' p k f f.isLocalDiffeomorph f.surjective :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

@[simp]
theorem torusZeroOneCompEquiv_symm (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ)) :
    (torusZeroOneCompEquiv A A' p k f).symm = torusZeroOneCompEquiv A' A p k f.symm :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end Diffeomorph

end TauCeti
