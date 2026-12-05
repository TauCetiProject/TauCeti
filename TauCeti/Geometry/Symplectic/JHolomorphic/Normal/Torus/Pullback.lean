/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation
import Mathlib.Topology.Bases
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Pulling the realizations of the normal operator of a torus back to a finite cover

Let `Λ' ⊆ Λ` be discrete subgroups of `ℂ`, so that the projection `q : ℂ ⧸ Λ' → ℂ ⧸ Λ`
(`AddSubgroup.quotientMapOfLE`) is a surjective local diffeomorphism, a finite covering map when
both are lattices (`AddSubgroup.isLocalDiffeomorph_quotientMapOfLE`). In Taubes's count of
pseudoholomorphic curves a square-zero torus `C = ℂ ⧸ Λ` may occur with multiplicity, and the
determinant signs of the normal operators of its unbranched covers `C' = ℂ ⧸ Λ'` enter its local
weight. The normal operator of `C'` is that of `C` with pulled-back coefficients. This file pulls
the two spaces between which the normal operator `D = ∂bar + ν + μ conj` is realized
(`TauCeti.torusCauchyRiemannSobolevL`) back along `q`, and shows that the pullbacks intertwine the
realizations on `C` and on `C'`.

**Sections.** Pulling back Sobolev sections of the trivial line, `σ ↦ σ ∘ q`, is
`TauCeti.SobolevSection.compLocalDiffeomorphL`. It is injective and complex linear
(`TauCeti.SobolevSection.compLocalDiffeomorphL_almostComplexStructure`), and its range is the
space of sections invariant under the deck translations `x ↦ g + x`, `g ∈ Λ`
(`TauCeti.SobolevSection.mem_range_compLocalDiffeomorphL_quotientMapOfLE_iff`).

**One-forms.** The tangent bundles of both tori are canonically trivial and the derivative of `q`
is the identity in these trivializations, so a one-form `θ` on `C` pulls back to `θ ∘ q`
(`TauCeti.torusOneFormPullbackL`, `TauCeti.SobolevSection.Represents.torusOneFormPullbackL`). The
pullback commutes with taking `(0,1)`-parts (`TauCeti.torusOneFormPullbackL_zeroOnePartSobolevL`),
since the complex structures of both tori are multiplication by `i`, and it is injective; so a
one-form on `C` is a `(0,1)`-form exactly when its pullback is
(`TauCeti.torusOneFormPullbackL_mem_zeroOneSobolevSections_iff`). It therefore restricts to the
Sobolev `(0,1)`-forms (`TauCeti.torusZeroOnePullbackL`), where it is injective and complex linear
(`TauCeti.torusZeroOnePullbackL_almostComplexStructure`), and its range is again the space of
`(0,1)`-forms invariant under the deck translations
(`TauCeti.mem_range_torusZeroOnePullbackL_iff`); on a double cover, the `1`-eigenspace of the deck
translation (`TauCeti.range_torusZeroOnePullbackL_eq_eigenspace`).

**The operator.** If the coefficients `ν'`, `μ'` of an operator on `C'` lift to the same functions
on `ℂ` as `ν`, `μ`, then `D' (σ ∘ q) = (D σ) ∘ q`
(`TauCeti.torusCauchyRiemannOperator_comp_quotientMapOfLE`), and for `1 ≤ p < ∞` the realizations
satisfy `D' ∘ q^* = q^* ∘ D` (`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`), by
density of `C¹` sections. On a double cover the deck translations act through one involution, and
these statements identify the restriction of `D'` to its invariant sections with `D`; this is the
input for the determinant signs of
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover`.

## Main definitions

* `TauCeti.torusOneFormPullbackL`: the pullback of Sobolev one-forms along `q`.
* `TauCeti.torusZeroOnePullbackL`: its restriction to Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.SobolevSection.mem_range_compLocalDiffeomorphL_quotientMapOfLE_iff`,
  `TauCeti.mem_range_torusZeroOnePullbackL_iff`: the pullbacks are the deck-invariant sections and
  `(0,1)`-forms.
* `TauCeti.range_torusZeroOnePullbackL_eq_eigenspace`: on a double cover, the pulled-back
  `(0,1)`-forms are the `1`-eigenspace of the deck translation.
* `TauCeti.torusZeroOnePullbackL_injective`,
  `TauCeti.torusZeroOnePullbackL_almostComplexStructure`: the pullback of `(0,1)`-forms is
  injective and complex linear.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`: the pullbacks intertwine the
  realizations of the normal operators of `C` and `C'`.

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

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] (hΛ : Λ' ≤ Λ)

/-! ### The deck translations of the covering map -/

/-- The deck translation `x ↦ g + x` of `ℂ ⧸ Λ'` by an element `g` of `Λ`. -/
private abbrev deck (g : Λ) : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ') :=
  Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ ((g : ℂ) : ℂ ⧸ Λ')

omit [DiscreteTopology Λ] in
/-- The deck translations preserve the fibres of the covering map. -/
private theorem quotientMapOfLE_deck (g : Λ) (x : ℂ ⧸ Λ') :
    AddSubgroup.quotientMapOfLE hΛ (deck g x) = AddSubgroup.quotientMapOfLE hΛ x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [Diffeomorph.constVAdd_apply, vadd_eq_add, ← QuotientAddGroup.mk_add,
    AddSubgroup.quotientMapOfLE_apply_mk, AddSubgroup.quotientMapOfLE_apply_mk,
    QuotientAddGroup.eq]
  simp

omit [DiscreteTopology Λ] in
/-- The deck translations act transitively on the fibres of the covering map. -/
private theorem exists_deck_eq {x x' : ℂ ⧸ Λ'}
    (h : AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x') :
    ∃ g : Λ, deck g x = x' := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective x'
  rw [AddSubgroup.quotientMapOfLE_apply_mk, AddSubgroup.quotientMapOfLE_apply_mk,
    QuotientAddGroup.eq] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [Diffeomorph.constVAdd_apply, vadd_eq_add, ← QuotientAddGroup.mk_add]
  congr 1
  ring

/-! ### Sections -/

namespace SobolevSection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)}
  {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') F (Trivial (ℂ ⧸ Λ') F)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **The pullbacks of sections to a cover are the deck-invariant sections.** A Sobolev section of
the trivial bundle over `ℂ ⧸ Λ'` is pulled back from `ℂ ⧸ Λ` exactly when it is invariant under the
deck translations `x ↦ g + x`, `g ∈ Λ`. -/
theorem mem_range_compLocalDiffeomorphL_quotientMapOfLE_iff {w : SobolevSection A' volume p k} :
    w ∈ LinearMap.range (compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE hΛ)
      (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ)
      (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p k :
        SobolevSection A volume p k →ₗ[ℝ] SobolevSection A' volume p k) ↔
      ∀ g : Λ, compDiffeomorphL A' A'
        (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ ((g : ℂ) : ℂ ⧸ Λ')) volume p k w = w :=
  -- A discrete subgroup of `ℂ` is countable.
  have : Countable Λ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  mem_range_compLocalDiffeomorphL_iff _ _ (quotientMapOfLE_deck hΛ) fun _ _ h ↦
    exists_deck_eq hΛ h

end SobolevSection

/-! ### One-forms -/

section OneForm

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Pullback of Sobolev one-forms to a cover.** The pullback `θ ↦ θ ∘ q` of one-forms along the
covering map `q : ℂ ⧸ Λ' → ℂ ⧸ Λ`, as a continuous linear map
`W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ ℂ) → W^{k,p}(ℂ ⧸ Λ', T^*C' ⊗ ℂ)`
(`TauCeti.SobolevSection.Represents.torusOneFormPullbackL`). The derivative of `q` is the identity
of `ℂ`, so no derivative enters. -/
def torusOneFormPullbackL :
    SobolevSection A.tangentHom volume p k →L[ℝ] SobolevSection A'.tangentHom volume p k :=
  (torusOneFormSobolevEquiv A' p k).symm.toContinuousLinearMap.comp
    ((SobolevSection.compLocalDiffeomorphL _ _ (AddSubgroup.quotientMapOfLE hΛ)
      (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ)
      (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p k).comp
      (torusOneFormSobolevEquiv A p k).toContinuousLinearMap)

variable {hΛ A A' p k}

/-- Read as sections of the trivial bundles with fibre `Fin 2 → ℂ`
(`TauCeti.torusOneFormSobolevEquiv`), the pullback of one-forms is the pullback of sections along
`q` (`TauCeti.SobolevSection.compLocalDiffeomorphL`). -/
theorem torusOneFormSobolevEquiv_torusOneFormPullbackL
    (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormSobolevEquiv A' p k (torusOneFormPullbackL hΛ A A' p k w) =
      SobolevSection.compLocalDiffeomorphL _ _ (AddSubgroup.quotientMapOfLE hΛ)
        (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ)
        (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p k
        (torusOneFormSobolevEquiv A p k w) := by
  simp [torusOneFormPullbackL]

/-- **Pullback of a representative.** If the one-form `θ` represents `w`, then `θ ∘ q` represents
the pullback of `w`. -/
theorem SobolevSection.Represents.torusOneFormPullbackL
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] ℂ} (hθ : w.Represents θ) :
    (torusOneFormPullbackL hΛ A A' p k w).Represents
      fun x ↦ θ (AddSubgroup.quotientMapOfLE hΛ x) := by
  rw [← SobolevSection.represents_torusOneFormSobolevEquiv_iff,
    torusOneFormSobolevEquiv_torusOneFormPullbackL]
  exact (SobolevSection.represents_torusOneFormSobolevEquiv_iff.2 hθ).compLocalDiffeomorphL

variable (hΛ A A' p k) in
/-- The pullback of one-forms is injective. -/
theorem torusOneFormPullbackL_injective : Function.Injective (torusOneFormPullbackL hΛ A A' p k) :=
  (torusOneFormSobolevEquiv A' p k).symm.injective.comp
    (SobolevSection.compLocalDiffeomorphL_injective.comp (torusOneFormSobolevEquiv A p k).injective)

/-- The `(0,1)`-part of a covector is the same at every point of every torus: the complex
structure is multiplication by `i` throughout. -/
private theorem zeroOnePart_eq (x : ℂ ⧸ Λ) (x' : ℂ ⧸ Λ') (θ : ℂ →L[ℝ] ℂ) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x') (V := Trivial (ℂ ⧸ Λ') ℂ) θ =
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ) ℂ) θ := by
  ext v
  refine (zeroOnePart_apply (x := x') (V := Trivial (ℂ ⧸ Λ') ℂ) θ v).trans
    (Eq.trans ?_ (zeroOnePart_apply (x := x) (V := Trivial (ℂ ⧸ Λ) ℂ) θ v).symm)
  rw [ofComplexManifold_apply_tangentSpace]
  exact congrArg (fun t ↦ (2⁻¹ : ℝ) • (θ v + Complex.I • θ t))
    (ofComplexManifold_apply (E := ℂ) (M := ℂ ⧸ Λ) x v).symm

/-- **The pullback commutes with taking `(0,1)`-parts.** -/
theorem torusOneFormPullbackL_zeroOnePartSobolevL (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormPullbackL hΛ A A' p k (zeroOnePartSobolevL A volume p k w) =
      (zeroOnePartSobolevL A' volume p k (torusOneFormPullbackL hΛ A A' p k w) :
        SobolevSection A'.tangentHom volume p k) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] ℂ, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  have h₁ : ((zeroOnePartSobolevL A volume p k w :
      SobolevSection A.tangentHom volume p k)).Represents
      fun x ↦ (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ) ℂ) (θ x) :=
    fun i ↦ chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
  have h₂ : ((zeroOnePartSobolevL A' volume p k (torusOneFormPullbackL hΛ A A' p k w) :
      SobolevSection A'.tangentHom volume p k)).Represents fun x ↦
        (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ') ℂ)
          (θ (AddSubgroup.quotientMapOfLE hΛ x)) :=
    fun i ↦ chartValueL_zeroOnePartSobolevL_ae_coord (hθ.torusOneFormPullbackL i)
  have h : (fun x ↦ (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x)
      (V := Trivial (ℂ ⧸ Λ') ℂ) (θ (AddSubgroup.quotientMapOfLE hΛ x))) = fun x ↦
        (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := AddSubgroup.quotientMapOfLE hΛ x)
          (V := Trivial (ℂ ⧸ Λ) ℂ) (θ (AddSubgroup.quotientMapOfLE hΛ x)) :=
    funext fun x ↦ zeroOnePart_eq _ x _
  rw [h] at h₂
  exact SobolevSection.eq_of_ae_eq_coord h₁.torusOneFormPullbackL h₂

/-- **`(0,1)`-forms descend.** A Sobolev one-form on `ℂ ⧸ Λ` is a `(0,1)`-form exactly when its
pullback to `ℂ ⧸ Λ'` is. -/
theorem torusOneFormPullbackL_mem_zeroOneSobolevSections_iff
    {w : SobolevSection A.tangentHom volume p k} :
    torusOneFormPullbackL hΛ A A' p k w ∈ zeroOneSobolevSections A' volume p k ↔
      w ∈ zeroOneSobolevSections A volume p k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The pullbacks of `w` and of its `(0,1)`-part agree, so `w` is its `(0,1)`-part.
    have hw : (zeroOnePartSobolevL A volume p k w : SobolevSection A.tangentHom volume p k) = w :=
      torusOneFormPullbackL_injective hΛ A A' p k <| by
        rw [torusOneFormPullbackL_zeroOnePartSobolevL]
        exact congrArg Subtype.val
          (zeroOnePartSobolevL_coe (⟨_, h⟩ : zeroOneSobolevSections A' volume p k))
    rw [← hw]
    exact (zeroOnePartSobolevL A volume p k w).property
  · have hw : (zeroOnePartSobolevL A volume p k w : SobolevSection A.tangentHom volume p k) = w :=
      congrArg Subtype.val (zeroOnePartSobolevL_coe (⟨w, h⟩ : zeroOneSobolevSections A volume p k))
    rw [← hw, torusOneFormPullbackL_zeroOnePartSobolevL]
    exact Submodule.coe_mem _

variable (hΛ A A' p k) in
/-- **Pullback of Sobolev `(0,1)`-forms to a cover.** The pullback `θ ↦ θ ∘ q` along the covering
map `q : ℂ ⧸ Λ' → ℂ ⧸ Λ`, as a continuous linear map between the Sobolev `(0,1)`-forms: the
restriction of `TauCeti.torusOneFormPullbackL`
(`TauCeti.torusOneFormPullbackL_mem_zeroOneSobolevSections_iff`). -/
def torusZeroOnePullbackL :
    zeroOneSobolevSections A volume p k →L[ℝ] zeroOneSobolevSections A' volume p k :=
  ((torusOneFormPullbackL hΛ A A' p k).comp
    (zeroOneSobolevSections A volume p k).subtypeL).codRestrict _
    fun w ↦ torusOneFormPullbackL_mem_zeroOneSobolevSections_iff.2 w.property

@[simp]
theorem coe_torusZeroOnePullbackL (w : zeroOneSobolevSections A volume p k) :
    (torusZeroOnePullbackL hΛ A A' p k w : SobolevSection A'.tangentHom volume p k) =
      torusOneFormPullbackL hΛ A A' p k w :=
  (rfl)

variable (hΛ A A' p k) in
/-- The pullback of `(0,1)`-forms is injective. -/
theorem torusZeroOnePullbackL_injective :
    Function.Injective (torusZeroOnePullbackL hΛ A A' p k) := fun _ _ h ↦
  Subtype.ext (torusOneFormPullbackL_injective hΛ A A' p k (congrArg Subtype.val h))

/-- **The pullback of `(0,1)`-forms is complex linear**: it commutes with multiplication by `i`
(`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusZeroOnePullbackL_almostComplexStructure (w : zeroOneSobolevSections A volume p k) :
    torusZeroOnePullbackL hΛ A A' p k
        (zeroOneSobolevSections.almostComplexStructure A volume p k w) =
      zeroOneSobolevSections.almostComplexStructure A' volume p k
        (torusZeroOnePullbackL hΛ A A' p k w) := by
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom volume p k)
  rw [zeroOneSobolevSections.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  have h₁ := SobolevSection.Represents.torusOneFormPullbackL (hΛ := hΛ) (A' := A')
    fun i ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i)
  simp only [Pi.smul_apply] at h₁
  have h₂ : ((zeroOneSobolevSections.complexStructureL A' volume p k
      (torusZeroOnePullbackL hΛ A A' p k w) : SobolevSection A'.tangentHom volume p k)).Represents
        (Complex.I • fun x ↦ θ (AddSubgroup.quotientMapOfLE hΛ x)) := fun i ↦
    zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord
      (SobolevSection.Represents.torusOneFormPullbackL hθ i)
  rw [Pi.smul_def] at h₂
  exact Subtype.ext (SobolevSection.eq_of_ae_eq_coord h₁ h₂)

/-- **The pullbacks of `(0,1)`-forms to a cover are the deck-invariant `(0,1)`-forms.** A Sobolev
`(0,1)`-form on `ℂ ⧸ Λ'` is pulled back from `ℂ ⧸ Λ` exactly when it is invariant under the deck
translations `x ↦ g + x`, `g ∈ Λ` (`TauCeti.torusZeroOneTranslateL`). -/
theorem mem_range_torusZeroOnePullbackL_iff {w : zeroOneSobolevSections A' volume p k} :
    w ∈ LinearMap.range (torusZeroOnePullbackL hΛ A A' p k :
      zeroOneSobolevSections A volume p k →ₗ[ℝ] zeroOneSobolevSections A' volume p k) ↔
      ∀ g : Λ, torusZeroOneTranslateL A' p k ((g : ℂ) : ℂ ⧸ Λ') w = w := by
  -- Read the `(0,1)`-forms as sections of the trivial bundle with fibre `Fin 2 → ℂ`, where the
  -- deck translations act by `TauCeti.SobolevSection.compDiffeomorphL`.
  have hT (g : Λ) : torusZeroOneTranslateL A' p k ((g : ℂ) : ℂ ⧸ Λ') w = w ↔
      SobolevSection.compDiffeomorphL _ _ (deck g) volume p k
        (torusOneFormSobolevEquiv A' p k w) = torusOneFormSobolevEquiv A' p k w := by
    rw [← Subtype.coe_inj, coe_torusZeroOneTranslateL,
      ← (torusOneFormSobolevEquiv A' p k).injective.eq_iff,
      torusOneFormSobolevEquiv_torusOneFormTranslateL]
  constructor
  · rintro ⟨u, rfl⟩ g
    rw [hT, ContinuousLinearMap.coe_coe, coe_torusZeroOnePullbackL,
      torusOneFormSobolevEquiv_torusOneFormPullbackL]
    exact congr($(SobolevSection.compDiffeomorphL_comp_compLocalDiffeomorphL_of_comp_eq
      (A := A'.tangentHom.ofBaseSet (A'.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → ℂ)))
      (B := A.tangentHom.ofBaseSet (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → ℂ)))
      (μ := volume) (p := p) (k := k) (hf := AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ)
      (hfs := AddSubgroup.quotientMapOfLE_surjective hΛ) (quotientMapOfLE_deck hΛ g))
        (torusOneFormSobolevEquiv A p k u))
  · intro h
    obtain ⟨v, hv⟩ := (SobolevSection.mem_range_compLocalDiffeomorphL_quotientMapOfLE_iff hΛ
      (A := A.tangentHom.ofBaseSet (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → ℂ)))
      (w := torusOneFormSobolevEquiv A' p k w)).2 fun g ↦ (hT g).1 (h g)
    -- The one-form on `ℂ ⧸ Λ` read from `v` pulls back to `w`, so it is a `(0,1)`-form.
    have hu : torusOneFormPullbackL hΛ A A' p k ((torusOneFormSobolevEquiv A p k).symm v) = w := by
      rw [← (torusOneFormSobolevEquiv A' p k).injective.eq_iff,
        torusOneFormSobolevEquiv_torusOneFormPullbackL, ContinuousLinearEquiv.apply_symm_apply]
      exact hv
    refine ⟨⟨_, torusOneFormPullbackL_mem_zeroOneSobolevSections_iff.1 (hu ▸ w.property)⟩, ?_⟩
    exact Subtype.ext hu

/-- **Double covers.** If the translation by `a` preserves the fibres of the covering map
`q : ℂ ⧸ Λ' → ℂ ⧸ Λ` and every fibre is `{x, a + x}`, as on the double cover of a torus cut out by
a sign character, the pullbacks of `(0,1)`-forms form the `1`-eigenspace of the translation by
`a`. This is the counterpart for `(0,1)`-forms of
`TauCeti.SobolevSection.range_compLocalDiffeomorphL_eq_eigenspace`. -/
theorem range_torusZeroOnePullbackL_eq_eigenspace {a : ℂ ⧸ Λ'}
    (hqa : ∀ x, AddSubgroup.quotientMapOfLE hΛ (a + x) = AddSubgroup.quotientMapOfLE hΛ x)
    (hfib : ∀ x x', AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x' →
      x' = x ∨ x' = a + x) :
    LinearMap.range (torusZeroOnePullbackL hΛ A A' p k :
      zeroOneSobolevSections A volume p k →ₗ[ℝ] zeroOneSobolevSections A' volume p k) =
      Module.End.eigenspace (torusZeroOneTranslateL A' p k a :
        Module.End ℝ (zeroOneSobolevSections A' volume p k)) 1 := by
  -- The translations by the vectors of `Λ` are the identity and the translation by `a`.
  have hdeck (g : Λ) : ((g : ℂ) : ℂ ⧸ Λ') = 0 ∨ ((g : ℂ) : ℂ ⧸ Λ') = a := by
    refine (hfib 0 _ ?_).imp id fun h ↦ h.trans (add_zero a)
    rw [← QuotientAddGroup.mk_zero, AddSubgroup.quotientMapOfLE_apply_mk,
      AddSubgroup.quotientMapOfLE_apply_mk, QuotientAddGroup.eq]
    simp
  -- Since the translation by `a` preserves the fibres, `a` is the class of a vector of `Λ`.
  obtain ⟨g₀, rfl⟩ : ∃ g₀ : Λ, ((g₀ : ℂ) : ℂ ⧸ Λ') = a := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective a
    have h : AddSubgroup.quotientMapOfLE hΛ ((z : ℂ) : ℂ ⧸ Λ') =
        AddSubgroup.quotientMapOfLE hΛ ((0 : ℂ) : ℂ ⧸ Λ') := by
      simpa using hqa 0
    rw [AddSubgroup.quotientMapOfLE_apply_mk, AddSubgroup.quotientMapOfLE_apply_mk,
      QuotientAddGroup.eq] at h
    exact ⟨⟨z, by simpa using h⟩, rfl⟩
  ext w
  rw [mem_range_torusZeroOnePullbackL_iff, Module.End.mem_eigenspace_iff, one_smul]
  refine ⟨fun h ↦ h g₀, fun h g ↦ ?_⟩
  rcases hdeck g with h0 | h0
  · rw [h0, torusZeroOneTranslateL_zero, ContinuousLinearMap.id_apply]
  · rw [h0]
    exact h

end OneForm

/-! ### The pullbacks intertwine the realizations of the normal operator -/

section Operator

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}
  {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}

/-- **The normal operator commutes with the pullback to a cover.** If the coefficients `ν'`, `μ'`
on `ℂ ⧸ Λ'` lift to the same functions on `ℂ` as `ν`, `μ` on `ℂ ⧸ Λ`, then the operator
`∂bar + ν' + μ' conj` applied to `σ ∘ q` is `∂bar + ν + μ conj` applied to `σ`, read at the image
under `q`. -/
theorem torusCauchyRiemannOperator_comp_quotientMapOfLE (hν' : ∀ z : ℂ, ν' z = ν z)
    (hμ' : ∀ z : ℂ, μ' z = μ z) (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ') (v : ℂ) :
    torusCauchyRiemannOperator Λ' ν' μ' (fun y ↦ σ (AddSubgroup.quotientMapOfLE hΛ y)) x v =
      torusCauchyRiemannOperator Λ ν μ σ (AddSubgroup.quotientMapOfLE hΛ x) v := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hσ : (fun w : ℂ ↦ σ (AddSubgroup.quotientMapOfLE hΛ (w : ℂ ⧸ Λ'))) =
      fun w : ℂ ↦ σ (w : ℂ ⧸ Λ) :=
    funext fun w ↦ by rw [AddSubgroup.quotientMapOfLE_apply_mk]
  rw [torusCauchyRiemannOperator_quotientMk_apply, AddSubgroup.quotientMapOfLE_apply_mk,
    torusCauchyRiemannOperator_quotientMk_apply, hσ, hν', hμ']

variable (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

/-- The pullback `σ ∘ q` of a `C¹` section of the trivial line over `ℂ ⧸ Λ`. -/
private def pullbackSection
    (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ') ℂ⟯ :=
  ⟨fun x ↦ σ (AddSubgroup.quotientMapOfLE hΛ x), Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
    (Trivial.contMDiff_mk_iff.1 σ.contMDiff).2.comp
      ((AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ).contMDiff.of_le
        (by exact_mod_cast le_top))⟩⟩

include hν hμ hν's hμ's in
/-- **The pullback intertwines the realizations of the normal operators.** If the coefficients
`ν'`, `μ'` on `ℂ ⧸ Λ'` lift to the same functions on `ℂ` as `ν`, `μ` on `ℂ ⧸ Λ`, then for
`1 ≤ p < ∞` the realizations `W^{1,p} → Lᵖ` of `D' = ∂bar + ν' + μ' conj` on `ℂ ⧸ Λ'` and of
`D = ∂bar + ν + μ conj` on `ℂ ⧸ Λ` (`TauCeti.torusCauchyRiemannSobolevL`) satisfy
`D' ∘ q^* = q^* ∘ D`, for the pullbacks of sections
(`TauCeti.SobolevSection.compLocalDiffeomorphL`) and of `(0,1)`-forms
(`TauCeti.torusZeroOnePullbackL`). -/
theorem torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL (hν' : ∀ z : ℂ, ν' z = ν z)
    (hμ' : ∀ z : ℂ, μ' z = μ z) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A' hν's hμ's p).comp
        (SobolevSection.compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE hΛ)
          (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ)
          (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p 1) =
      (torusZeroOnePullbackL hΛ A A' p 0).comp (torusCauchyRiemannSobolevL A hν hμ p) := by
  -- Both sides are continuous, so it suffices to compare them on the dense `C¹` sections.
  refine ContinuousLinearMap.ext fun w ↦ congrFun (Continuous.ext_on
    (SobolevSection.denseRange_ofContMDiffSection A volume p 1 hp)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_) w
  rintro _ ⟨σ, rfl⟩
  have hσ := SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 σ
  -- The pullback of the Sobolev section of `σ` is the Sobolev section of `σ ∘ q`.
  have hC : SobolevSection.compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE hΛ)
      (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ)
      (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p 1
      (SobolevSection.ofContMDiffSection A volume p 1 σ) =
        SobolevSection.ofContMDiffSection A' volume p 1 (pullbackSection hΛ σ) :=
    (SobolevSection.compLocalDiffeomorphL_apply_eq_iff hσ).2
      (SobolevSection.chartValueL_ofContMDiffSection_ae A' volume p 1 (pullbackSection hΛ σ))
  have hDσ' := represents_torusCauchyRiemannSobolevL_ofContMDiffSection A' hν's hμ's p
    (pullbackSection hΛ σ)
  have hq : torusCauchyRiemannOperator Λ' ν' μ' (pullbackSection hΛ σ) =
      fun x ↦ torusCauchyRiemannOperator Λ ν μ σ (AddSubgroup.quotientMapOfLE hΛ x) :=
    funext fun x ↦ ContinuousLinearMap.ext fun v ↦
      torusCauchyRiemannOperator_comp_quotientMapOfLE hΛ hν' hμ' σ x v
  rw [hq] at hDσ'
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
  rw [hC]
  refine Subtype.ext ?_
  rw [coe_torusZeroOnePullbackL]
  exact SobolevSection.eq_of_ae_eq_coord hDσ'
    (SobolevSection.Represents.torusOneFormPullbackL
      (represents_torusCauchyRiemannSobolevL_ofContMDiffSection A hν hμ p σ))

end Operator

end TauCeti
