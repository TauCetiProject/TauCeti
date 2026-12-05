/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Local diffeomorphisms of tori acting on the realizations of the normal operator

Let `Λ` and `Λ'` be discrete subgroups of `ℂ` and `f : ℂ ⧸ Λ' → ℂ ⧸ Λ` a smooth surjective local
diffeomorphism, such as a translation of a torus (`Λ' = Λ`, `Diffeomorph.constVAdd`) or the
projection of a cover (`Λ' ≤ Λ`, `AddSubgroup.quotientMapOfLE`). This file lets `f` act, by
precomposition, on the two spaces between which the normal Cauchy–Riemann operator of a torus is
realized (`TauCeti.torusCauchyRiemannSobolevL`), and shows that it intertwines the realizations
of two such operators whenever it intertwines the operators themselves. The translations and the
covers are treated in `TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation` and
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FiniteCover.Pullback`.

**Sections.** On the Sobolev sections of the trivial line, `f` acts by pulling back,
`σ ↦ σ ∘ f` (`TauCeti.SobolevSection.compLocalDiffeomorphL`).

**One-forms.** The tangent bundles of the two tori are canonically trivial, with fibre `ℂ`. On the
Sobolev one-forms `W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F)` with values in a finite-dimensional complex vector
space `F`, precomposition `θ ↦ (x ↦ θ (f x))`, with both one-forms read on `ℂ`, is
`TauCeti.torusOneFormCompL`: if `θ` represents `w`, then `x ↦ θ (f x)` represents its image
(`TauCeti.SobolevSection.Represents.torusOneFormCompL`). When the derivative of `f` is the identity
of `ℂ`, as for translations and covers, this is the pullback of one-forms along `f`. It is built by
reading one-forms as sections of a trivial bundle (`TauCeti.torusOneFormSobolevEquiv`), through
the identification of `T_x^*C ⊗ F` with the model fibre `ℂ →L[ℝ] F`, which is a smooth bundle
isomorphism on `ℂ ⧸ Λ` (`AddSubgroup.contMDiffAt_oneForm_quotient_iff`), and pulling these
sections back along `f`; so it is injective (`TauCeti.torusOneFormCompL_injective`). The complex
structures of both tori are multiplication by `i` at every point, so precomposition commutes with
the `(0,1)`-projections (`TauCeti.torusOneFormCompL_zeroOnePartSobolevL`) and restricts to the
Sobolev `(0,1)`-forms (`TauCeti.torusZeroOneCompL`), where it is complex linear
(`TauCeti.torusZeroOneCompL_almostComplexStructure`).

**The operator.** If `D' (σ ∘ f) = (D σ) ∘ f` for normal operators `D` on `ℂ ⧸ Λ` and `D'` on
`ℂ ⧸ Λ'`, then for `1 ≤ p < ∞` their realizations satisfy `D' ∘ f^* = f^* ∘ D`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`), by density of `C¹` sections.

## Main definitions

* `TauCeti.torusOneFormSobolevEquiv`: Sobolev one-forms as Sobolev sections of a trivial bundle.
* `TauCeti.torusOneFormCompL`: precomposition of Sobolev one-forms with `f`.
* `TauCeti.torusZeroOneCompL`: its restriction to Sobolev `(0,1)`-forms.

## Main results

* `TauCeti.SobolevSection.Represents.torusOneFormCompL`: precomposition on representatives.
* `TauCeti.torusOneFormCompL_injective`, `TauCeti.torusZeroOneCompL_injective`: precomposition is
  injective.
* `TauCeti.torusZeroOneCompL_almostComplexStructure`: precomposition of `(0,1)`-forms is complex
  linear.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`: the realizations of two normal
  operators intertwined by `f` intertwine the pullbacks of sections and of `(0,1)`-forms.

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

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ']

/-! ### One-forms as sections of a trivial bundle -/

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (F) in
/-- The model fibre `ℂ →L[ℝ] F` of `F`-valued one-forms on `ℂ ⧸ Λ`, identified with `Fin 2 → F` by
the values at the basis `1`, `i` of `ℂ` (`Complex.basisOneI`). It is the fibre map through which
`TauCeti.torusOneFormSobolevEquiv` reads one-forms as sections of a trivial bundle. -/
def oneFormModelEquiv : (ℂ →L[ℝ] F) ≃L[ℝ] (Fin 2 → F) :=
  (Complex.basisOneI.equivFunL.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans
    (ContinuousLinearEquiv.piRing (Fin 2))

omit [FiniteDimensional ℂ F] in
/-- `oneFormModelEquiv F` reads a real linear map `ℂ → F` through its values at `1` and `i`. -/
@[simp]
theorem oneFormModelEquiv_apply (η : ℂ →L[ℝ] F) :
    oneFormModelEquiv F η = ![η 1, η Complex.I] := by
  ext i
  fin_cases i <;> simp [oneFormModelEquiv, ContinuousLinearEquiv.piRing]

omit [FiniteDimensional ℂ F] in
/-- The inverse of `oneFormModelEquiv F` is the real linear map `ℂ → F` with values `t 0` at `1`
and `t 1` at `i`. -/
@[simp]
theorem oneFormModelEquiv_symm_apply (t : Fin 2 → F) (z : ℂ) :
    (oneFormModelEquiv F).symm t z = z.re • t 0 + z.im • t 1 := by
  have h := oneFormModelEquiv_apply ((oneFormModelEquiv F).symm t)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul]
  exact congrArg₂ (· + ·) (congrArg _ (congrFun h 0).symm) (congrArg _ (congrFun h 1).symm)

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

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Sobolev one-forms on `ℂ ⧸ Λ` as Sobolev sections of a trivial bundle.** The isomorphism
`W^{k,p}(ℂ ⧸ Λ, T^*C ⊗ F) ≃ W^{k,p}(ℂ ⧸ Λ, Fin 2 → F)` reading a one-form `θ` through its values
`oneFormModelEquiv F (θ x)` at the basis `1`, `i` of every tangent space
(`TauCeti.SobolevSection.Represents.torusOneFormSobolevEquiv`), built by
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

/-- If the one-form `θ` represents `w`, then `x ↦ oneFormModelEquiv F (θ x)` represents the
reading of `w` as a section of a trivial bundle. -/
theorem SobolevSection.Represents.torusOneFormSobolevEquiv
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (torusOneFormSobolevEquiv A p k w).Represents fun x ↦ oneFormModelEquiv F (θ x) := fun i ↦ by
  have h := chartValueL_bundleMapL_ae_coord
    (h := A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F))
    (hΦ := contMDiff_torusOneFormEquiv) hθ i
  -- `torusOneFormEquiv Λ F x` is `oneFormModelEquiv F` at every point by definition, so the
  -- representative `h` provides is the stated one.
  rwa [← bundleEquivL_apply] at h

/-- If `t` represents a section `v` of the trivial bundle with fibre `Fin 2 → F`, then the
one-form `x ↦ (oneFormModelEquiv F).symm (t x)` represents the one-form read as `v`. -/
theorem SobolevSection.Represents.torusOneFormSobolevEquiv_symm
    {v : SobolevSection (A.tangentHom.ofBaseSet
      (A.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F))) volume p k}
    {t : ℂ ⧸ Λ → Fin 2 → F} (ht : v.Represents t) :
    ((TauCeti.torusOneFormSobolevEquiv A p k).symm v).Represents fun x ↦
      (oneFormModelEquiv F).symm (t x) :=
  -- The inverse of `torusOneFormEquiv Λ F x` is `(oneFormModelEquiv F).symm` at every point by
  -- definition, so the representative this provides is the stated one.
  chartValueL_bundleEquivL_symm_ae_coord (Φ := torusOneFormEquiv Λ F)
    (hΦ := contMDiff_torusOneFormEquiv) ht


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
    (torusOneFormCompL A A' p k f hf hfs w).Represents fun x ↦ θ (f x) := by
  have h := Represents.torusOneFormSobolevEquiv_symm (A := A') (Represents.compLocalDiffeomorphL
    (A := A'.tangentHom.ofBaseSet (A'.tangentHom.closure_dom_subset_baseSet_trivial (Fin 2 → F)))
    (hf := hf) (hfs := hfs) hθ.torusOneFormSobolevEquiv)
  rw [← (TauCeti.torusOneFormSobolevEquiv A' p k).symm_apply_apply
    (TauCeti.torusOneFormCompL A A' p k f hf hfs w), torusOneFormSobolevEquiv_torusOneFormCompL]
  simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h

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

/-! ### Precomposing `(0,1)`-forms with a local diffeomorphism -/

omit [FiniteDimensional ℂ F] in
/-- The `(0,1)`-parts of a one-form at a point of `ℂ ⧸ Λ'` and at a point of `ℂ ⧸ Λ` agree: both
complex structures are multiplication by `i`. -/
private theorem zeroOnePart_torus (x : ℂ ⧸ Λ') (y : ℂ ⧸ Λ) (η : ℂ →L[ℝ] F) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ') F) η =
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := y) (V := Trivial (ℂ ⧸ Λ) F) η := by
  refine ContinuousLinearMap.ext fun v : ℂ ↦ ?_
  have h₁ := zeroOnePart_apply (j := ofComplexManifold ℂ (ℂ ⧸ Λ')) (V := Trivial (ℂ ⧸ Λ') F)
    (x := x) η v
  have h₂ := zeroOnePart_apply (j := ofComplexManifold ℂ (ℂ ⧸ Λ)) (V := Trivial (ℂ ⧸ Λ) F)
    (x := y) η v
  rw [ofComplexManifold_apply] at h₁ h₂
  exact h₁.trans h₂.symm

/-- **Precomposition commutes with the `(0,1)`-projections** (`TauCeti.zeroOnePartSobolevL`) of the
two tori, whose complex structures are both multiplication by `i`. -/
theorem torusOneFormCompL_zeroOnePartSobolevL (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormCompL A A' p k f hf hfs (zeroOnePartSobolevL A volume p k w) =
      (zeroOnePartSobolevL A' volume p k (torusOneFormCompL A A' p k f hf hfs w) :
        SobolevSection A'.tangentHom volume p k) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ ⧸ Λ → ℂ →L[ℝ] F, w.Represents θ :=
    SobolevSection.exists_ae_eq_coord w
  have h₁ := SobolevSection.Represents.torusOneFormCompL (A' := A') (hf := hf) (hfs := hfs)
    (θ := fun x ↦ (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ) F) (θ x))
    fun i ↦ chartValueL_zeroOnePartSobolevL_ae_coord (hθ i)
  have h₂ : (zeroOnePartSobolevL A' volume p k (torusOneFormCompL A A' p k f hf hfs w) :
      SobolevSection A'.tangentHom volume p k).Represents fun x ↦
        (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x) (V := Trivial (ℂ ⧸ Λ') F)
          (θ (f x)) := fun i ↦
    chartValueL_zeroOnePartSobolevL_ae_coord (SobolevSection.Represents.torusOneFormCompL hθ i)
  have hpt : (fun x ↦ (ofComplexManifold ℂ (ℂ ⧸ Λ')).zeroOnePart (x := x)
      (V := Trivial (ℂ ⧸ Λ') F) (θ (f x))) = fun x ↦
        (ofComplexManifold ℂ (ℂ ⧸ Λ)).zeroOnePart (x := f x) (V := Trivial (ℂ ⧸ Λ) F) (θ (f x)) :=
    funext fun x ↦ zeroOnePart_torus x (f x) _
  rw [hpt] at h₂
  exact SobolevSection.eq_of_ae_eq_coord h₁ h₂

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

end Comp

/-! ### Local diffeomorphisms intertwining the realizations of the normal operator -/

section Operator

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}
  {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
  (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') {f : ℂ ⧸ Λ' → ℂ ⧸ Λ}
  (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (hfs : Function.Surjective f)

/-- The pullback `x ↦ σ (f x)` of a `C¹` section of the trivial line over `ℂ ⧸ Λ` along `f`. -/
private def compSection (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ') ℂ⟯ :=
  ⟨fun x ↦ σ (f x), Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
    (Trivial.contMDiff_mk_iff.1 σ.contMDiff).2.comp
      (hf.contMDiff.of_le (by exact_mod_cast le_top))⟩⟩

include hν hμ in
/-- **A local diffeomorphism intertwining two normal operators intertwines their realizations.**
If `D' (σ ∘ f) = (D σ) ∘ f` for every function `σ` on `ℂ ⧸ Λ`, where `D = ∂bar + ν + μ conj` on
`ℂ ⧸ Λ` and `D' = ∂bar + ν' + μ' conj` on `ℂ ⧸ Λ'`, then for `1 ≤ p < ∞` the realizations
`W^{1,p} → Lᵖ` (`TauCeti.torusCauchyRiemannSobolevL`) of `D'` and `D` intertwine the pullbacks
along `f` of sections (`TauCeti.SobolevSection.compLocalDiffeomorphL`) and of `(0,1)`-forms
(`TauCeti.torusZeroOneCompL`). -/
theorem torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL
    (hD : ∀ (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ'),
      torusCauchyRiemannOperator Λ' ν' μ' (fun y ↦ σ (f y)) x =
        torusCauchyRiemannOperator Λ ν μ σ (f x)) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A' hν' hμ' p).comp
        (SobolevSection.compLocalDiffeomorphL A' A f hf hfs volume p 1) =
      (torusZeroOneCompL A A' p 0 f hf hfs).comp (torusCauchyRiemannSobolevL A hν hμ p) := by
  -- Both sides are continuous, so it suffices to compare them on the dense `C¹` sections.
  refine ContinuousLinearMap.ext fun w ↦ congrFun (Continuous.ext_on
    (SobolevSection.denseRange_ofContMDiffSection A volume p 1 hp)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_) w
  rintro _ ⟨σ, rfl⟩
  -- The pullback of the Sobolev section of `σ` is the Sobolev section of its pullback.
  have hC : SobolevSection.compLocalDiffeomorphL A' A f hf hfs volume p 1
      (SobolevSection.ofContMDiffSection A volume p 1 σ) =
        SobolevSection.ofContMDiffSection A' volume p 1 (compSection hf σ) :=
    (SobolevSection.compLocalDiffeomorphL_apply_eq_iff
      (SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 σ)).2
      (SobolevSection.chartValueL_ofContMDiffSection_ae A' volume p 1 (compSection hf σ))
  have hDσ' := represents_torusCauchyRiemannSobolevL_ofContMDiffSection A' hν' hμ' p
    (compSection hf σ)
  have hf' : torusCauchyRiemannOperator Λ' ν' μ' (compSection hf σ) =
      fun x ↦ torusCauchyRiemannOperator Λ ν μ σ (f x) :=
    funext (hD σ)
  rw [hf'] at hDσ'
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
  rw [hC]
  refine Subtype.ext ?_
  rw [coe_torusZeroOneCompL]
  exact SobolevSection.eq_of_ae_eq_coord hDσ'
    (SobolevSection.Represents.torusOneFormCompL
      (represents_torusCauchyRiemannSobolevL_ofContMDiffSection A hν hμ p σ))

end Operator

end TauCeti
