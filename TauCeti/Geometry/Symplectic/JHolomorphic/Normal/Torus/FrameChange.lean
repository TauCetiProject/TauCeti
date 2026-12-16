/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Transport
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Quotient

/-!
# Changes of trivialization of the normal operator of a torus

Let `C = ℂ ⧸ Λ` be a torus and let `D = ∂bar + ν + μ conj` be a normal Cauchy–Riemann operator on
the trivial line `C × ℂ` (`TauCeti.torusCauchyRiemannOperator`). A second trivialization of the
normal line differs from the first by multiplication by a smooth nowhere vanishing function
`e : C → ℂ`, and in it the operator reads `D' = e⁻¹ ∘ D ∘ e`. By the Leibniz rule
`∂bar (e w) = e ∂bar w + w ∂bar e`,

`D (e w) = e (∂bar w + (ν + ∂bar e / e) w + (μ conj e / e) conj w)`

(`TauCeti.torusCauchyRiemannOperator_mul`), so `D'` is the operator of the same form with
coefficients `ν' = ν + ∂bar e / e` and `μ' = μ conj e / e`. This is the law of
`TauCeti.mul_mem_cauchyRiemannKernel_iff` for solutions on the plane, now for the operators on the
torus themselves.

**Realizations.** Multiplication by `e` induces isomorphisms of Banach spaces
`W^{1,p}(C, ℂ) ≃ W^{1,p}(C, ℂ)` (`TauCeti.torusFrameSobolevEquiv`) and
`Lᵖ(C, Λ^{0,1}) ≃ Lᵖ(C, Λ^{0,1})` (`TauCeti.torusFrameZeroOneEquiv`), the general isomorphisms
`TauCeti.SobolevSection.bundleEquivL` and `TauCeti.zeroOneTransportEquivL` of a smooth bundle
isomorphism. For `1 ≤ p < ∞` they intertwine the realizations
`TauCeti.torusCauchyRiemannSobolevL` of `D'` and `D`
(`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`):

`D ∘ e = e ∘ D'` on `W^{1,p}`.

So `w` lies in the kernel of the realization of `D'` exactly when `e w` lies in that of `D`
(`TauCeti.comap_ker_torusCauchyRiemannSobolevL`), and multiplication by `e` carries the range of
the realization of `D'` onto that of `D` (`TauCeti.map_range_torusCauchyRiemannSobolevL`). As the
formula for `μ'` shows, the change of trivialization keeps complex-linear operators complex
linear: `μ' = 0` exactly when `μ = 0`. Both isomorphisms commute with multiplication by `i`
(`TauCeti.torusFrameSobolevEquiv_almostComplexStructure`,
`TauCeti.torusFrameZeroOneEquiv_almostComplexStructure`), since multiplication by `e` is complex
linear.

**Phase frames of a sign character.** A twisted normal operator of `C`, acting on maps twisted by
a sign character `χ : Λ → ZMod 2`, is turned into an operator on `C` by the phase frame
`e_c (z) = exp (2π i c z)` of a real linear form `c` lifting `χ`
(`TauCeti.phaseKernelEquiv`): its coefficients become `ν + π i (c 1 + i c i)` and `μ e_(-2c)`.
The lift `c` is not unique. For two lifts `c` and `c'`, the phase `e_(c' - c)` is `Λ`-periodic, so
it descends to a smooth function `TauCeti.torusLinearPhase` of modulus one on `C`, and the two
periodic operators differ by the change of trivialization by it
(`TauCeti.eq_add_dbarFunction_torusLinearPhase_div`, `TauCeti.eq_mul_conj_torusLinearPhase_div`).
Hence their realizations are conjugate
(`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase`): the
realization of the twisted operator on the torus does not depend on the lift of its sign character,
up to these isomorphisms.

## Main definitions

* `TauCeti.torusFrameEquiv`: fibrewise multiplication by `e` on the trivial line.
* `TauCeti.torusFrameSobolevEquiv`, `TauCeti.torusFrameZeroOneEquiv`: the induced isomorphisms of
  Sobolev sections and of Sobolev `(0,1)`-forms.
* `TauCeti.torusLinearPhase`: the phase `exp (2π i d z)` of a real linear form `d` with
  `exp (2π i d ω) = 1` on `Λ`, as a function on `ℂ ⧸ Λ`.

## Main results

* `TauCeti.torusCauchyRiemannOperator_mul`: the operator in a new trivialization.
* `TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`,
  `TauCeti.torusCauchyRiemannSobolevL_torusFrameSobolevEquiv`: the realizations in the two
  trivializations are conjugate.
* `TauCeti.comap_ker_torusCauchyRiemannSobolevL`, `TauCeti.map_range_torusCauchyRiemannSobolevL`:
  the change of trivialization on kernels and ranges.
* `TauCeti.torusFrameSobolevEquiv_almostComplexStructure`,
  `TauCeti.torusFrameZeroOneEquiv_almostComplexStructure`: the change of trivialization is complex
  linear on Sobolev sections and on `(0,1)`-forms.
* `TauCeti.torusFrameSobolevEquiv_const_I`, `TauCeti.torusFrameZeroOneEquiv_const_I`: the change
  of trivialization by the constant `i` is multiplication by `i`.
* `TauCeti.torusFrameZeroOneEquiv_const_one`: the change of trivialization by the constant `1` is
  the identity on `(0,1)`-forms.
* `TauCeti.torusCauchyRiemannSobolevL_almostComplexStructure_eq_almostComplexStructure_neg_coeff`:
  the realization of `∂bar + ν + μ conj` applied to `i w` is `i` times that of `∂bar + ν - μ conj`
  applied to `w`.
* `TauCeti.torusLinearPhase_add_eq_neg`: the phase of a real linear form changes sign under
  translation by a half period.
* `TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase`: the phase
  frames of two lifts of a sign character give conjugate realizations.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators and changes of trivialization).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

open SmoothAlmostComplexStructure ComplexConjugate

/-! ### The operator in a new trivialization -/

section Operator

variable {ν μ ν' μ' e : ℂ ⧸ Λ → ℂ}

/-- **The operator in a new trivialization.** For a differentiable nowhere vanishing `e` and
coefficients `ν' = ν + ∂bar e / e` and `μ' = μ conj e / e`, the normal operator `D` with
coefficients `ν` and `μ` satisfies `D (e w) = e D' w` for every differentiable `w`, where `D'` has
coefficients `ν'` and `μ'`. -/
theorem torusCauchyRiemannOperator_mul (he : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e)
    (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) {w : ℂ ⧸ Λ → ℂ}
    (hw : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ (fun y ↦ e y * w y) x =
      e x • torusCauchyRiemannOperator Λ ν' μ' w x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- Read both sides on the plane, at the lift `z`.
  refine ContinuousLinearMap.ext fun (v : ℂ) ↦
    (torusCauchyRiemannOperator_quotientMk_apply _ z v).trans
    ((?_ : _ = e z * ((conjWirtingerDeriv (fun y : ℂ ↦ w y) z 1 + ν' z * w z +
      μ' z * conj (w z)) * conj v)).trans
    (congrArg (e z * ·) (torusCauchyRiemannOperator_quotientMk_apply w z v).symm))
  rw [hν', hμ', dbarFunction_ofComplexManifold_quotientMk_apply,
    conjWirtingerDeriv_fun_mul (differentiable_comp_quotientMk_iff.2 he z)
      (differentiable_comp_quotientMk_iff.2 hw z)]
  have hez := he₀ z
  simp only [add_apply, smul_apply, smul_eq_mul, map_mul]
  field_simp
  ring

/-- The operator in a new trivialization, with the inverse frame: `D w = e D' (e⁻¹ w)`. -/
private theorem torusCauchyRiemannOperator_eq_smul_inv_mul (he : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e)
    (he₀ : ∀ x, e x ≠ 0)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) {w : ℂ ⧸ Λ → ℂ}
    (hw : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ w x =
      e x • torusCauchyRiemannOperator Λ ν' μ' (fun y ↦ (e y)⁻¹ * w y) x := by
  have hinv : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fun y ↦ (e y)⁻¹ * w y :=
    fun y ↦ ((he y).inv (he₀ y)).mul (hw y)
  rw [← torusCauchyRiemannOperator_mul he he₀ hν' hμ' hinv]
  congr 1
  funext y
  rw [← mul_assoc, mul_inv_cancel₀ (he₀ y), one_mul]

end Operator

/-! ### The frame isomorphisms -/

section Frame

variable {e : ℂ ⧸ Λ → ℂ}

/-- **Multiplication by a nowhere vanishing function** `e` on the fibres of the trivial line over
`ℂ ⧸ Λ`: a change of trivialization. -/
def torusFrameEquiv (he₀ : ∀ x, e x ≠ 0) (x : ℂ ⧸ Λ) :
    Trivial (ℂ ⧸ Λ) ℂ x ≃L[ℂ] Trivial (ℂ ⧸ Λ) ℂ x :=
  ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (e x) (he₀ x))

omit [DiscreteTopology Λ] in
@[simp]
theorem torusFrameEquiv_apply (he₀ : ∀ x, e x ≠ 0) (x : ℂ ⧸ Λ) (v : ℂ) :
    torusFrameEquiv he₀ x v = e x * v := by
  rw [torusFrameEquiv, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, mul_comm]

omit [DiscreteTopology Λ] in
@[simp]
theorem torusFrameEquiv_symm_apply (he₀ : ∀ x, e x ≠ 0) (x : ℂ ⧸ Λ) (v : ℂ) :
    (torusFrameEquiv he₀ x).symm v = (e x)⁻¹ * v := by
  rw [torusFrameEquiv, ContinuousLinearEquiv.unitsEquivAut_apply_symm, Units.val_inv_eq_inv_val,
    Units.val_mk0, mul_comm]

/-- For smooth `e`, multiplication by `e` is a smooth section of the bundle of real linear
endomorphisms of the trivial line. -/
theorem contMDiff_torusFrameEquiv (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞ fun x ↦
      TotalSpace.mk' (ℂ →L[ℝ] ℂ)
        (E := fun x ↦ Trivial (ℂ ⧸ Λ) ℂ x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) x
        ((torusFrameEquiv he₀ x).restrictScalars' ℝ :
          Trivial (ℂ ⧸ Λ) ℂ x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) := by
  refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦ Trivial.contMDiff_mk_iff.2
    ⟨contMDiff_id, ?_⟩
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ (s x : ℂ) := (Trivial.contMDiff_mk_iff.1 hs).2
  have hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ e x * s x :=
    contDiff_mul.comp_contMDiff (he.prodMk_space hs')
  simpa using hm

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **Multiplication by a smooth nowhere vanishing function on `W^{1,p}`.** The isomorphism of
Banach spaces `W^{1,p}(ℂ ⧸ Λ, ℂ) ≃ W^{1,p}(ℂ ⧸ Λ, ℂ)` induced by the change of trivialization
`TauCeti.torusFrameEquiv` (`TauCeti.SobolevSection.bundleEquivL`). -/
def torusFrameSobolevEquiv (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0) :
    SobolevSection A volume p 1 ≃L[ℝ] SobolevSection A volume p 1 :=
  SobolevSection.bundleEquivL A (A.closure_dom_subset_baseSet_trivial ℂ) volume p 1
    (contMDiff_torusFrameEquiv he he₀)

/-- **Multiplication by a smooth nowhere vanishing function on `(0,1)`-forms.** The isomorphism
of Banach spaces `Lᵖ(ℂ ⧸ Λ, Λ^{0,1}) ≃ Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` induced by the change of trivialization
`TauCeti.torusFrameEquiv` (`TauCeti.zeroOneTransportEquivL`). -/
def torusFrameZeroOneEquiv (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0) :
    zeroOneSobolevSections A volume p 0 ≃L[ℝ] zeroOneSobolevSections A volume p 0 :=
  zeroOneTransportEquivL volume p 0 (contMDiff_torusFrameEquiv he he₀) A
    (A.closure_dom_subset_baseSet_trivial ℂ)

/-- On the Sobolev section of a `C¹` function `σ`, `TauCeti.torusFrameSobolevEquiv` is the
Sobolev section of `e σ`. -/
theorem torusFrameSobolevEquiv_ofContMDiffSection (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) (σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    torusFrameSobolevEquiv A p he he₀ (SobolevSection.ofContMDiffSection A volume p 1 σ) =
      SobolevSection.ofContMDiffSection A volume p 1
        ⟨fun x ↦ e x * σ x, Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
          contDiff_mul.comp_contMDiff ((he.of_le (by exact_mod_cast le_top)).prodMk_space
            (Trivial.contMDiff_mk_iff.1 σ.contMDiff).2)⟩⟩ := by
  refine (SobolevSection.bundleEquivL_apply A (A.closure_dom_subset_baseSet_trivial ℂ) volume p 1
    (contMDiff_torusFrameEquiv he he₀) _).trans ((SobolevSection.bundleMapL_ofContMDiffSection
      (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀)
      (μ := volume) (p := p) σ).trans
    (congrArg (SobolevSection.ofContMDiffSection A volume p 1) (ContMDiffSection.ext fun x ↦ ?_)))
  simp only [ContMDiffSection.coeFn_mk,
    ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, torusFrameEquiv_apply]

variable {A p} in
/-- The image under `TauCeti.torusFrameSobolevEquiv` of an element with section `t` has section
`e t`. -/
theorem chartValueL_torusFrameSobolevEquiv_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : SobolevSection A volume p 1} {t : ∀ x, Trivial (ℂ ⧸ Λ) ℂ x}
    (ht : ∀ i, A.sectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.image i)] A.coord i t) (i : Fin A.n) :
    A.sectionChartData.chartValueL volume p 1 i (torusFrameSobolevEquiv A p he he₀ w)
      =ᵐ[volume.restrict (A.image i)] A.coord i fun x ↦ e x * t x := by
  have h := SobolevSection.chartValueL_bundleMapL_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) ht i
  rw [← SobolevSection.bundleEquivL_apply] at h
  simp only [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    torusFrameEquiv_apply, FiniteBundleAtlas.image_ofBaseSet] at h
  -- `FiniteBundleAtlas.ofBaseSet_self`: the atlas `A.ofBaseSet _` of the trivial line is `A` by
  -- `rfl`; rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- The image under the inverse of `TauCeti.torusFrameSobolevEquiv` of an element with section `t`
has section `e⁻¹ t`. -/
theorem chartValueL_torusFrameSobolevEquiv_symm_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : SobolevSection A volume p 1} {t : ∀ x, Trivial (ℂ ⧸ Λ) ℂ x}
    (ht : ∀ i, A.sectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.image i)] A.coord i t) (i : Fin A.n) :
    A.sectionChartData.chartValueL volume p 1 i ((torusFrameSobolevEquiv A p he he₀).symm w)
      =ᵐ[volume.restrict (A.image i)] A.coord i fun x ↦ (e x)⁻¹ * t x := by
  have h := SobolevSection.chartValueL_bundleEquivL_symm_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) ht i
  simp only [ContinuousLinearEquiv.restrictScalars'_symm,
    ContinuousLinearEquiv.coe_restrictScalars', torusFrameEquiv_symm_apply] at h
  -- `FiniteBundleAtlas.ofBaseSet_self`: the atlas `A.ofBaseSet _` of the trivial line is `A` by
  -- `rfl`; rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- The image under `TauCeti.torusFrameZeroOneEquiv` of a `(0,1)`-form with one-form `θ` has
one-form `e θ`. -/
theorem chartValueL_torusFrameZeroOneEquiv_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : zeroOneSobolevSections A volume p 0}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x}
    (hθ : ∀ i, A.tangentHom.sectionChartData.chartValueL volume p 0 i
      (w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)] A.tangentHom.coord i θ) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume p 0 i
      (torusFrameZeroOneEquiv A p he he₀ w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)] A.tangentHom.coord i fun x ↦
          (e x • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) := by
  have h := SobolevSection.chartValueL_tangentHomMapL_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) hθ i
  have hθ' : (fun x ↦ (e x • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x)) =
      fun x ↦ ((torusFrameEquiv he₀ x).restrictScalars' ℝ :
        Trivial (ℂ ⧸ Λ) ℂ x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x).comp (θ x) := by
    ext x v
    simp [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars']
  rw [← SobolevSection.tangentHomEquivL_apply, ← coe_zeroOneTransportEquivL_apply] at h
  rw [hθ']
  -- `FiniteBundleAtlas.ofBaseSet_self`: `(A.ofBaseSet _).tangentHom` is `A.tangentHom` by `rfl`;
  -- rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- The image under the inverse of `TauCeti.torusFrameZeroOneEquiv` of a `(0,1)`-form with
one-form `θ` has one-form `e⁻¹ θ`. -/
theorem chartValueL_torusFrameZeroOneEquiv_symm_ae_coord (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) {w : zeroOneSobolevSections A volume p 0}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x}
    (hθ : ∀ i, A.tangentHom.sectionChartData.chartValueL volume p 0 i
      (w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)] A.tangentHom.coord i θ) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL volume p 0 i
      ((torusFrameZeroOneEquiv A p he he₀).symm w : SobolevSection A.tangentHom volume p 0)
        =ᵐ[volume.restrict (A.tangentHom.image i)]
          A.tangentHom.coord i fun x ↦
            ((e x)⁻¹ • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x) := by
  have h := chartValueL_zeroOneTransportEquivL_symm_ae_coord
    (h := A.closure_dom_subset_baseSet_trivial ℂ) (hΦ := contMDiff_torusFrameEquiv he he₀) hθ i
  have hθ' : (fun x ↦ ((e x)⁻¹ • θ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x)) =
      fun x ↦ (((torusFrameEquiv he₀ x).symm : Trivial (ℂ ⧸ Λ) ℂ x →L[ℂ] Trivial (ℂ ⧸ Λ) ℂ x)
        |>.restrictScalars ℝ).comp (θ x) := by
    ext x v
    simp
  rw [hθ']
  -- `FiniteBundleAtlas.ofBaseSet_self`: `(A.ofBaseSet _).tangentHom` is `A.tangentHom` by `rfl`;
  -- rewriting with it is blocked by the dependent type of the Sobolev section.
  exact h

variable {A p} in
/-- **Changes of trivialization are complex linear on Sobolev sections.** Multiplication by `e`
on `W^{1,p}` (`TauCeti.torusFrameSobolevEquiv`) commutes with multiplication by `i`: it is induced
by the complex bundle isomorphism `TauCeti.torusFrameEquiv`
(`TauCeti.SobolevSection.bundleEquivL_almostComplexStructure`). -/
theorem torusFrameSobolevEquiv_almostComplexStructure (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) (w : SobolevSection A volume p 1) :
    torusFrameSobolevEquiv A p he he₀ (SobolevSection.almostComplexStructure A volume p 1 w) =
      SobolevSection.almostComplexStructure A volume p 1 (torusFrameSobolevEquiv A p he he₀ w) :=
  SobolevSection.bundleEquivL_almostComplexStructure volume p 1 (contMDiff_torusFrameEquiv he he₀)
    A (A.closure_dom_subset_baseSet_trivial ℂ) w

variable {A p} in
/-- **Changes of trivialization are complex linear on `(0,1)`-forms.** Multiplication by `e` on
`Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` (`TauCeti.torusFrameZeroOneEquiv`) commutes with multiplication by `i`: it is
induced by the complex bundle isomorphism `TauCeti.torusFrameEquiv`
(`TauCeti.zeroOneTransportEquivL_almostComplexStructure`). -/
theorem torusFrameZeroOneEquiv_almostComplexStructure (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) (w : zeroOneSobolevSections A volume p 0) :
    torusFrameZeroOneEquiv A p he he₀
        (zeroOneSobolevSections.almostComplexStructure A volume p 0 w) =
      zeroOneSobolevSections.almostComplexStructure A volume p 0
        (torusFrameZeroOneEquiv A p he he₀ w) :=
  zeroOneTransportEquivL_almostComplexStructure volume p 0 (contMDiff_torusFrameEquiv he he₀) A
    (A.closure_dom_subset_baseSet_trivial ℂ) w

variable {A p} in
/-- **Multiplication by `i` is a change of trivialization.** On `W^{1,p}` the multiplication by
the constant function `i` (`TauCeti.torusFrameSobolevEquiv`) is the complex structure of Sobolev
sections (`TauCeti.SobolevSection.almostComplexStructure`). -/
theorem torusFrameSobolevEquiv_const_I (w : SobolevSection A volume p 1) :
    torusFrameSobolevEquiv A p (e := fun _ ↦ Complex.I) contMDiff_const
        (fun _ ↦ Complex.I_ne_zero) w =
      SobolevSection.almostComplexStructure A volume p 1 w := by
  obtain ⟨s, hs⟩ := w.exists_ae_eq_coord
  rw [SobolevSection.almostComplexStructure_apply]
  exact SobolevSection.eq_of_ae_eq_coord (s := fun x ↦ Complex.I • s x)
    (chartValueL_torusFrameSobolevEquiv_ae_coord contMDiff_const (fun _ ↦ Complex.I_ne_zero) hs)
    fun i ↦ SobolevSection.chartValueL_complexStructureL_ae_coord (hs i)

variable {A p} in
/-- **Multiplication by `i` on `(0,1)`-forms is a change of trivialization.** On
`Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` the multiplication by the constant function `i`
(`TauCeti.torusFrameZeroOneEquiv`) is the complex structure of Sobolev `(0,1)`-forms
(`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusFrameZeroOneEquiv_const_I (w : zeroOneSobolevSections A volume p 0) :
    torusFrameZeroOneEquiv A p (e := fun _ ↦ Complex.I) contMDiff_const
        (fun _ ↦ Complex.I_ne_zero) w =
      zeroOneSobolevSections.almostComplexStructure A volume p 0 w := by
  obtain ⟨θ, hθ⟩ := (w : SobolevSection A.tangentHom volume p 0).exists_ae_eq_coord
  have h₁ := chartValueL_torusFrameZeroOneEquiv_ae_coord contMDiff_const
    (fun _ ↦ Complex.I_ne_zero) hθ
  have h₂ (i : Fin A.n) := zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i)
  rw [zeroOneSobolevSections.almostComplexStructure_apply]
  exact Subtype.ext (SobolevSection.eq_of_ae_eq_coord h₁ h₂)

variable {A p} in
/-- **The constant frame `1` is the trivial change of trivialization.** On `Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` the
multiplication by the constant function `1` (`TauCeti.torusFrameZeroOneEquiv`) is the identity. -/
theorem torusFrameZeroOneEquiv_const_one :
    torusFrameZeroOneEquiv A p (e := fun _ ↦ (1 : ℂ)) contMDiff_const (fun _ ↦ one_ne_zero) =
      ContinuousLinearEquiv.refl ℝ (zeroOneSobolevSections A volume p 0) := by
  refine ContinuousLinearEquiv.ext (funext fun w ↦ ?_)
  obtain ⟨θ, hθ⟩ := (w : SobolevSection A.tangentHom volume p 0).exists_ae_eq_coord
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord (fun i ↦ ?_) hθ)
  simpa only [one_smul] using
    chartValueL_torusFrameZeroOneEquiv_ae_coord contMDiff_const (fun _ ↦ one_ne_zero) hθ i

end Frame

/-! ### Conjugate realizations -/

section Realization

variable {ν μ ν' μ' e : ℂ ⧸ Λ → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)

/-- **The realizations in two trivializations are conjugate.** If `e` is smooth and nowhere
vanishing and `ν' = ν + ∂bar e / e`, `μ' = μ conj e / e`, then for `1 ≤ p < ∞` the realizations
`W^{1,p} → Lᵖ` of the normal operators `D` with coefficients `ν, μ` and `D'` with coefficients
`ν', μ'` satisfy `D ∘ e = e ∘ D'`, where `e` acts by multiplication on `W^{1,p}`
(`TauCeti.torusFrameSobolevEquiv`) and on `(0,1)`-forms (`TauCeti.torusFrameZeroOneEquiv`). -/
theorem torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (torusFrameSobolevEquiv A p he he₀ : SobolevSection A volume p 1 →L[ℝ] _) =
      (torusFrameZeroOneEquiv A p he he₀ :
        zeroOneSobolevSections A volume p 0 →L[ℝ] _).comp
        (torusCauchyRiemannSobolevL A hν's hμ's p) := by
  have hT := IsRealCauchyRiemannOperator.zeroOneTransportEquivL_comp_sobolevL volume p
    (contMDiff_torusFrameEquiv he he₀) A (A.closure_dom_subset_baseSet_trivial ℂ)
    (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν' μ')
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν's hμ's) hp
  -- The transport of `D'` along the frame agrees with `D` on `C¹` sections, so it has the same
  -- realization.
  rw [IsRealCauchyRiemannOperator.sobolevL_congr volume p
    (A.ofBaseSet (A.closure_dom_subset_baseSet_trivial ℂ))
    (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν μ)
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl hν hμ) _ _
    (fun s ↦ ?_) hp] at hT
  · rw [torusCauchyRiemannSobolevL_def, torusCauchyRiemannSobolevL_def]
    -- `FiniteBundleAtlas.ofBaseSet_self`: `hT` is stated over `A.ofBaseSet _`, which is `A` by
    -- `rfl`; rewriting with it is blocked by the dependent types of the Sobolev spaces.
    exact hT.symm
  · funext x
    have hs : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fun y ↦ (s y : ℂ) := fun y ↦
      (((Trivial.contMDiff_mk_iff.1 s.contMDiff).2 y).mdifferentiableAt one_ne_zero)
    rw [sectionTransport_apply,
      torusCauchyRiemannOperator_eq_smul_inv_mul (he.mdifferentiable (by simp)) he₀ hν' hμ' hs x]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, torusFrameEquiv_apply, torusFrameEquiv_symm_apply,
      smul_apply, smul_eq_mul]

/-- **The realizations in two trivializations, pointwise**: `D (e w) = e (D' w)` for every `w`
in `W^{1,p}`, `1 ≤ p < ∞`. -/
theorem torusCauchyRiemannSobolevL_torusFrameSobolevEquiv
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) (w : SobolevSection A volume p 1) :
    torusCauchyRiemannSobolevL A hν hμ p (torusFrameSobolevEquiv A p he he₀ w) =
      torusFrameZeroOneEquiv A p he he₀ (torusCauchyRiemannSobolevL A hν's hμ's p w) := by
  simpa using congrArg (fun T ↦ T w)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp)

/-- **The antilinear term anticommutes with `i`.** For `1 ≤ p < ∞` the realization of
`D = ∂bar + ν + μ conj` applied to `i w` is `i` times the realization of `∂bar + ν - μ conj` applied
to `w`, for every `w` in `W^{1,p}`: this is the change of trivialization by the constant `i`, which
turns `μ` into `μ conj i / i = -μ`. -/
theorem torusCauchyRiemannSobolevL_almostComplexStructure_eq_almostComplexStructure_neg_coeff
    (hp : p ≠ ⊤) (w : SobolevSection A volume p 1) :
    torusCauchyRiemannSobolevL A hν hμ p (SobolevSection.almostComplexStructure A volume p 1 w) =
      zeroOneSobolevSections.almostComplexStructure A volume p 0
        (torusCauchyRiemannSobolevL A hν hμ.neg p w) := by
  rw [← torusFrameSobolevEquiv_const_I, ← torusFrameZeroOneEquiv_const_I]
  refine torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν hμ.neg contMDiff_const
    (fun _ ↦ Complex.I_ne_zero) (fun x ↦ ?_) (fun x ↦ ?_) hp w
  · simp only [SmoothAlmostComplexStructure.dbarFunction_const]
    -- The zero map is read on the tangent space `ℂ` at `x`.
    exact (add_eq_left.2 (div_eq_zero_iff.2 (.inl rfl))).symm
  · rw [Complex.conj_I, mul_neg, neg_div, mul_div_cancel_right₀ _ Complex.I_ne_zero]

/-- **Kernels in two trivializations.** An element `w` of `W^{1,p}` lies in the kernel of the
realization of `D'` exactly when `e w` lies in the kernel of the realization of `D`. -/
theorem comap_ker_torusCauchyRiemannSobolevL
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker.comap
        ((torusFrameSobolevEquiv A p he he₀ :
          SobolevSection A volume p 1 →L[ℝ] SobolevSection A volume p 1) :
            SobolevSection A volume p 1 →ₗ[ℝ] SobolevSection A volume p 1) =
      (torusCauchyRiemannSobolevL A hν's hμ's p).ker := by
  ext w
  simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe,
    torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp,
    ContinuousLinearEquiv.map_eq_zero_iff]

/-- **Ranges in two trivializations.** Multiplication by `e` carries the range of the
realization of `D'` onto that of `D`. -/
theorem map_range_torusCauchyRiemannSobolevL
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν's hμ's p).range.map
        ((torusFrameZeroOneEquiv A p he he₀ :
          zeroOneSobolevSections A volume p 0 →L[ℝ] zeroOneSobolevSections A volume p 0) :
            zeroOneSobolevSections A volume p 0 →ₗ[ℝ] zeroOneSobolevSections A volume p 0) =
      (torusCauchyRiemannSobolevL A hν hμ p).range := by
  have hw := torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp
  ext θ
  simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, hw w⟩
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨(torusFrameSobolevEquiv A p he he₀).symm w, rfl⟩, ?_⟩
    rw [← hw, ContinuousLinearEquiv.apply_symm_apply]

end Realization

/-! ### Phase frames of a sign character -/

section Phase

open Complex
open scoped Real

variable {d : ℂ →L[ℝ] ℝ}

variable (Λ d) in
/-- **The phase of a real linear form on the torus.** If `exp (2π i d ω) = 1` for every `ω ∈ Λ`,
the phase `z ↦ exp (2π i d z)` (`TauCeti.linearPhase`) is `Λ`-periodic; this is the function it
induces on `ℂ ⧸ Λ`. -/
def torusLinearPhase (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) : ℂ ⧸ Λ → ℂ :=
  signTwistedZeroEquivQuotientFun ℝ Λ ⟨linearPhase d, linearPhase_mem_signTwisted d (χ := 0)
    fun g ↦ by simpa [uzpow_zero] using hd g⟩

omit [DiscreteTopology Λ] in
@[simp]
theorem torusLinearPhase_mk (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) (z : ℂ) :
    torusLinearPhase Λ d hd z = linearPhase d z :=
  signTwistedZeroEquivQuotientFun_apply_mk _ z

omit [DiscreteTopology Λ] in
theorem torusLinearPhase_ne_zero (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd x ≠ 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusLinearPhase_mk]
  exact linearPhase_ne_zero d z

omit [DiscreteTopology Λ] in
/-- **Translating the phase of a real linear form.** On `ℂ ⧸ Λ`, translating the phase
`e_d (z) = exp (2π i d z)` by the class of `z₀` multiplies it by `e_d (z₀)`. -/
theorem torusLinearPhase_mk_add (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1)
    (z₀ : ℂ) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd ((z₀ : ℂ ⧸ Λ) + x) = linearPhase d z₀ * torusLinearPhase Λ d hd x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, torusLinearPhase_mk, torusLinearPhase_mk, linearPhase_add]

omit [DiscreteTopology Λ] in
/-- **The phase of a real linear form is anti-invariant under a half period.** If
`exp (2π i d z₀) = -1`, the phase `e_d` on `ℂ ⧸ Λ` changes sign under translation by the class of
`z₀`. On the double cover `ℂ ⧸ ker ι` of a torus, this is the phase frame of a lift `d` of `ι`
under the deck translation. -/
theorem torusLinearPhase_add_eq_neg (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1)
    {z₀ : ℂ} (hz₀ : cexp (2 * π * I * d z₀) = -1) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd ((z₀ : ℂ ⧸ Λ) + x) = -torusLinearPhase Λ d hd x := by
  rw [torusLinearPhase_mk_add, linearPhase_apply, hz₀, neg_one_mul]

theorem contMDiff_torusLinearPhase (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (torusLinearPhase Λ d hd) := by
  refine (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) _).2 ?_
  have h : torusLinearPhase Λ d hd ∘ ((↑) : ℂ → ℂ ⧸ Λ) = linearPhase d :=
    funext (torusLinearPhase_mk hd)
  rw [h]
  exact contMDiff_iff_contDiff.2 (contDiff_linearPhase d)

/-- **The connection form of the phase on the torus**: `∂bar e_d = π i (d 1 + i d i) e_d`. -/
theorem dbarFunction_torusLinearPhase (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1) (x : ℂ ⧸ Λ) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction (torusLinearPhase Λ d hd) x (1 : ℂ) =
      π * I * (d 1 + I * d I) * torusLinearPhase Λ d hd x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : (fun w : ℂ ↦ torusLinearPhase Λ d hd w) = linearPhase d :=
    funext (torusLinearPhase_mk hd)
  rw [dbarFunction_ofComplexManifold_quotientMk_apply, h, conjWirtingerDeriv_linearPhase,
    torusLinearPhase_mk]

omit [DiscreteTopology Λ] in
/-- Two lifts `c` and `c'` of the same sign character differ by a real linear form `c' - c` whose
phase is `Λ`-periodic. -/
theorem cexp_sub_eq_one_of_signTwisted {χ : Λ →+ ZMod 2} {c c' : ℂ →L[ℝ] ℝ}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (g : Λ) : cexp (2 * π * I * (c' - c) g) = 1 := by
  have h₀ : cexp (2 * π * I * c (Λ.subtype g)) ≠ 0 := Complex.exp_ne_zero _
  have h : cexp (2 * π * I * (c' - c) g) * cexp (2 * π * I * c (Λ.subtype g)) =
      cexp (2 * π * I * c' (Λ.subtype g)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [sub_apply, AddSubgroup.coe_subtype, ofReal_sub]
    ring
  rw [hc', ← hc] at h
  exact (mul_eq_right₀ h₀).1 h

variable {ν μ ν' μ' : ℂ ⧸ Λ → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {χ : Λ →+ ZMod 2} {c c' : ℂ →L[ℝ] ℝ}
  (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
  (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
  {ν₀ μ₀ : ℂ → ℂ}

include hc hc' in
/-- **The first-order coefficients of two phase frames.** If `ν = ν₀ + π i (c 1 + i c i)` and
`ν' = ν₀ + π i (c' 1 + i c' i)` for lifts `c` and `c'` of the same sign character, then `ν'` is
obtained from `ν` by the change of trivialization by the periodic phase `e_(c' - c)`:
`ν' = ν + ∂bar e_(c' - c) / e_(c' - c)`. -/
theorem eq_add_dbarFunction_torusLinearPhase_div
    (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hν₀' : ∀ z : ℂ, ν' z = ν₀ z + π * I * (c' 1 + I * c' I)) (x : ℂ ⧸ Λ) :
    ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction
      (torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc')) x (1 : ℂ) /
        torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc') x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [dbarFunction_torusLinearPhase,
    mul_div_cancel_right₀ _ (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc') _),
    hν₀, hν₀']
  simp only [sub_apply, ofReal_sub]
  ring

include hc hc' in
omit [DiscreteTopology Λ] in
/-- **The conjugate-linear coefficients of two phase frames.** If `μ = μ₀ e_(-2c)` and
`μ' = μ₀ e_(-2c')` for lifts `c` and `c'` of the same sign character, then `μ'` is obtained from
`μ` by the change of trivialization by the periodic phase `e_(c' - c)`:
`μ' = μ conj e_(c' - c) / e_(c' - c)`. -/
theorem eq_mul_conj_torusLinearPhase_div (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z)
    (hμ₀' : ∀ z : ℂ, μ' z = μ₀ z * linearPhase (-2 • c') z) (x : ℂ ⧸ Λ) :
    μ' x = μ x * conj (torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc') x) /
      torusLinearPhase Λ (c' - c) (cexp_sub_eq_one_of_signTwisted hc hc') x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusLinearPhase_mk, mul_div_assoc, conj_linearPhase_div, hμ₀, hμ₀', mul_assoc,
    ← linearPhase_add_left, smul_sub, add_sub_cancel]

/-- **The realization of a twisted operator does not depend on the lift of its sign character.**
Let `c` and `c'` be real linear forms lifting the same sign character `χ`, so that
`exp (2π i c ω) = exp (2π i c' ω) = (-1) ^ χ ω` on `Λ`, and let the coefficients `ν, μ` and
`ν', μ'` on `ℂ ⧸ Λ` be those of `∂bar + ν₀ + μ₀ conj` in the phase frames `e_c` and `e_c'`
(`TauCeti.phaseKernelEquiv`): `ν = ν₀ + π i (c 1 + i c i)`, `μ = μ₀ e_(-2c)` and
`ν' = ν₀ + π i (c' 1 + i c' i)`, `μ' = μ₀ e_(-2c')` on `ℂ`. Then multiplication by the periodic
phase `e_(c' - c)` (`TauCeti.torusLinearPhase`) intertwines the realizations, for `1 ≤ p < ∞`. -/
theorem torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase
    (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z)
    (hν₀' : ∀ z : ℂ, ν' z = ν₀ z + π * I * (c' 1 + I * c' I))
    (hμ₀' : ∀ z : ℂ, μ' z = μ₀ z * linearPhase (-2 • c') z) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (torusFrameSobolevEquiv A p
          (contMDiff_torusLinearPhase (cexp_sub_eq_one_of_signTwisted hc hc'))
          (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc')) :
          SobolevSection A volume p 1 →L[ℝ] _) =
      (torusFrameZeroOneEquiv A p
          (contMDiff_torusLinearPhase (cexp_sub_eq_one_of_signTwisted hc hc'))
          (torusLinearPhase_ne_zero (cexp_sub_eq_one_of_signTwisted hc hc')) :
          zeroOneSobolevSections A volume p 0 →L[ℝ] _).comp
        (torusCauchyRiemannSobolevL A hν's hμ's p) :=
  torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν hμ hν's hμ's _ _
    (eq_add_dbarFunction_torusLinearPhase_div hc hc' hν₀ hν₀')
    (eq_mul_conj_torusLinearPhase_div hc hc' hμ₀ hμ₀') hp

end Phase

end TauCeti
