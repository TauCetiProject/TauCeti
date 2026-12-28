/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Differentiating a divergence-form equation with differentiable coefficients

Let `a` be a matrix-valued coefficient field whose entries are `C²` on an open `Ω ⊆ ℝⁿ`, and let
`u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`,

meaning `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ` for every test function `φ`. When the coefficients are
constant, a weak derivative `∂ₑu ∈ H¹(Ω)` solves the same equation with data `∂ₑf`. For variable
coefficients the derivative also falls on `a`, and `∂ₑu` solves

`-∂ᵢ(aⁱʲ ∂ⱼ(∂ₑu)) = ∂ₑf + ∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)` in `Ω`.

The commutator `∂ᵢ((∂ₑaⁱʲ) ∂ⱼu)` is a distribution in general. Once `u` has second weak
derivatives it is the function `∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`, which lies in `L²_loc(Ω)` when
`u ∈ H²_loc(Ω)`. This computation serves the tangential step of half-space regularity
(`TauCeti.Analysis.PDE.Regularity.HalfSpace.Basic`). Interior `Hᵏ` regularity is proved in
`TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients` for coefficients in
`W^{k+1,∞}`, where the derivative `∂ᵢ` falls on the Sobolev product `(∂ₑaⁱʲ) ∂ⱼu` instead
(`TauCeti.PDE.exists_hasWeakLineDerivOn_and_energyFormH1_eq_setIntegral_of_wkp_top`).

All three statements are identities against test functions and need neither ellipticity, nor
boundedness of the coefficients, nor a boundary condition on `u`. Moving a derivative across the
energy form needs the coefficients to be `C¹` on `Ω`, and the differentiated equation, whose
right-hand side contains `∂ᵢ∂ₑaⁱʲ`, needs them to be `C²`; the Leibniz rule for a `C¹` factor
`TauCeti.HasWeakLineDerivOn.contDiffOn_smul_of_ne_zero` supplies the products.

## Main declarations

* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_sum_sum`: the energy form of a continuous
  coefficient field against a test function, entry by entry.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn`: a weak derivative
  `∂ₑ` moves from the solution onto the test function across the energy form of a `C¹`
  coefficient field, at the cost of the energy form of the coefficient field `∂ₑa`.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn`: for `u`
  with second weak derivatives, the energy form of a `C¹` coefficient field against a test
  function is integration against the function `-∂ᵢ(Bⁱʲ ∂ⱼu)`.
* `TauCeti.PDE.ae_sum_sum_eq_neg_of_hasWeakLineDerivOn`: a weak solution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with second weak derivatives satisfies the equation almost everywhere.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_contDiff`: conversely, a `C²`
  function satisfying the equation pointwise is a weak solution.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn`: the weak
  derivative `∂ₑu` of a weak solution with second weak derivatives solves the differentiated
  equation with the data `∂ₑf + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)`.
* `TauCeti.PDE.derivForcing`: these data written with classical derivatives, for a `C²` function in
  place of `u`.
* `TauCeti.PDE.exists_value_ae_eq_fderiv_and_energyFormH1_eq`: if a weak solution has a `C²`
  representative `g`, then `∂ₑg` solves the equation with the data `derivForcing a f g e` on every
  open set with compact closure in `Ω`.
* `TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_laplacian_smul`: for a `C²`
  function `u`, a representative of `∂ₑu` solves `-Δ(∂ₑu) = -div ((Δu) e)` weakly.

## References

* L. C. Evans, *Partial Differential Equations*, §6.3.1, Theorem 2 (higher interior regularity),
  where the differentiated equation is derived in the proof.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.10.
-/

public section

noncomputable section

open LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- The drift- and mass-free energy form of `w ∈ H¹(Ω)` against a test function `φ`, entry by
entry: `a(w, φ) = ∑ᵢ ∑ⱼ ∫ (∂ᵢφ) (aⁱʲ ∂ⱼw)`, each integral taken over the whole space. -/
theorem energyFormH1_ofTestFunctionₗ_eq_sum_sum {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) Omega) (w : W1p mu Omega 2)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.basisFun ι ℝ i) •
        (a x i j • innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun ι ℝ j)) ∂mu := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hloc : ∀ i j, LocallyIntegrableOn
      (fun x => a x i j • innerSL ℝ (W1p.gradient w x) (b j)) Omega mu := fun i j =>
    ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv.continuousOn_smul
      Omega.isOpen.isLocallyClosed (ha i j)
  -- Pointwise, `⟨η, A ξ⟩ = ∑ᵢ ∑ⱼ ηᵢ Aᵢⱼ ξⱼ`.
  have hB : ∀ (A : Matrix ι ι ℝ) (η ξ : EuclideanSpace ℝ ι), matrixBilinearForm A η ξ =
      ∑ i, ∑ j, ⟪η, b i⟫_ℝ * (A i j * innerSL ℝ ξ (b j)) := fun A η ξ => by
    rw [← sum_inner_mul_matrixBilinearForm η ξ]
    simp only [matrixBilinearForm_basisFun_left, Finset.mul_sum, innerSL_apply_apply, b]
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient w x) ∂mu
      = ∫ x in Omega, ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hB]
        simp only [smul_eq_mul, inner_gradient_left,
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    _ = ∑ i, ∑ j, ∫ x in Omega, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient w x) (b j)) ∂mu := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b i)

/-- **A derivative moves across a `C¹`-coefficient energy form.** Let the entries of `a` be `C¹`
on `Ω` and `a(u, v) = ∫_Ω ⟨∇v, a ∇u⟩`. If `u, d ∈ H¹(Ω)` and `d` is the weak derivative of
`u` in a direction `e`, then for every test function `φ` on `Ω`

`a(d, φ) = -a(u, ∂ₑφ) - ∫_Ω ⟨∇φ, (∂ₑa) ∇u⟩`,

the last term being the energy form of the coefficient field `∂ₑa`.

No ellipticity or boundedness of `a` is needed. -/
theorem energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Omega)
    {u d : W1p mu Omega 2} {e : EuclideanSpace ℝ ι}
    (hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 (∂_{e} φ)) -
        energyFormH1 (fun x => Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e) 0 0 u
          (W1p.ofTestFunctionₗ mu Omega 2 φ) := by
  have hΩ : IsLocallyClosed (Omega : Set (EuclideanSpace ℝ ι)) := Omega.isOpen.isLocallyClosed
  have hda : ∀ i j, ContinuousOn (fun x => fderiv ℝ (fun y => a y i j) x e) Omega := fun i j =>
    ((ha i j).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply continuousOn_const
  rw [energyFormH1_ofTestFunctionₗ_eq_sum_sum (fun i j => (ha i j).continuousOn),
    energyFormH1_ofTestFunctionₗ_eq_sum_sum (fun i j => (ha i j).continuousOn),
    energyFormH1_ofTestFunctionₗ_eq_sum_sum (fun i j => by simpa using hda i j)]
  simp only [Matrix.of_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  set b := EuclideanSpace.basisFun ι ℝ
  -- The components `∂ⱼu` of the weak gradient of `u` have the weak derivatives `∂ⱼd`.
  have hcomm : ∀ j, HasWeakLineDerivOn mu Omega (fun x => innerSL ℝ (W1p.gradient u x) (b j))
      (fun x => innerSL ℝ (W1p.gradient d x) (b j)) e := fun j =>
    hd.comm ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (b j))
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j))
  -- Each term `∫ (∂ᵢφ) (aⁱʲ ∂ⱼd)` moves `∂ₑ` onto the test function by the Leibniz rule.
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := ((hcomm j).contDiffOn_smul_of_ne_zero (ha i j) one_ne_zero)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{b i} φ)
  have hint₁ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn_deriv.continuousOn_smul hΩ (ha i j).continuousOn)
  have hint₂ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn.continuousOn_smul hΩ (hda i j))
  simp only [smul_add] at h
  rw [integral_add hint₁ hint₂] at h
  simp only [TestFunction.lineDerivOp_apply,
    TestFunction.lineDeriv_lineDerivOp_comm φ (b i) e] at h ⊢
  linear_combination h

/-- The function `∂ᵢ(Bⁱʲ ∂ⱼu) = ∑ᵢⱼ (∂ᵢBⁱʲ ∂ⱼu + Bⁱʲ ∂ᵢ∂ⱼu)`, times a test function, is
integrable. -/
private theorem integrable_smul_sum_sum {B : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun x => B x i j) Omega) {u : W1p mu Omega 2}
    {D : ι → W1p mu Omega 2}
    (hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j)) (φ : 𝓓(Omega, ℝ)) :
    Integrable (fun x => (φ : EuclideanSpace ℝ ι → ℝ) x • ∑ i, ∑ j,
      (fderiv ℝ (fun y => B y i j) x (EuclideanSpace.basisFun ι ℝ i) *
          ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
        B x i j * ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ)) mu := by
  have hL (i j : ι) := W1p.hasWeakLineDerivOn_smul_inner_gradient
    (v := EuclideanSpace.basisFun ι ℝ i) (hB i j) (hD j)
  refine (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    φ.integrable_smul (hL i j).locallyIntegrableOn_deriv).congr
      (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, innerSL_apply_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The energy form of a `C¹` coefficient field on an `H²` function.** Let the entries of `B`
be `C¹` on `Ω`, and let `u ∈ H¹(Ω)` have its first weak derivatives `∂ⱼu` in `H¹(Ω)`, given as
`D j ∈ H¹(Ω)`. Then for every test function `φ` on `Ω`

`∫_Ω ⟨∇φ, B ∇u⟩ = -∫_Ω (∑ᵢⱼ (∂ᵢBⁱʲ ∂ⱼu + Bⁱʲ ∂ᵢ∂ⱼu)) φ`,

where `∂ᵢ∂ⱼu = ⟪∇(D j), bᵢ⟫` and `(bᵢ)` is the standard basis: the energy form of `B` is
integration against `-∂ᵢ(Bⁱʲ ∂ⱼu)`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn
    {B : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hB : ∀ i j, ContDiffOn ℝ 1 (fun x => B x i j) Omega)
    {u : W1p mu Omega 2} {D : ι → W1p mu Omega 2}
    (hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j)) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 B 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      -∫ x in Omega, (∑ i, ∑ j,
        (fderiv ℝ (fun y => B y i j) x (EuclideanSpace.basisFun ι ℝ i) *
            ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
          B x i j * ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ)) * φ x ∂mu := by
  have hL (i j : ι) := W1p.hasWeakLineDerivOn_smul_inner_gradient
    (v := EuclideanSpace.basisFun ι ℝ i) (hB i j) (hD j)
  have hint : ∀ i j, Integrable (fun x => (φ : EuclideanSpace ℝ ι → ℝ) x •
      (B x i j • innerSL ℝ (W1p.gradient (D j) x) (EuclideanSpace.basisFun ι ℝ i) +
        fderiv ℝ (fun y => B y i j) x (EuclideanSpace.basisFun ι ℝ i) •
          innerSL ℝ (W1p.gradient u x) (EuclideanSpace.basisFun ι ℝ j))) mu :=
    fun i j => φ.integrable_smul (hL i j).locallyIntegrableOn_deriv
  rw [energyFormH1_ofTestFunctionₗ_eq_sum_sum (fun i j => (hB i j).continuousOn),
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (hL i j).integral_lineDeriv_smul_eq_neg_integral_smul φ]
  simp only [Finset.sum_neg_distrib, neg_inj]
  rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint i j).symm,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  -- The integrand vanishes off `Ω`, where `φ` does.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport fun hmem => hx (φ.tsupport_subset hmem)]]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, innerSL_apply_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **A weak solution with second weak derivatives is a strong solution.** Let the entries of `a`
be `C¹` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, in the sense
that `∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ` for every test function `φ`, with `f` locally integrable on `Ω`.
If the first weak derivatives `∂ⱼu` lie in `H¹(Ω)`, given as `D j`, then

`∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼu + aⁱʲ ∂ᵢ∂ⱼu) = -f` almost everywhere on `Ω`,

where `∂ᵢ∂ⱼu = ⟪∇(D j), bᵢ⟫` and `(bᵢ)` is the standard basis. -/
theorem ae_sum_sum_eq_neg_of_hasWeakLineDerivOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Omega)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LocallyIntegrableOn f Omega mu) {u : W1p mu Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) = ∫ x in Omega, f x * φ x ∂mu)
    {D : ι → W1p mu Omega 2}
    (hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j)) :
    ∀ᵐ x ∂mu.restrict Omega, ∑ i, ∑ j,
      (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun ι ℝ i) *
          ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
        a x i j * ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ) = -f x := by
  set b := EuclideanSpace.basisFun ι ℝ
  set S : EuclideanSpace ℝ ι → ℝ := fun x => ∑ i, ∑ j,
    (fderiv ℝ (fun y => a y i j) x (b i) * ⟪W1p.gradient u x, b j⟫_ℝ +
      a x i j * ⟪W1p.gradient (D j) x, b i⟫_ℝ) with hSdef
  -- The left side is locally integrable on `Ω`: its terms are the weak derivatives of the products
  -- `aⁱʲ ∂ⱼu`.
  have hL (i j : ι) := W1p.hasWeakLineDerivOn_smul_inner_gradient
    (v := EuclideanSpace.basisFun ι ℝ i) (ha i j) (hD j)
  have hS : LocallyIntegrableOn S Omega mu := by
    refine (locallyIntegrableOn_finsetSum Finset.univ fun i _ =>
      locallyIntegrableOn_finsetSum Finset.univ fun j _ =>
        (hL i j).locallyIntegrableOn_deriv).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hSdef, smul_eq_mul, innerSL_apply_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Against every test function the two sides integrate alike, by the weak equation.
  refine ae_eq_of_forall_integral_inner_eq hS hf.neg fun φ => ?_
  have hset (g : EuclideanSpace ℝ ι → ℝ) :
      ∫ x, ⟪(φ : EuclideanSpace ℝ ι → ℝ) x, g x⟫_ℝ ∂mu = ∫ x in Omega, g x * φ x ∂mu := by
    simp_rw [mul_comm (g _), ← smul_eq_mul (a := (φ : EuclideanSpace ℝ ι → ℝ) _),
      setIntegral_smul_eq_integral_smul φ, RCLike.inner_apply, conj_trivial, smul_eq_mul,
      mul_comm (g _)]
  have h := hu φ
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn ha hD φ] at h
  rw [hset, hset]
  simp only [neg_mul, integral_neg]
  linarith

/-- **A classical solution is a weak solution.** Let `Ω` be bounded, let the entries of `a` be
`C¹` on `Ω`, and let `u ∈ H¹(Ω)` agree almost everywhere on `Ω` with a `C²` function `w` on the
whole space which satisfies

`∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼw + aⁱʲ ∂ᵢ∂ⱼw) = -f` at every point of `Ω`,

where `∂ᵢ` is the derivative along the `i`-th standard basis vector `bᵢ` and
`∂ᵢ∂ⱼw = D²w(bᵢ, bⱼ)`. Then `u` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`:
`∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ` for every test function `φ`. This is the converse of
`TauCeti.PDE.ae_sum_sum_eq_neg_of_hasWeakLineDerivOn`. No ellipticity or boundedness of `a` is
needed, and no boundary condition is imposed on `u`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_contDiff
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Omega)
    {f w : EuclideanSpace ℝ ι → ℝ} (hw : ContDiff ℝ 2 w) {u : W1p mu Omega 2}
    (hu : W1p.value u =ᵐ[mu.restrict Omega] w)
    (hwf : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∑ i, ∑ j,
      (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun ι ℝ i) *
          fderiv ℝ w x (EuclideanSpace.basisFun ι ℝ j) +
        a x i j * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ j)) = -f x)
    (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) = ∫ x in Omega, f x * φ x ∂mu := by
  have hw1 : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
  -- The first derivatives `∂ⱼw` lie in `H¹(Ω)`, as `D j`, and are the weak derivatives of `u`.
  choose D hDv hDg using fun j => W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := mu) (Omega := Omega) (p := 2) isOpen_univ
    (hw1.clm_apply contDiff_const : ContDiff ℝ 1 fun x =>
      fderiv ℝ w x (EuclideanSpace.basisFun ι ℝ j)).contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)
  have hug := W1p.gradient_ae_eq_of_contDiffOn u (hw.of_le (by norm_num)).contDiffOn hu
  have hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j) := fun j =>
    ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (EuclideanSpace.basisFun ι ℝ j)).congr_ae_deriv (by
      filter_upwards [hug, hDv j] with x h1 h2
      rw [h2, innerSL_apply_apply, h1, inner_gradient_left])
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn ha hD, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hug, ae_all_iff.2 hDg, ae_restrict_mem Omega.isOpen.measurableSet]
    with x h1 h2 hx
  have h2w : ∀ i j, fderiv ℝ (fun y => fderiv ℝ w y (EuclideanSpace.basisFun ι ℝ j)) x
      (EuclideanSpace.basisFun ι ℝ i) = fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun ι ℝ i)
        (EuclideanSpace.basisFun ι ℝ j) := fun i j => by
    rw [fderiv_clm_apply (hw1.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp
  simp only [h1, h2, inner_gradient_left, h2w]
  rw [hwf x hx]
  ring

/-- **The differentiated equation for `C²` coefficients.** Let the entries of `a` be `C²` on
`Ω`, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, in the sense that
`∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ` for every test function `φ`. Suppose that the first weak derivatives
`∂ⱼu` lie in `H¹(Ω)`, given as `D j`, that `d ∈ H¹(Ω)` is the weak derivative of `u` in a
direction `e`, and that `g` is the weak derivative of `f` in the direction `e`. Then `d` solves

`-∂ᵢ(aⁱʲ ∂ⱼd) = g + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼu + ∂ₑaⁱʲ ∂ᵢ∂ⱼu)` in `Ω`

against every test function, where `∂ᵢ∂ⱼu = ⟪∇(D j), bᵢ⟫` and `(bᵢ)` is the standard basis.

No ellipticity or boundedness of `a` is needed, and no boundary condition is imposed on `u`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContDiffOn ℝ 2 (fun x => a x i j) Omega)
    {f g : EuclideanSpace ℝ ι → ℝ} {u d : W1p mu Omega 2} {D : ι → W1p mu Omega 2}
    {e : EuclideanSpace ℝ ι}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) = ∫ x in Omega, f x * φ x ∂mu)
    (hd : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value d) e)
    (hD : ∀ j, HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value (D j))
      (EuclideanSpace.basisFun ι ℝ j))
    (hf : HasWeakLineDerivOn mu Omega f g e) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, (g x + ∑ i, ∑ j,
        (fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y e) x (EuclideanSpace.basisFun ι ℝ i) *
            ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ +
          fderiv ℝ (fun y => a y i j) x e *
            ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ)) * φ x ∂mu := by
  have hda : ∀ i j, ContDiffOn ℝ 1
      (fun x => (Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e) i j) Omega := fun i j => by
    simpa using ((ha i j).fderiv_of_isOpen Omega.isOpen (by norm_num)).clm_apply contDiffOn_const
  -- `∫_Ω f ∂ₑφ = -∫_Ω g φ` is the definition of the weak derivative of `f`.
  have hfφ : ∫ x in Omega, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x e ∂mu =
      -∫ x in Omega, g x * φ x ∂mu := by
    have h := hf.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul] at h
    simpa only [smul_eq_mul, mul_comm] using h
  have hgφ : IntegrableOn (fun x => g x * φ x) Omega mu :=
    (φ.integrable_smul hf.locallyIntegrableOn_deriv).restrict.congr
      (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hcomm := (integrable_smul_sum_sum hda hD φ).restrict (s := Omega)
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn
      (fun i j => (ha i j).of_le (by norm_num)) hd,
    energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn hda hD, hu]
  simp only [TestFunction.lineDerivOp_apply, Matrix.of_apply] at hcomm ⊢
  rw [hfφ, neg_neg, sub_neg_eq_add, ← integral_add hgφ (hcomm.congr
    (Filter.Eventually.of_forall fun x => smul_eq_mul _ _ |>.trans (mul_comm _ _)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [add_mul]

/-- The right-hand side `∂ₑf + ∑ᵢⱼ (∂ᵢ∂ₑaⁱʲ ∂ⱼg + ∂ₑaⁱʲ ∂ᵢ∂ⱼg)` of the equation solved by `∂ₑg` when
`g` solves `-∂ᵢ(aⁱʲ ∂ⱼg) = f`, written with classical derivatives along the standard basis. -/
def derivForcing (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (f g : EuclideanSpace ℝ ι → ℝ)
    (e x : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ f x e + ∑ i, ∑ j,
    (fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y e) x (EuclideanSpace.basisFun ι ℝ i) *
        fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ j) +
      fderiv ℝ (fun y => a y i j) x e *
        fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x
          (EuclideanSpace.basisFun ι ℝ i))

/-- Unfolding lemma for `derivForcing`. -/
theorem derivForcing_def (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (f g : EuclideanSpace ℝ ι → ℝ)
    (e : EuclideanSpace ℝ ι) :
    derivForcing a f g e = fun x => fderiv ℝ f x e + ∑ i, ∑ j,
      (fderiv ℝ (fun y => fderiv ℝ (fun z => a z i j) y e) x (EuclideanSpace.basisFun ι ℝ i) *
          fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ j) +
        fderiv ℝ (fun y => a y i j) x e *
          fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ j)) x
            (EuclideanSpace.basisFun ι ℝ i)) :=
  (rfl)

/-- **The differentiated equation for a `C²` solution.** Let the entries of `a` be `C²` and `f` be
`C¹` on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, tested against test
functions, which agrees almost everywhere on `Ω` with a function `g` of class `C²` on `Ω`. Then on
every open `V` with compact closure in `Ω`, the classical derivative `∂ₑg` represents an element of
`H¹(V)` which is a weak solution of the equation with right-hand side `derivForcing a f g e`. -/
theorem exists_value_ae_eq_fderiv_and_energyFormH1_eq
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : ∀ i j, ContDiffOn ℝ 2 (fun x => a x i j) Omega)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ 1 f Omega) {u : W1p mu Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) = ∫ x in Omega, f x * φ x ∂mu)
    (hg : ContDiffOn ℝ 2 g Omega) (hug : W1p.value u =ᵐ[mu.restrict Omega] g)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) (e : EuclideanSpace ℝ ι) :
    ∃ d : W1p mu V 2, W1p.value d =ᵐ[mu.restrict V] (fun x => fderiv ℝ g x e) ∧
      ∀ φ : 𝓓(V, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ mu V 2 φ) =
        ∫ x in V, derivForcing a f g e x * φ x ∂mu := by
  have hVΩ' : V ≤ Omega := SetLike.coe_subset_coe.1 (subset_closure.trans hVΩ)
  have hdg (e : EuclideanSpace ℝ ι) : ContDiffOn ℝ 1 (fun x => fderiv ℝ g x e) Omega :=
    (hg.fderiv_of_isOpen Omega.isOpen (by norm_num)).clm_apply contDiffOn_const
  choose D hD hD' using fun e : EuclideanSpace ℝ ι =>
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := mu) (p := 2)
      (Omega := V) Omega.isOpen (hdg e) hV subset_closure hVΩ
  -- Classical derivatives on `V` are weak derivatives.
  have hweak {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ 1 h Omega) (e : EuclideanSpace ℝ ι) :
      HasWeakLineDerivOn mu V h (fun x => fderiv ℝ h x e) e :=
    (hh.mono hVΩ').hasWeakFDerivOn_fderiv.hasWeakLineDerivOn e
  have huV : W1p.value (W1p.restrictL hVΩ' u) =ᵐ[mu.restrict V] g :=
    (W1p.value_restrictL_ae hVΩ' u).trans (ae_restrict_of_ae_restrict_of_subset hVΩ' hug)
  have hgV : ContDiffOn ℝ 1 g V := (hg.mono hVΩ').of_le (by norm_num)
  have hdw (e : EuclideanSpace ℝ ι) :
      HasWeakLineDerivOn mu V (W1p.value (W1p.restrictL hVΩ' u)) (W1p.value (D e)) e :=
    ((hweak (hg.of_le (by norm_num)) e).congr_ae huV.symm).congr_ae_deriv (hD e).symm
  -- The restriction of `u` to `V` solves the equation there.
  have huφ (φ : 𝓓(V, ℝ)) : energyFormH1 a 0 0 (W1p.restrictL hVΩ' u)
      (W1p.ofTestFunctionₗ mu V 2 φ) = ∫ x in V, f x * φ x ∂mu := by
    simpa using energyFormH1_ofTestFunctionₗ_eq_of_forall_w1p0 (F := 0) (fun v => by
      simpa using forall_energyFormH1_restrictL_eq_setIntegral_of_continuousOn hV hVΩ
        (fun i j => (ha i j).continuousOn) hf.continuousOn hu v) φ
  refine ⟨D e, hD e, fun φ => ?_⟩
  rw [energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
    (fun i j => (ha i j).mono hVΩ') huφ (hdw e) (fun j => hdw _) (hweak hf e) φ]
  refine integral_congr_ae ?_
  have hDi : ∀ᵐ x ∂mu.restrict V, ∀ j : ι,
      W1p.gradient (D (EuclideanSpace.basisFun ι ℝ j)) x =
        gradient (fun x => fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ j)) x :=
    Filter.eventually_all.2 fun j => hD' _
  filter_upwards [hDi, W1p.gradient_ae_eq_of_contDiffOn _ hgV huV] with x h₁ h₂
  simp only [derivForcing_def, h₁, h₂, inner_gradient_left]

open InnerProductSpace Laplacian in
/-- **The equation of a directional derivative.** Let `u` be `C²` on an open set `U₀`, let `Ω` be
bounded with `closure Ω ⊆ U₀`, and let `d ∈ H¹(Ω)` represent `∂ₑu` on `Ω`. Then `d` solves
`-Δd = -div ((Δu) e)` weakly in `Ω`: `∫_Ω ⟨∇d, ∇φ⟩ = ∫_Ω ⟨(Δu) e, ∇φ⟩` for every test function
`φ`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_laplacian_smul [DecidableEq ι]
    {U₀ : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {e : EuclideanSpace ℝ ι}
    (hU₀ : IsOpen U₀) (hu : ContDiffOn ℝ 2 u U₀)
    (hΩb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hΩU : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U₀) {d : W1p mu Omega 2}
    (hd : W1p.value d =ᵐ[mu.restrict Omega] fun x => fderiv ℝ u x e) (φ : 𝓓(Omega, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 d (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪Δ u x • e, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  have hΩc : IsCompact (closure (Omega : Set (EuclideanSpace ℝ ι))) := hΩb.isCompact_closure
  obtain ⟨v, hv, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := mu)
    (Omega := Omega) (p := 2) hU₀ (hu.of_le one_le_two) hΩc subset_closure hΩU
  have hΩU' : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ U₀ := subset_closure.trans hΩU
  -- `d` is the weak derivative of `v` along `e`.
  have hline : HasWeakLineDerivOn mu Omega (W1p.value v) (W1p.value d) e := by
    refine (((hasWeakFDerivOn_gradient_of_contDiffOn (μ := mu)
      ((hu.of_le one_le_two).mono hΩU')).hasWeakLineDerivOn e).congr_ae hv.symm).congr_ae_deriv ?_
    filter_upwards [hd] with x hx
    rw [hx]
    simp [inner_gradient_left]
  have hΔ : MemLp (Δ u) 2 (mu.restrict Omega) :=
    ((hu.continuousOn_laplacian hU₀).mono hΩU).memLp_restrict_of_subset_isCompact hΩc
      Omega.isOpen.measurableSet subset_closure 2
  have hgreen : energyFormH1 (fun _ => 1) 0 0 v (W1p.ofTestFunctionₗ mu Omega 2 (∂_{e} φ)) =
      ∫ x in Omega, -Δ u x * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 (∂_{e} φ)) x ∂mu :=
    energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul (hu.mono hΩU') hv hΔ
      ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule (∂_{e} φ)⟩
  -- The coefficient field `∂ₑ 1` of the commutator term vanishes.
  have h0 : energyFormH1 (fun x => Matrix.of fun i j =>
      fderiv ℝ (fun _ : EuclideanSpace ℝ ι => (1 : Matrix ι ι ℝ) i j) x e) 0 0 v
        (W1p.ofTestFunctionₗ mu Omega 2 φ) = 0 := by
    have hz : (Matrix.of fun _ _ => 0 : Matrix ι ι ℝ) = 0 := Matrix.ext fun _ _ => rfl
    rw [energyFormH1_zero_zero_eq_setIntegral]
    simp [hz]
  rw [energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn
    (a := fun _ => 1) (fun _ _ => contDiffOn_const) hline φ, h0, sub_zero, hgreen,
    ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) (∂_{e} φ)] with x hx
  rw [hx, TestFunction.lineDerivOp_apply_eq_fderiv, inner_smul_left, real_inner_comm,
    inner_gradient_left]
  simp

end PDE

end TauCeti
