/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Parametric
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Local parametric transversality for Floer cylinders

Let `w` be a Floer cylinder in a finite-dimensional symplectic vector space `(V, ω)`, a solution
of `F(J, K_s, K_t)(w) = 0`, and let `δK₁, …, δK_N` be variations of the `ds` component `K_s` of the
perturbation. Moving `K_s` to `K_s + ∑ cᵢ δKᵢ` moves the Floer equation at `w` by
`-∑ cᵢ X_{δKᵢ}(w)`. The Floer equations of the whole family of perturbations `c ∈ ℝᴺ` near `w` are
the zeros of the **family Floer section**
(`TauCeti.SymplecticForm.floerFamilySection`)

`(x, c) ↦ -∑ cᵢ X_{δKᵢ}(w) + S_c(x)`,

on `X × ℝᴺ`, where `S_c` is the Floer section around `w` of the perturbation `K_s + ∑ cᵢ δKᵢ`
(`TauCeti.SymplecticForm.floerSection`) and `-X_{δKᵢ}(w)` is read as an element of `Lᵖ`
(`TauCeti.SymplecticForm.floerVariationTerm`). When `F(w) = 0` its zeros at the parameter `c` are
the weak solutions `w + ξ` of the Floer equation of the perturbation `K_s + ∑ cᵢ δKᵢ`
(`TauCeti.SymplecticForm.floerFamilySection_eq_zero_iff`).

**The family section is `C¹`.** Where `K_s` and the `δKᵢ` are differentiable, the Hamiltonian
vector field is linear in the Hamiltonian, so the zeroth-order term of the Floer operator is affine
in the parameter, and so is the Floer section: `S_c = S_0 + ∑ cᵢ (Sᵢ - S_0)`, where `Sᵢ` is the
Floer section of the perturbation `K_s + δKᵢ`
(`TauCeti.SymplecticForm.floerSection_family_eq`). When the data `K_s` and `K_s + δKᵢ` satisfy
the hypotheses of `TauCeti.SymplecticForm.contDiff_floerSection`, the family section is therefore
`C¹` (`TauCeti.SymplecticForm.contDiff_floerFamilySection`). On `W^{1,p}` of the cylinder, for
`2 < p < ∞`, its strict derivative at `(0, 0)` is the **universal linearized operator**
`(ξ, c) ↦ D_w ξ - ∑ cᵢ X_{δKᵢ}(w)`, the coproduct of the Sobolev realization `D_w` of the
linearized Floer operator and of the variation terms
(`TauCeti.SymplecticForm.hasStrictFDerivAt_floerFamilySection_zero`).

**Local transversality.** Suppose that `D_w` is Fredholm and that its range and the variation
terms together span `Lᵖ`, as finitely many Hamiltonian variations supported over any nonempty open
set always do, by
`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top`
(in the namespace `TauCeti.SymplecticForm`), whose variations are variation terms by
`TauCeti.SymplecticForm.exists_eq_floerVariationTerm_of_mem_hamiltonianVariations`). Then the
universal operator is onto, and the local parametric Sard–Smale theorem
`TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl` applies to the family
section. When `D_w` has index at most `0`, which is the case of the rigid problems of continuation
maps, the `C¹` regularity of the section is Smale's threshold, and the conclusion is
(`TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_not_surjective_floerFamilySection`):
there are a neighbourhood `Q` of `(0, 0)` and a nowhere dense set `B ⊆ ℝᴺ` of parameters such
that, for every parameter `c ∉ B`, every zero `(x, c)` of the family section in `Q` is regular,
that is, the derivative of `S_c` at `x` is onto. So for the parameters off a nowhere dense set,
every solution of the perturbed Floer equation near `w` is cut out transversally.

The statement is local and restricted to index at most `0`. Problems of positive index, such as
the Floer cylinders of the differential, need a Floer section of class `C^k` with `k > index`, and
a residual set of perturbations for a whole moduli space needs a countable cover of it by such
neighbourhoods; neither is treated here.

## Main definitions

* `TauCeti.SymplecticForm.floerVariationTerm`: the `Lᵖ` class of the change `-X_{δK}(w)` of the
  Floer operator when `K_s` moves by `δK`.
* `TauCeti.SymplecticForm.floerFamilySection`: the Floer section of the family of perturbations
  `K_s + ∑ cᵢ δKᵢ`, as a function of `(x, c)`.

## Main results

* `TauCeti.SymplecticForm.floerSection_family_eq`: the Floer section is affine in the parameter.
* `TauCeti.SymplecticForm.contDiff_floerFamilySection`: the family section is `C¹`.
* `TauCeti.SymplecticForm.floerFamilySection_eq_zero_iff`: its zeros are the weak solutions of the
  perturbed Floer equations.
* `TauCeti.SymplecticForm.hasStrictFDerivAt_floerFamilySection_zero`: its derivative at `(0, 0)`
  is the universal linearized operator.
* `TauCeti.SymplecticForm.exists_mem_nhds_isNowhereDense_not_surjective_floerFamilySection`:
  local parametric transversality for Floer cylinders of index at most `0`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.3.
-/

public section

noncomputable section

open MeasureTheory Function Set
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {ι : Type*} [Fintype ι]

/-! ### The Hamiltonian vector field of a family of Hamiltonians -/

/-- **The Hamiltonian vector field is linear in the Hamiltonian**: for Hamiltonians differentiable
at `y`, `X_{F + ∑ cᵢ δFᵢ}(y) = X_F(y) + ∑ cᵢ X_{δFᵢ}(y)`. This is the finite-family form of
`TauCeti.SymplecticForm.hamiltonianVectorField_const_mul_add_const_mul`. -/
theorem hamiltonianVectorField_add_sum_mul {F : V → ℝ} {δF : ι → V → ℝ} {y : V} (c : ι → ℝ)
    (hF : DifferentiableAt ℝ F y) (hδF : ∀ i, DifferentiableAt ℝ (δF i) y) :
    ω.hamiltonianVectorField (fun y ↦ F y + ∑ i, c i * δF i y) y =
      ω.hamiltonianVectorField F y + ∑ i, c i • ω.hamiltonianVectorField (δF i) y := by
  have hd : fderiv ℝ (fun y ↦ F y + ∑ i, c i * δF i y) y =
      fderiv ℝ F y + ∑ i, c i • fderiv ℝ (δF i) y :=
    (hF.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦
      ((hδF i).hasFDerivAt.const_mul (c i)))).fderiv
  simp only [hamiltonianVectorField_def, hd, map_add, map_sum, map_smul]

/-- **The zeroth-order term of the Floer operator is affine in the perturbation.** Where `K_s` and
the variations `δKᵢ` are differentiable, the zeroth-order term `G = -X_{K_s} - J X_{K_t}` of the
perturbation `K_s + ∑ cᵢ δKᵢ` is `G - ∑ cᵢ X_{δKᵢ}`. -/
theorem floerZerothOrder_add_sum_mul (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks Kt : ℝ × ℝ → V → ℝ}
    {δK : ι → ℝ × ℝ → V → ℝ} (c : ι → ℝ) {z : ℝ × ℝ} {y : V}
    (hKs : DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i, DifferentiableAt ℝ (δK i z) y) :
    ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z y =
      ω.floerZerothOrder J Ks Kt z y - ∑ i, c i • ω.hamiltonianVectorField (δK i z) y := by
  simp only [floerZerothOrder_def, hamiltonianVectorField_add_sum_mul c hKs hδK]
  abel

/-- The zeroth-order term of the perturbation `K_s + δK` is `G - X_{δK}`, where `K_s` and `δK` are
differentiable. -/
private theorem floerZerothOrder_add (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks Kt δK : ℝ × ℝ → V → ℝ}
    {z : ℝ × ℝ} {y : V} (hKs : DifferentiableAt ℝ (Ks z) y)
    (hδK : DifferentiableAt ℝ (δK z) y) :
    ω.floerZerothOrder J (fun z y ↦ Ks z y + δK z y) Kt z y =
      ω.floerZerothOrder J Ks Kt z y - ω.hamiltonianVectorField (δK z) y := by
  have h := ω.floerZerothOrder_add_sum_mul J (δK := fun (_ : Unit) ↦ δK) (fun _ ↦ 1)
    (Kt := Kt) hKs fun _ ↦ hδK
  simpa using h

/-! ### The variation terms and the family section -/

section Definitions

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}
  {X : Submodule ℝ (Lp (V × V × V) p μ)}

variable (ω p μ) in
/-- **The variation term** of a variation `δK` of `K_s` along a map `w`: the class in `Lᵖ(μ)` of
`z ↦ -X_{δK(z)}(w z)`, the change of the Floer operator at `w` when `K_s` moves to `K_s + δK`
(where `K_s` is differentiable along `w`). When this function is not in `Lᵖ`, its value is `0`. -/
def floerVariationTerm (δK : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) : Lp V p μ :=
  open scoped Classical in
  if h : MemLp (fun z ↦ -ω.hamiltonianVectorField (δK z) (w z)) p μ then h.toLp _ else 0

omit [Fact (1 ≤ p)] in
/-- A variation term in `Lᵖ` is represented by `z ↦ -X_{δK(z)}(w z)`. -/
theorem coeFn_floerVariationTerm {δK : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (h : MemLp (fun z ↦ -ω.hamiltonianVectorField (δK z) (w z)) p μ) :
    ω.floerVariationTerm p μ δK w =ᵐ[μ] fun z ↦ -ω.hamiltonianVectorField (δK z) (w z) := by
  simpa only [floerVariationTerm, h, ↓reduceDIte] using h.coeFn_toLp

variable (ω) in
/-- **The family Floer section.** For variations `δKᵢ` of `K_s`, indexed by a finite type `ι`, the
map on `X × ℝ^ι` sending `(x, c)` to `-∑ cᵢ X_{δKᵢ}(w) + S_c(x)`, where `S_c` is the Floer section
around `w` (`TauCeti.SymplecticForm.floerSection`) of the perturbation `K_s + ∑ cᵢ δKᵢ`. Its zeros
at the parameter `c` are the weak solutions near the Floer cylinder `w` of the Floer equation of
that perturbation (`TauCeti.SymplecticForm.floerFamilySection_eq_zero_iff`). -/
def floerFamilySection (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V)
    (xc : X × (ι → ℝ)) : Lp V p μ :=
  ∑ i, xc.2 i • ω.floerVariationTerm p μ (δK i) w +
    ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, xc.2 i * δK i z y) Kt w xc.1

/-- The definition of the family Floer section. -/
theorem floerFamilySection_def (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (x : X) (c : ι → ℝ) :
    ω.floerFamilySection e J Ks Kt δK w (x, c) =
      ∑ i, c i • ω.floerVariationTerm p μ (δK i) w +
        ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w x :=
  (rfl)

/-- At the reference map the family section is the combination `-∑ cᵢ X_{δKᵢ}(w)` of the variation
terms. -/
@[simp]
theorem floerFamilySection_zero_left (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (δK : ι → ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (c : ι → ℝ) :
    ω.floerFamilySection e J Ks Kt δK w (0, c) = ∑ i, c i • ω.floerVariationTerm p μ (δK i) w := by
  simp [floerFamilySection_def]

end Definitions

/-! ### The family section is affine in the parameter -/

section Affine

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}
  {X : Submodule ℝ (Lp (V × V × V) p μ)} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ}
  {w : ℝ × ℝ → V} {G' : ℝ × ℝ → V → V →L[ℝ] V} {G'ᵢ : ι → ℝ × ℝ → V → V →L[ℝ] V}
  {L : ℝ≥0} {Lᵢ : ι → ℝ≥0}

/-- The zeroth-order term of the perturbation `K_s + ∑ cᵢ δKᵢ` in terms of those of `K_s` and of the
perturbations `K_s + δKᵢ`: `G_c = G - ∑ cᵢ (G - Gᵢ)`. -/
private theorem floerZerothOrder_family_eq (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y)
    (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y) (c : ι → ℝ) :
    ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt = fun z y ↦
      ω.floerZerothOrder J Ks Kt z y - ∑ i, c i • (ω.floerZerothOrder J Ks Kt z y -
        ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z y) := by
  funext z y
  rw [floerZerothOrder_add_sum_mul J c (hKs z y) fun i ↦ hδK i z y]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [floerZerothOrder_add J (hKs z y) (hδK i z y), sub_sub_cancel]

/-- The zeroth-order term of a perturbation in the family is continuous when those of `K_s` and of
the perturbations `K_s + δKᵢ` are. -/
private theorem continuous_floerZerothOrder_family (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y)
    (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGᵢc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (c : ι → ℝ) :
    Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt)) := by
  rw [floerZerothOrder_family_eq hKs hδK c]
  exact hGc.sub (continuous_finsetSum _ fun i _ ↦ continuous_const.smul (hGc.sub (hGᵢc i)))

/-- The zeroth-order term of a perturbation in the family is differentiable in `y`, with the
corresponding combination of derivatives. -/
private theorem hasFDerivAt_floerZerothOrder_family (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y)
    (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hGᵢ : ∀ i z y, HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z)
      (G'ᵢ i z y) y) (c : ι → ℝ) (z : ℝ × ℝ) (y : V) :
    HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z)
      (G' z y - ∑ i, c i • (G' z y - G'ᵢ i z y)) y := by
  rw [floerZerothOrder_family_eq hKs hδK c]
  exact (hG z y).sub (HasFDerivAt.fun_sum fun i _ ↦ ((hG z y).sub (hGᵢ i z y)).const_smul (c i))

/-- The zeroth-order term of a perturbation in the family is Lipschitz in `y`, uniformly in `z`. -/
private theorem lipschitzWith_floerZerothOrder_family (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y)
    (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGᵢ : ∀ i z y, HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z)
      (G'ᵢ i z y) y) (hGᵢ'K : ∀ i z y, ‖G'ᵢ i z y‖ ≤ Lᵢ i) (c : ι → ℝ) (z : ℝ × ℝ) :
    LipschitzWith (L + ∑ i, ‖c i‖₊ * (L + Lᵢ i))
      (ω.floerZerothOrder J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z) := by
  refine lipschitzWith_of_norm_hasFDerivAt_le
    (hasFDerivAt_floerZerothOrder_family hKs hδK hG hGᵢ c z) fun y ↦ ?_
  push_cast
  refine (norm_sub_le _ _).trans (add_le_add (hG'K z y) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)))
  rw [norm_smul]
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hGᵢ'K i z y))

/-- **The Floer section is affine in the perturbation.** Let `e` give continuous representatives of
the values of the elements of `X`, let `∂t w` be bounded, let `J` be bounded and continuous, and
let `K_s` and the variations `δKᵢ` be differentiable. Let the zeroth-order terms `G` of `K_s` and
`Gᵢ` of `K_s + δKᵢ` be continuous in `(z, y)` and differentiable in `y` with bounded derivatives.
Then the Floer section of the perturbation `K_s + ∑ cᵢ δKᵢ` is `S + ∑ cᵢ (Sᵢ - S)`, where `S` and
`Sᵢ` are the Floer sections of `K_s` and of `K_s + δKᵢ`. -/
theorem floerSection_family_eq (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGᵢc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGᵢ : ∀ i z y, HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z)
      (G'ᵢ i z y) y) (hGᵢ'K : ∀ i z y, ‖G'ᵢ i z y‖ ≤ Lᵢ i) (c : ι → ℝ) (x : X) :
    ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w x =
      ω.floerSection e J Ks Kt w x + ∑ i, c i • (ω.floerSection e J
        (fun z y ↦ Ks z y + δK i z y) Kt w x - ω.floerSection e J Ks Kt w x) := by
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerZerothOrder J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  have hGᵢL (i : ι) (z : ℝ × ℝ) :
      LipschitzWith (Lᵢ i) (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hGᵢ i z) (hGᵢ'K i z)
  have h₀ := floerSection_apply_ae he hJc hGc hw hwB hJC hJL hGL x
  have hc := floerSection_apply_ae he hJc (continuous_floerZerothOrder_family hKs hδK hGc hGᵢc c)
    hw hwB hJC hJL (lipschitzWith_floerZerothOrder_family hKs hδK hG hG'K hGᵢ hGᵢ'K c) x
  have hᵢ : ∀ i, ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x =ᵐ[μ] fun z ↦
      ((x : Lp (V × V × V) p μ) z).2.1 +
        (J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) -
          J z (w z) (fderiv ℝ w z (0, 1))) +
        (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z (w z + e x z) -
          ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z (w z)) :=
    fun i ↦ floerSection_apply_ae he hJc (hGᵢc i) hw hwB hJC hJL (hGᵢL i) x
  have hsum : ⇑(∑ i, c i • (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
      ω.floerSection e J Ks Kt w x)) =ᵐ[μ] fun z ↦ ∑ i, c i •
        ((ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z (w z + e x z) -
          ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z (w z)) -
        (ω.floerZerothOrder J Ks Kt z (w z + e x z) - ω.floerZerothOrder J Ks Kt z (w z))) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hall : ∀ᵐ z ∂μ, ∀ i, (⇑(c i • (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
        ω.floerSection e J Ks Kt w x)) z = c i •
          ((ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z (w z + e x z) -
            ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z (w z)) -
          (ω.floerZerothOrder J Ks Kt z (w z + e x z) -
            ω.floerZerothOrder J Ks Kt z (w z)))) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (c i) (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x -
          ω.floerSection e J Ks Kt w x),
        Lp.coeFn_sub (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x)
          (ω.floerSection e J Ks Kt w x), hᵢ i, h₀] with z h₁ h₂ h₃ h₄
      rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄]
      congr 1
      abel
    filter_upwards [hall] with z hz
    simp only [Finset.sum_apply, hz]
  refine Lp.ext ?_
  filter_upwards [hc, Lp.coeFn_add (ω.floerSection e J Ks Kt w x) (∑ i, c i •
      (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w x - ω.floerSection e J Ks Kt w x)),
    h₀, hsum] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, floerZerothOrder_family_eq hKs hδK c]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- **The family Floer section is `C¹`.** Let `e` give continuous representatives of the values of
the elements of `X`, and let `K_s` and the variations `δKᵢ` be differentiable. If the Floer data
`(J, K_s, K_t)` and `(J, K_s + δKᵢ, K_t)` satisfy the hypotheses of
`TauCeti.SymplecticForm.contDiff_floerSection`, the family section
`(x, c) ↦ -∑ cᵢ X_{δKᵢ}(w) + S_c(x)` is `C¹` on `X × ℝ^ι`. -/
theorem contDiff_floerFamilySection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} (hJc : Continuous (uncurry J))
    (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGᵢc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGᵢ'c : ∀ i, Continuous (uncurry (G'ᵢ i))) (hw : AEStronglyMeasurable w μ) {B C : ℝ}
    {K : ℝ≥0} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGᵢ : ∀ i z y, HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z)
      (G'ᵢ i z y) y) (hGᵢ'K : ∀ i z y, ‖G'ᵢ i z y‖ ≤ Lᵢ i)
    (hGᵢ'u : ∀ i, UniformEquicontinuous (G'ᵢ i)) :
    ContDiff ℝ 1 (ω.floerFamilySection e J Ks Kt δK w) := by
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hS := contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u
  have hSᵢ (i : ι) := contDiff_floerSection he hJc (hGᵢc i) hJ'c (hGᵢ'c i) hw hwB hJC hJ hJ'K hJ'u
    (hGᵢ i) (hGᵢ'K i) (hGᵢ'u i)
  have heq : ω.floerFamilySection e J Ks Kt δK w = fun xc ↦
      ∑ i, xc.2 i • ω.floerVariationTerm p μ (δK i) w + (ω.floerSection e J Ks Kt w xc.1 +
        ∑ i, xc.2 i • (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w xc.1 -
          ω.floerSection e J Ks Kt w xc.1)) := by
    funext xc
    rw [floerFamilySection, floerSection_family_eq he hJc hGc hGᵢc hw hwB hJC hJL hKs hδK hG
      hG'K hGᵢ hGᵢ'K]
  rw [heq]
  refine (ContDiff.sum fun i _ ↦ ?_).add ((hS.comp contDiff_fst).add
    (ContDiff.sum fun i _ ↦ ?_))
  · exact (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff).comp contDiff_snd).smul
      contDiff_const
  · exact (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff).comp contDiff_snd).smul
      (((hSᵢ i).comp contDiff_fst).sub (hS.comp contDiff_fst))

/-- **The zeros of the family section are the solutions of the perturbed Floer equations.** Let `e`
give continuous representatives of the values of the elements of `X`, let `∂t w` be bounded, let
`J` be bounded, continuous and Lipschitz in `y`, let `K_s` and the variations `δKᵢ` be
differentiable, let the zeroth-order terms of `K_s` and of `K_s + δKᵢ` be continuous in `(z, y)`
and differentiable in `y` with bounded derivatives, and let the variation terms `-X_{δKᵢ}(w)` lie in
`Lᵖ`. If `w` solves the Floer equation, `F(w) = 0` almost everywhere, then `(x, c)` is a zero of
the family section exactly when `u = w + ξ` is a weak solution of the Floer equation of the
perturbation `K_s + ∑ cᵢ δKᵢ`, with the weak derivatives `ξ_s`, `ξ_t` of `ξ`. -/
theorem floerFamilySection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGᵢc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGᵢ : ∀ i z y, HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z)
      (G'ᵢ i z y) y) (hGᵢ'K : ∀ i z y, ‖G'ᵢ i z y‖ ≤ Lᵢ i)
    (hv : ∀ i, MemLp (fun z ↦ -ω.hamiltonianVectorField (δK i z) (w z)) p μ)
    (hF : ω.floerOperator J Ks Kt w =ᵐ[μ] 0) (x : X) (c : ι → ℝ) :
    ω.floerFamilySection e J Ks Kt δK w (x, c) = 0 ↔ ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (fun y ↦ Ks z y + ∑ i, c i * δK i z y) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0 := by
  have hc : ∑ i, c i • ω.floerVariationTerm p μ (δK i) w =ᵐ[μ]
      ω.floerOperator J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w := by
    have hall : ∀ᵐ z ∂μ, ∀ i, (⇑(c i • ω.floerVariationTerm p μ (δK i) w)) z =
        c i • -ω.hamiltonianVectorField (δK i z) (w z) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (c i) (ω.floerVariationTerm p μ (δK i) w),
        coeFn_floerVariationTerm (hv i)] with z h₁ h₂
      rw [h₁, Pi.smul_apply, h₂]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ c i • ω.floerVariationTerm p μ (δK i) w,
      hall, hF] with z h₁ h₂ h₃
    rw [h₁, Finset.sum_apply]
    simp only [h₂]
    rw [Pi.zero_apply, floerOperator_def] at h₃
    rw [floerOperator_def, hamiltonianVectorField_add_sum_mul c (hKs z (w z)) fun i ↦ hδK i z (w z)]
    calc ∑ i, c i • -ω.hamiltonianVectorField (δK i z) (w z)
        = 0 - ∑ i, c i • ω.hamiltonianVectorField (δK i z) (w z) := by
          simp only [smul_neg, Finset.sum_neg_distrib, zero_sub]
      _ = _ := by rw [← h₃]; abel
  rw [floerFamilySection_def]
  exact add_floerSection_eq_zero_iff he hJc (continuous_floerZerothOrder_family hKs hδK hGc hGᵢc c)
    hw hwB hJC hJL (lipschitzWith_floerZerothOrder_family hKs hδK hG hG'K hGᵢ hGᵢ'K c) hc x

end Affine

/-! ### The universal linearized operator and local transversality on the cylinder -/

section Cylinder

open CylinderSobolev StripSobolev

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {δK : ι → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
  {G' : ℝ × ℝ → V → V →L[ℝ] V} {G'ᵢ : ι → ℝ × ℝ → V → V →L[ℝ] V} {K L : ℝ≥0} {Lᵢ : ι → ℝ≥0}
  {B C : ℝ}

variable (ω p δK w) in
/-- The combination `c ↦ -∑ cᵢ X_{δKᵢ}(w)` of the variation terms, as a continuous linear map
`ℝ^ι → Lᵖ(ℝ × S¹, V)`: the parameter part of the universal linearized operator. -/
def floerVariationMap : (ι → ℝ) →L[ℝ] Lp V p stripMeasure :=
  LinearMap.toContinuousLinearMap
    (Fintype.linearCombination ℝ fun i ↦ ω.floerVariationTerm p stripMeasure (δK i) w)

/-- The variation map sends `c` to `∑ cᵢ X_{δKᵢ}(w)` read in `Lᵖ`. -/
@[simp]
theorem floerVariationMap_apply (c : ι → ℝ) :
    ω.floerVariationMap p δK w c = ∑ i, c i • ω.floerVariationTerm p stripMeasure (δK i) w := by
  simp [floerVariationMap, Fintype.linearCombination_apply]

/-- The range of the variation map is the span of the variation terms. -/
theorem range_floerVariationMap :
    (ω.floerVariationMap p δK w).range =
      Submodule.span ℝ (Set.range fun i ↦ ω.floerVariationTerm p stripMeasure (δK i) w) := by
  rw [floerVariationMap, LinearMap.coe_toContinuousLinearMap]
  exact Fintype.range_linearCombination ℝ _

/-- **The derivative of the family section is the universal linearized operator.** Let `2 < p < ∞`.
Under the hypotheses of `TauCeti.SymplecticForm.contDiff_floerFamilySection` on `W^{1,p}` of the
cylinder, with the Hamiltonian vector fields of `K_s` and `K_t` differentiable at the values of `w`,
the family section around `w` is strictly differentiable at `(0, 0)`, with derivative the universal
linearized operator `(ξ, c) ↦ D_w ξ - ∑ cᵢ X_{δKᵢ}(w)`: the coproduct of the Sobolev realization
`D_w` of the linearized Floer operator (`TauCeti.SymplecticForm.floerSobolevOperator`) and of the
variation map. -/
theorem hasStrictFDerivAt_floerFamilySection_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGᵢc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGᵢ'c : ∀ i, Continuous (uncurry (G'ᵢ i))) (hw : AEStronglyMeasurable w stripMeasure)
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGᵢ : ∀ i z y, HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z)
      (G'ᵢ i z y) y) (hGᵢ'K : ∀ i z y, ‖G'ᵢ i z y‖ ≤ Lᵢ i)
    (hGᵢ'u : ∀ i, UniformEquicontinuous (G'ᵢ i))
    (hKsX : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKtX : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasStrictFDerivAt (ω.floerFamilySection (continuousValue p) J Ks Kt δK w)
      ((ω.floerSobolevOperator p J Ks Kt w).coprod (ω.floerVariationMap p δK w)) (0, 0) := by
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  set S := ω.floerSection (continuousValue p) J Ks Kt w
  set Sᵢ := fun i ↦ ω.floerSection (continuousValue p) J (fun z y ↦ Ks z y + δK i z y) Kt w
  have hS : HasStrictFDerivAt S (ω.floerSobolevOperator p J Ks Kt w) 0 :=
    hasStrictFDerivAt_floerSection_zero hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K
      hG'u hKsX hKtX
  have hSᵢ (i : ι) : HasStrictFDerivAt (Sᵢ i) (fderiv ℝ (Sᵢ i) 0) 0 := by
    have h := contDiff_floerSection he hJc (hGᵢc i) hJ'c (hGᵢ'c i) hw hwB hJC hJ hJ'K hJ'u (hGᵢ i)
      (hGᵢ'K i) (hGᵢ'u i)
    exact h.contDiffAt.hasStrictFDerivAt (h.differentiable one_ne_zero 0).hasFDerivAt one_ne_zero
  have heq : ω.floerFamilySection (continuousValue p) J Ks Kt δK w = fun xc ↦
      ω.floerVariationMap p δK w xc.2 + (S xc.1 + ∑ i, xc.2 i • (Sᵢ i xc.1 - S xc.1)) := by
    funext xc
    rw [floerFamilySection, floerVariationMap_apply, floerSection_family_eq he hJc hGc hGᵢc hw hwB
      hJC hJL hKs hδK hG hG'K hGᵢ hGᵢ'K]
  -- each term `cᵢ • (Sᵢ x - S x)` has derivative `0` at `(0, 0)`, where both factors vanish
  have hterm (i : ι) : HasStrictFDerivAt
      (fun xc : CylinderSobolev.W1p V p × (ι → ℝ) ↦ xc.2 i • (Sᵢ i xc.1 - S xc.1))
      (0 : CylinderSobolev.W1p V p × (ι → ℝ) →L[ℝ] Lp V p stripMeasure) (0, 0) := by
    have hc : HasStrictFDerivAt (fun xc : CylinderSobolev.W1p V p × (ι → ℝ) ↦ xc.2 i)
        ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ (CylinderSobolev.W1p V p) (ι → ℝ))) (0, 0) :=
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (CylinderSobolev.W1p V p) (ι → ℝ))).hasStrictFDerivAt
    have hf : HasStrictFDerivAt (fun xc : CylinderSobolev.W1p V p × (ι → ℝ) ↦ Sᵢ i xc.1 - S xc.1)
        ((fderiv ℝ (Sᵢ i) 0 - ω.floerSobolevOperator p J Ks Kt w).comp
          (ContinuousLinearMap.fst ℝ (CylinderSobolev.W1p V p) (ι → ℝ))) (0, 0) :=
      ((hSᵢ i).sub hS).comp (0, 0)
        (ContinuousLinearMap.fst ℝ (CylinderSobolev.W1p V p) (ι → ℝ)).hasStrictFDerivAt
    have h := hc.smul hf
    have h0 : Sᵢ i 0 - S 0 = 0 := by simp only [Sᵢ, S, floerSection_zero, sub_zero]
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun xc ↦ ?_
    simp [h0]
  rw [heq]
  convert ((ω.floerVariationMap p δK w).comp
    (ContinuousLinearMap.snd ℝ (CylinderSobolev.W1p V p) (ι → ℝ))).hasStrictFDerivAt.add
      ((hS.comp (0, 0)
        (ContinuousLinearMap.fst ℝ (CylinderSobolev.W1p V p) (ι → ℝ)).hasStrictFDerivAt).add
          (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i))
    using 1
  · rfl
  · refine ContinuousLinearMap.ext fun xc ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Finset.sum_const_zero, add_zero]
    exact add_comm _ _

/-- **Local parametric transversality for Floer cylinders of index at most `0`.** Let `2 < p < ∞`,
and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerFamilySection_zero`. Suppose that the Sobolev
realization `D_w` of the linearized Floer operator along `w` is Fredholm of index at most `0`, and
that its range and the variation terms `-X_{δKᵢ}(w)` span `Lᵖ`. Then there are a neighbourhood `Q`
of `(0, 0)` in `W^{1,p} × ℝ^ι` and a nowhere dense set `N` of parameters such that, for every
parameter `c ∉ N`, the derivative of the family section in the map direction is onto at every zero
`(x, c)` in `Q`. When `w` solves the Floer equation these zeros are the weak solutions `w + ξ` of
the Floer equation of the perturbation `K_s + ∑ cᵢ δKᵢ`
(`TauCeti.SymplecticForm.floerFamilySection_eq_zero_iff`): off a nowhere dense set of parameters,
all of them near `w` are cut out transversally. -/
theorem exists_mem_nhds_isNowhereDense_not_surjective_floerFamilySection (hp : 2 < p)
    (hpt : p ≠ ∞)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGᵢc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGᵢ'c : ∀ i, Continuous (uncurry (G'ᵢ i))) (hw : AEStronglyMeasurable w stripMeasure)
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hKs : ∀ z y, DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i z y, DifferentiableAt ℝ (δK i z) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGᵢ : ∀ i z y, HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z)
      (G'ᵢ i z y) y) (hGᵢ'K : ∀ i z y, ‖G'ᵢ i z y‖ ≤ Lᵢ i)
    (hGᵢ'u : ∀ i, UniformEquicontinuous (G'ᵢ i))
    (hKsX : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKtX : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hD : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hind : (ω.floerSobolevOperator p J Ks Kt w).index ≤ 0)
    (hspan : (ω.floerSobolevOperator p J Ks Kt w).range ⊔
      Submodule.span ℝ (Set.range fun i ↦ ω.floerVariationTerm p stripMeasure (δK i) w) = ⊤) :
    ∃ Q ∈ 𝓝 ((0, 0) : CylinderSobolev.W1p V p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ Q → ω.floerFamilySection (continuousValue p) J Ks Kt δK w (x, c) = 0 →
        c ∉ N → Surjective
          (fderiv ℝ (fun x ↦ ω.floerFamilySection (continuousValue p) J Ks Kt δK w (x, c)) x) := by
  set f := ω.floerFamilySection (continuousValue p) J Ks Kt δK w
  have hf : ContDiff ℝ 1 f := contDiff_floerFamilySection (fst_ae_eq_continuousValue hp hpt) hJc
    hGc hGᵢc hJ'c hG'c hGᵢ'c hw hwB hJC hJ hJ'K hJ'u hKs hδK hG hG'K hG'u hGᵢ hGᵢ'K hGᵢ'u
  have hfd : fderiv ℝ f (0, 0) =
      (ω.floerSobolevOperator p J Ks Kt w).coprod (ω.floerVariationMap p δK w) :=
    (hasStrictFDerivAt_floerFamilySection_zero hp hpt hJc hGc hGᵢc hJ'c hG'c hGᵢ'c hw hwB hJC hJ
      hJ'K hJ'u hKs hδK hG hG'K hG'u hGᵢ hGᵢ'K hGᵢ'u hKsX hKtX).hasFDerivAt.fderiv
  have hinl : (fderiv ℝ f (0, 0)).comp
      (ContinuousLinearMap.inl ℝ (CylinderSobolev.W1p V p) (ι → ℝ)) =
        ω.floerSobolevOperator p J Ks Kt w := by
    rw [hfd, ContinuousLinearMap.coprod_comp_inl]
  have htotal : Surjective (fderiv ℝ f (0, 0)) := by
    rw [hfd]
    refine LinearMap.range_eq_top.mp ?_
    -- `ContinuousLinearMap.range` is the range of the underlying linear map
    change ((ω.floerSobolevOperator p J Ks Kt w).coprod (ω.floerVariationMap p δK w)).range = ⊤
    rw [ContinuousLinearMap.range_coprod, range_floerVariationMap, hspan]
  have h0 : f (0, 0) = 0 := by simp [f]
  obtain ⟨Q, hQ, N, hN, hQN⟩ := exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    (n := 1) (⟨(0, 0), h0⟩ : {z | f z = 0}) hf.contDiffAt (by rw [hinl]; exact hD) htotal
    (by rw [hinl, Int.toNat_eq_zero.2 hind]; simp)
  obtain ⟨u, hu, huQ⟩ := (mem_nhds_subtype _ _ _).1 hQ
  refine ⟨u, hu, N, hN, fun x c hxc hzero hcN ↦ ?_⟩
  have hg : HasFDerivAt f (fderiv ℝ f (x, c)) (x, c) :=
    (hf.differentiable one_ne_zero (x, c)).hasFDerivAt
  have hcomp := hg.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x c)
  -- the section at the parameter `c` is `f` composed with the inclusion `x ↦ (x, c)`
  rw [show (fun x ↦ f (x, c)) = f ∘ fun e ↦ (e, c) from rfl, hcomp.fderiv]
  by_contra hns
  exact hcN (hQN ⟨(x, c), hzero⟩ (huQ hxc) hns)

omit [Fact (1 ≤ p)] in
/-- **Hamiltonian variations are variation terms.** Every element of the Hamiltonian variations
`TauCeti.SymplecticForm.hamiltonianVariations` along `w`, the classes of the changes
`F(J, K_s + δK, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer operator for smooth compactly supported
`δK` supported in `W`, is the variation term `-X_{δK}(w)` of such a `δK`, as soon as `K_s` is
differentiable along `w`. So the finitely many Hamiltonian variations of
`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top`
(in the namespace `TauCeti.SymplecticForm`) are variation terms of smooth variations of `K_s`. -/
theorem exists_eq_floerVariationTerm_of_mem_hamiltonianVariations {W : Set ((ℝ × ℝ) × V)}
    {g : Lp V p stripMeasure} (hg : g ∈ ω.hamiltonianVariations J Ks Kt w p W)
    (hKs : ∀ z, DifferentiableAt ℝ (Ks z) (w z)) :
    ∃ δK : ℝ × ℝ → V → ℝ, ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) ∧ HasCompactSupport (uncurry δK) ∧
      tsupport (uncurry δK) ⊆ W ∧ g = ω.floerVariationTerm p stripMeasure δK w := by
  obtain ⟨δK, hδK, hc, hW, hg⟩ := mem_hamiltonianVariations.1 hg
  have hd (z : ℝ × ℝ) : DifferentiableAt ℝ (δK z) (w z) :=
    ((hδK.differentiable (by simp)) (z, w z)).comp (w z)
      ((differentiableAt_const z).prodMk differentiableAt_id)
  have hpt (z : ℝ × ℝ) : ω.floerOperator J (fun z y ↦ Ks z y + δK z y) Kt w z -
      ω.floerOperator J Ks Kt w z = -ω.hamiltonianVectorField (δK z) (w z) := by
    have h := ω.floerOperator_add_const_mul_left J Ks Kt δK w z (hKs z) (hd z) 1
    simp only [one_mul, one_smul] at h
    rw [h, sub_sub_cancel_left]
  have hg' : (g : ℝ × ℝ → V) =ᵐ[stripMeasure] fun z ↦ -ω.hamiltonianVectorField (δK z) (w z) :=
    hg.trans (Filter.Eventually.of_forall hpt)
  exact ⟨δK, hδK, hc, hW,
    Lp.ext (hg'.trans (coeFn_floerVariationTerm ((Lp.memLp g).ae_eq hg')).symm)⟩

end Cylinder

end TauCeti.SymplecticForm
