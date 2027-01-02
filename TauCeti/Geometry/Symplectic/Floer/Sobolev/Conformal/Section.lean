/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Analysis.Sobolev.QuasilinearSection
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.QuasilinearSection.Uniform
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# The Floer section on `W^{1,p}` of a conformal metric

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` open and `ρ` a conformal
weight on `U`, the conformal factor of the metric `ρ (ds² + dt²)`, such as the cylindrical metric
of a PSS plane. The Floer operator

`F(u) = ∂s u - X_{K_s}(u) + J(u) (∂t u - X_{K_t}(u)) = ∂s u + J(u) ∂t u + G(u)`

(`TauCeti.SymplecticForm.floerOperator`, with `G = TauCeti.SymplecticForm.floerZerothOrder`) is a
`(0, 1)`-form, and its pointwise norm in the metric is that of `ρ^(-1/2) F(u)`, the operator in the
orthonormal frame `ρ^(-1/2) ∂s, ρ^(-1/2) ∂t`. The `W^{1,p}` spaces of the metric,
`TauCeti.ConformalSobolev.W1p V U ρ p`, consist of the orthonormal jets
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` in `Lᵖ(U, ρ ds dt)`
(`TauCeti.ConformalSobolev.orthonormalJet`, `TauCeti.ConformalSobolev.areaMeasure`). On such a jet

`ρ^(-1/2) (F(w + ξ) - F(w)) = ρ^(-1/2) ∂s ξ + J(w + ξ) (ρ^(-1/2) ∂t w + ρ^(-1/2) ∂t ξ)
  - J(w) ρ^(-1/2) ∂t w + ρ^(-1/2) G(w + ξ) - ρ^(-1/2) G(w)`,

which is the quasilinear section `TauCeti.quasilinearSection` with first-order coefficient `J`,
zeroth-order coefficient `ρ^(-1/2) G` (`TauCeti.SymplecticForm.floerConformalZerothOrder`) and
`b = ρ^(-1/2) ∂t w`. This file studies this **conformal Floer section**,
`TauCeti.SymplecticForm.floerConformalSection`, the map to which the implicit function and
Sard–Smale theorems are applied for Floer solutions on surfaces with cylindrical ends.

* **The zeroth-order term.** In the orthonormal frame it is `ρ^(-1/2) G`
  (`TauCeti.SymplecticForm.floerConformalZerothOrder`). It is as regular as `G` where `ρ` is
  positive and equally regular
  (`TauCeti.SymplecticForm.contDiffOn_uncurry_floerConformalZerothOrder`), and like `G` it is
  affine in the perturbation `K_s`, for functions differentiable in the value: a variation `δK`
  changes it by `-ρ^(-1/2) X_{δK}` (`TauCeti.SymplecticForm.floerConformalZerothOrder_add_apply`,
  `TauCeti.SymplecticForm.floerConformalZerothOrder_add_sum_mul`). For Hamiltonians multiplied by a
  function `χ` of the target it vanishes off the support of `χ`
  (`TauCeti.SymplecticForm.floerConformalZerothOrder_mul_eq_zero`), and where both Hamiltonians are
  multiples of one function it is computed by
  `TauCeti.SymplecticForm.floerConformalZerothOrder_eq_of_eq_const_mul`.
* **The section.** It is defined on any space `X` of `Lᵖ(μ)` jets whose values have continuous
  representatives `e`, as `TauCeti.SymplecticForm.floerSection` is, and for the flat weight `ρ = 1`
  it is that section (`TauCeti.SymplecticForm.floerConformalSection_one`). Under bounds on the
  coefficients its pointwise formula holds
  (`TauCeti.SymplecticForm.floerConformalSection_apply_ae`), and on the orthonormal jet of a
  differentiable section `ξ` it is `ρ^(-1/2) (F(w + ξ) - F(w))`
  (`TauCeti.SymplecticForm.floerConformalSection_ae_eq_of_ae_eq_orthonormalJet`). The zeros of the
  section plus a class `c` of `ρ^(-1/2) F(w)` are the solutions of the Floer equation in jet form,
  with the pointwise derivative `fderiv ℝ w` of the reference map and the jet components of `ξ`
  (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`); without any
  integrability of the defect, they are the points where the section is `-ρ^(-1/2) F(w)`
  (`TauCeti.SymplecticForm.floerConformalSection_ae_eq_neg_iff`). These are identities in the
  components only: they make `w + ξ` a weak solution once `fderiv ℝ w` is the weak derivative of
  `w`, for instance for `w` continuously differentiable on `U`, which is not assumed here, and the
  jet components of `x` are the orthonormal weak derivatives of its value `e x`, as on
  `TauCeti.ConformalSobolev.W1p`; a general `X` need not consist of such jets. The section only
  depends on `w` and `∂t w` almost everywhere
  (`TauCeti.SymplecticForm.floerConformalSection_congr_ae`). Changing `w` on a closed null set,
  such as the punctures of a pair of pants, leaves both unchanged almost everywhere, so it does not
  change the section.
* **Regularity.** For coefficients with bounded, uniformly continuous derivatives in the value, the
  section is strictly differentiable, with derivative the linearization
  `TauCeti.quasilinearLinearization` of its coefficients
  (`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`), hence `C¹`; with bounded,
  uniformly continuous second derivatives it is `C²`
  (`TauCeti.SymplecticForm.contDiff_two_floerConformalSection`). For coefficients that are uniformly
  `C^(n+1)` in the value over `U` it is `C^(n+1)`
  (`TauCeti.SymplecticForm.contDiff_floerConformalSection_of_isUniformlyContDiffOn`); there the
  bounds are needed over `U` only.
* **Variations.** For a jointly `C²` variation `δK` with compact support over `U`, the change
  `-ρ^(-1/2) X_{δK}` of the zeroth-order term is continuous on `U × V`
  (`TauCeti.SymplecticForm.continuousOn_floerConformalZerothOrder_add`), and its target
  derivative `-ρ^(-1/2) dX_{δK}` is continuous with compact support
  (`TauCeti.SymplecticForm.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField`), hence bounded
  and uniformly equicontinuous in the target. So the variation keeps the controls on the
  coefficients under which the section is `C¹`
  (`TauCeti.SymplecticForm.exists_hasFDerivAt_floerConformalZerothOrder_add`,
  `TauCeti.SymplecticForm.contDiff_floerConformalSection_add`). For a jointly `C³` variation the
  second target derivative `-ρ^(-1/2) d²X_{δK}` is continuous with compact support as well, so
  the variation keeps the controls under which the section is `C²`
  (`TauCeti.SymplecticForm.contDiff_two_floerConformalSection_add`; on the cylinder,
  `TauCeti.SymplecticForm.contDiff_two_floerSection_add`).
* **The derivative is the linearized operator.** The `W^{1,p}` realization of the linearized Floer
  operator `D_u ξ = ∂s ξ + J(u) ∂t ξ + C ξ` acts on orthonormal jets through the same coefficient
  field `(a, b, c) ↦ b + J(u) c + ρ^(-1/2) C a` as the `W^{1,2}` realization on the jets
  `(√ρ ξ, ∂s ξ, ∂t ξ)` (`TauCeti.SymplecticForm.floerConformalJetCoeff`): on the orthonormal jet of
  `ξ` this field is `ρ^(-1/2) D_u ξ`
  (`TauCeti.SymplecticForm.floerConformalJetCoeff_orthonormalJet`). The realization
  `TauCeti.SymplecticForm.floerConformalW1pOperator` from `W^{1,p}_0(U, V)` to `Lᵖ(U, ρ ds dt)` is
  therefore `ξ ↦ ρ^(-1/2) D_u ξ` on test sections
  (`TauCeti.SymplecticForm.floerConformalW1pOperator_toW1p_ae_eq`), whose norm is the `Lᵖ` norm of
  `D_u ξ` in the metric. For `2 < p < ∞` and a weight of bounded geometry, with `e` the Sobolev
  embedding `TauCeti.ConformalSobolev.continuousValue`, the linearization of the coefficients at
  `x₀` is this realization along `u₀ = w + ξ₀`
  (`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerConformalW1pOperator`), so it is the
  strict derivative of the conformal Floer section
  (`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator`), and
  at the reference map it is `D_w`
  (`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`).
* **Locality in the data.** Data that agree near the values of `u` have the same realization along
  `u` (`TauCeti.SymplecticForm.floerConformalW1pOperator_congr_data_of_eventuallyEq`).

The coefficients here are asked to be jointly continuous in `(z, y)` only on `U × V`, for a set `U`
carrying almost all of the measure, as in `TauCeti.quasilinearSection`. On `W^{1,p}_0(U, V)` the
area measure is carried by the domain `U` of the weight
(`TauCeti.ConformalSobolev.ae_areaMeasure_mem`), so there no continuity in `z` is asked of the
coefficients off `U`. Their uniform bounds and their regularity in the value `y` can still be
required at every `z`, as in `TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`;
coefficients given on `U` only have to be extended with these properties. In
`TauCeti.SymplecticForm.contDiff_floerConformalSection_of_isUniformlyContDiffOn` nothing is asked
off `U`. The zeroth-order term `ρ^(-1/2) G` is continuous on `U × V` whenever `G` is, since a
weight is continuous and positive on `U`
(`TauCeti.SymplecticForm.continuousOn_floerConformalZerothOrder`). This covers weights that are
not continuous on the whole plane, such as the cylindrical weight of the pair of pants, which has
bounded geometry on `ℂ ∖ {0, 1}` (`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`) and takes
the junk value of the inverse at the punctures, as well as the cylindrical weight of a PSS plane
(`TauCeti.Floer.PSSPlane.hasBoundedGeometry_cylindricalWeight`). The reference map is still asked
to have `ρ^(-1/2) ∂t w` bounded at every point, except in
`TauCeti.SymplecticForm.contDiff_floerConformalSection_of_isUniformlyContDiffOn`, which needs the
bound on `U` only.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Proposition 3.5.3, on the nonlinear Cauchy–Riemann operator as a section in `W^{1,p}` charts
  and its linearization, and Appendix B, on Sobolev spaces on Riemann surfaces with cylindrical
  ends.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  Fredholm setting of the perturbed planes of the PSS maps.
-/

public section

noncomputable section

open MeasureTheory Function ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The zeroth-order term in the orthonormal frame -/

/-- The zeroth-order term `ρ(z)^(-1/2) G(z, y)` of the Floer operator in the orthonormal frame of
the conformal metric `ρ (ds² + dt²)`, where `G = -X_{K_s} - J X_{K_t}` is
`TauCeti.SymplecticForm.floerZerothOrder`. -/
def floerConformalZerothOrder (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ) (y : V) : V :=
  (√(ρ z))⁻¹ • ω.floerZerothOrder J Ks Kt z y

/-- The definition of the zeroth-order term of the Floer operator in the orthonormal frame. -/
theorem floerConformalZerothOrder_def (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ) (y : V) :
    ω.floerConformalZerothOrder ρ J Ks Kt z y = (√(ρ z))⁻¹ • ω.floerZerothOrder J Ks Kt z y :=
  (rfl)

/-- If the Hamiltonians `K_s(z) = a k` and `K_t(z) = b k` at `z` are multiples of one function `k`,
the zeroth-order term in the orthonormal frame is `-(ρ^(-1/2) a) X_k - J ((ρ^(-1/2) b) X_k)`. For
instance, this holds on a cylindrical end, where the perturbation is `H(t) dt` and `a`, `b` are the
components of `dt`. -/
theorem floerConformalZerothOrder_eq_of_eq_const_mul (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks Kt : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ} {a b : ℝ} {k : V → ℝ}
    (hs : Ks z = fun y ↦ a * k y) (ht : Kt z = fun y ↦ b * k y) (y : V) :
    ω.floerConformalZerothOrder ρ J Ks Kt z y =
      -(((√(ρ z))⁻¹ * a) • ω.hamiltonianVectorField k y) -
        J z y (((√(ρ z))⁻¹ * b) • ω.hamiltonianVectorField k y) := by
  simp only [floerConformalZerothOrder_def, floerZerothOrder_def, hs, ht,
    hamiltonianVectorField_const_mul, smul_sub, smul_neg, map_smul]
  module

/-- The zeroth-order term in the orthonormal frame, for Hamiltonians multiplied by a function `χ` of
the target point, vanishes off the support of `χ`. -/
theorem floerConformalZerothOrder_mul_eq_zero (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (z : ℝ × ℝ) {χ : V → ℝ} {y : V}
    (hy : y ∉ tsupport χ) :
    ω.floerConformalZerothOrder ρ J (fun z y ↦ χ y * Ks z y) (fun z y ↦ χ y * Kt z y) z y = 0 := by
  have hX (k : V → ℝ) : ω.hamiltonianVectorField (fun y ↦ χ y * k y) y = 0 :=
    ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_mul_subset_left h)
  simp only [floerConformalZerothOrder_def, floerZerothOrder_def, hX, map_zero, neg_zero, sub_zero,
    smul_zero]

/-- The derivative in the value of the zeroth-order term in the orthonormal frame is `ρ^(-1/2)`
times that of `G = -X_{K_s} - J X_{K_t}`. -/
theorem hasFDerivAt_floerConformalZerothOrder (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ} {y : V} {G' : V →L[ℝ] V}
    (hG : HasFDerivAt (ω.floerZerothOrder J Ks Kt z) G' y) :
    HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) ((√(ρ z))⁻¹ • G') y :=
  hG.const_smul _

/-- For the flat weight `ρ = 1`, the zeroth-order term in the orthonormal frame is
`G = -X_{K_s} - J X_{K_t}`. -/
@[simp]
theorem floerConformalZerothOrder_one (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) :
    ω.floerConformalZerothOrder (fun _ ↦ 1) J Ks Kt = ω.floerZerothOrder J Ks Kt := by
  ext z y
  rw [floerConformalZerothOrder_def, Real.sqrt_one, inv_one, one_smul]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- `ρ^(-1/2)` is continuous on `U × V` if `ρ` is continuous and positive on `U`. -/
private theorem continuousOn_inv_sqrt_fst {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hρc : ContinuousOn ρ U) (hρ : ∀ z ∈ U, 0 < ρ z) :
    ContinuousOn (fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹) (U ×ˢ Set.univ) :=
  (hρc.comp continuousOn_fst fun _ (hq : _ ∈ U ×ˢ Set.univ) ↦ hq.1).sqrt.inv₀
    fun _ hq ↦ (Real.sqrt_pos.2 (hρ _ hq.1)).ne'

/-- If the weight `ρ` is continuous and positive on `U`, as a conformal weight on `U` is, the
zeroth-order term `ρ^(-1/2) G` in the orthonormal frame is continuous in `(z, y)` on `U × V`
whenever `G = -X_{K_s} - J X_{K_t}` is. -/
theorem continuousOn_floerConformalZerothOrder (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    {ρ : ℝ × ℝ → ℝ} (hρc : ContinuousOn ρ U) (hρ : ∀ z ∈ U, 0 < ρ z)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hG : ContinuousOn (uncurry (ω.floerZerothOrder J Ks Kt)) (U ×ˢ Set.univ)) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ) := by
  exact ((continuousOn_inv_sqrt_fst hρc hρ).smul hG).congr fun q _ ↦
    ω.floerConformalZerothOrder_def ρ J Ks Kt q.1 q.2

/-- On an open set `U` on which the weight `ρ` is positive and of class `Cⁿ`, the zeroth-order term
`ρ^(-1/2) G` in the orthonormal frame is of class `Cⁿ` in `(z, y)` on `U × V` for structures `J` of
class `Cⁿ` and Hamiltonians `K_s`, `K_t` of class `Cⁿ⁺¹`. -/
theorem contDiffOn_uncurry_floerConformalZerothOrder (ω : SymplecticForm V) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hρc : ContDiffOn ℝ n ρ U)
    (hρ : ∀ z ∈ U, 0 < ρ z) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ContDiffOn ℝ n (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (n + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (n + 1) (uncurry Kt) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ n (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ) := by
  have hr : ContDiffOn ℝ n (fun z ↦ (√(ρ z))⁻¹) U :=
    (hρc.sqrt fun z hz ↦ (hρ z hz).ne').inv fun z hz ↦ (Real.sqrt_pos.2 (hρ z hz)).ne'
  exact ((hr.comp contDiffOn_fst fun _ (hq : _ ∈ U ×ˢ Set.univ) ↦ hq.1).smul
    (ω.contDiffOn_uncurry_floerZerothOrder hU hJ hKs hKt)).congr fun q _ ↦
      ω.floerConformalZerothOrder_def ρ J Ks Kt q.1 q.2

/-- For a positive weight `ρ` of class `Cⁿ` on the whole plane, the zeroth-order term `ρ^(-1/2) G`
in the orthonormal frame is of class `Cⁿ` in `(z, y)` for structures `J` of class `Cⁿ` and
Hamiltonians `K_s`, `K_t` of class `Cⁿ⁺¹`. -/
theorem contDiff_uncurry_floerConformalZerothOrder (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    {n : WithTop ℕ∞} (hρc : ContDiff ℝ n ρ) (hρ : ∀ z, 0 < ρ z) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} (hJ : ContDiff ℝ n (uncurry J))
    (hKs : ContDiff ℝ (n + 1) (uncurry Ks)) (hKt : ContDiff ℝ (n + 1) (uncurry Kt)) :
    ContDiff ℝ n (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) := by
  have h := ω.contDiffOn_uncurry_floerConformalZerothOrder isOpen_univ hρc.contDiffOn
    (fun z _ ↦ hρ z) hJ.contDiffOn hKs.contDiffOn hKt.contDiffOn
  rwa [Set.univ_prod_univ, contDiffOn_univ] at h

/-- **The zeroth-order term and the derivatives of the data in the target point are continuous on
an open set.** For a weight `ρ` continuous and positive on an open set `U`, structures `J` of class
`C¹` and Hamiltonians `K_s`, `K_t` of class `C²` on `U × V`, the zeroth-order term `ρ^(-1/2) G` in
the orthonormal frame and the derivatives `J'` of `J` and `G'` of that term, in the target point,
are continuous jointly in the domain and the target point on `U × V`: the term is `ρ^(-1/2)` times
the `C¹` unweighted term `G`, `J'` is the derivative of the `y`-slices of the `C¹` map `J`, and
`G'` is `ρ^(-1/2)` times that of `G`. -/
theorem continuousOn_fderiv_structure_and_floerConformalZerothOrder (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} (hρc : ContinuousOn ρ U)
    (hρ : ∀ z ∈ U, 0 < ρ z) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ1 : ContDiffOn ℝ 1 (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) (U ×ˢ Set.univ)) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJ : ∀ z ∈ U, ∀ y, HasFDerivAt (J z) (J' z y) y)
    (hG : ∀ z ∈ U, ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ) ∧
      ContinuousOn (uncurry J') (U ×ˢ Set.univ) ∧ ContinuousOn (uncurry G') (U ×ˢ Set.univ) := by
  have hW : IsOpen (U ×ˢ (Set.univ : Set V)) := hU.prod isOpen_univ
  have hG1 := ω.contDiffOn_uncurry_floerZerothOrder hU hJ1 hKs hKt
  refine ⟨ω.continuousOn_floerConformalZerothOrder hρc hρ hG1.continuousOn, ?_⟩
  -- `ContDiffOn.fderiv_right` asks for smoothness of order `n + 1`; restate `C¹` with `n = 0`.
  have hJ1' : ContDiffOn ℝ (0 + 1) (uncurry J) (U ×ˢ Set.univ) := by rwa [zero_add]
  have hG1' : ContDiffOn ℝ (0 + 1) (uncurry (ω.floerZerothOrder J Ks Kt)) (U ×ˢ Set.univ) := by
    rwa [zero_add]
  refine ⟨((hJ1'.fderiv_right isOpen_univ).continuousOn).congr
    fun q hq ↦ (hJ q.1 hq.1 q.2).fderiv.symm, ?_⟩
  refine ((continuousOn_inv_sqrt_fst hρc hρ).smul
    (hG1'.fderiv_right isOpen_univ).continuousOn).congr fun q hq ↦ ?_
  -- The `y`-slice of the `C¹` unweighted term `G` through `q` is differentiable.
  have h := ((hG1.differentiableOn one_ne_zero q hq).differentiableAt
    (hW.mem_nhds hq)).comp q.2 (differentiableAt_const q.1 |>.prodMk differentiableAt_id)
  exact (hG q.1 hq.1 q.2).unique (ω.hasFDerivAt_floerConformalZerothOrder ρ h.hasFDerivAt)

/-- **The zeroth-order term and the derivatives of the data in the target point are continuous.**
For a continuous positive weight `ρ`, structures `J` of class `C¹` and Hamiltonians `K_s`, `K_t` of
class `C²`, the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame and the derivatives `J'` of
`J` and `G'` of that term, in the target point, are continuous jointly in the domain and the target
point: the term is `ρ^(-1/2)` times the `C¹` unweighted term `G`, `J'` is the derivative of the
`y`-slices of the `C¹` map `J`, and `G'` is `ρ^(-1/2)` times that of `G`. -/
theorem continuous_fderiv_structure_and_floerConformalZerothOrder (ω : SymplecticForm V)
    {ρ : ℝ × ℝ → ℝ} (hρc : Continuous ρ) (hρ : ∀ z, 0 < ρ z) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} (hJ1 : ContDiff ℝ 1 (uncurry J)) (hKs : ContDiff ℝ 2 (uncurry Ks))
    (hKt : ContDiff ℝ 2 (uncurry Kt)) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y) :
    Continuous (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) ∧ Continuous (uncurry J') ∧
      Continuous (uncurry G') := by
  have h := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder isOpen_univ
    hρc.continuousOn (fun z _ ↦ hρ z) hJ1.contDiffOn hKs.contDiffOn hKt.contDiffOn
    (fun z _ ↦ hJ z) (fun z _ ↦ hG z)
  rw [Set.univ_prod_univ] at h
  exact ⟨continuousOn_univ.1 h.1, continuousOn_univ.1 h.2.1, continuousOn_univ.1 h.2.2⟩

/-- Where `K_s(z)` and `δK(z)` are differentiable in the target point, adding the variation `δK` to
`K_s` changes the zeroth-order term `ρ^(-1/2) G` of the Floer operator in the orthonormal frame by
`-ρ^(-1/2) X_{δK}`. -/
theorem floerConformalZerothOrder_add_apply (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks : ℝ × ℝ → V → ℝ} (Kt : ℝ × ℝ → V → ℝ)
    {δK : ℝ × ℝ → V → ℝ} {z : ℝ × ℝ} {y : V} (hKs : DifferentiableAt ℝ (Ks z) y)
    (hδK : DifferentiableAt ℝ (δK z) y) :
    ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z y =
      ω.floerConformalZerothOrder ρ J Ks Kt z y -
        (√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) y := by
  rw [floerConformalZerothOrder_def, floerConformalZerothOrder_def,
    ω.floerZerothOrder_add_apply J Kt hKs hδK, smul_sub]

/-- **The zeroth-order term in the orthonormal frame is affine in the perturbation.** For
variations `δKᵢ` of `K_s` and weights `cᵢ`, where `K_s(z)` and the `δKᵢ(z)` are differentiable in
the target point, the zeroth-order term `ρ^(-1/2) G` of the data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is that
of `(J, K_s, K_t)` plus `∑ cᵢ` times the changes caused by the single variations. -/
theorem floerConformalZerothOrder_add_sum_mul {ι : Type*} [Fintype ι] (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) {Ks : ℝ × ℝ → V → ℝ} (Kt : ℝ × ℝ → V → ℝ)
    {δK : ι → ℝ × ℝ → V → ℝ} (c : ι → ℝ) {z : ℝ × ℝ} {y : V}
    (hKs : DifferentiableAt ℝ (Ks z) y) (hδK : ∀ i, DifferentiableAt ℝ (δK i z) y) :
    ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt z y =
      ω.floerConformalZerothOrder ρ J Ks Kt z y + ∑ i, c i •
        (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z y -
          ω.floerConformalZerothOrder ρ J Ks Kt z y) := by
  simp only [floerConformalZerothOrder_def, ω.floerZerothOrder_add_sum_mul J Kt c hKs hδK,
    smul_add, Finset.smul_sum, ← smul_sub, smul_comm (√(ρ z))⁻¹ (c _)]

/-! ### Variations in the orthonormal frame -/

section Variation

variable {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt δK : ℝ × ℝ → V → ℝ}

/-- **The zeroth-order term of a variation in the orthonormal frame is continuous.** For a
conformal weight `ρ` on `U`, if the zeroth-order term `ρ^(-1/2) G` of `(J, K_s, K_t)` in the
orthonormal frame is continuous on `U × V` and `K_s(z)` is differentiable, then so is the
zeroth-order term `ρ^(-1/2) (G - X_{δK})` of `(J, K_s + δK, K_t)`, for a jointly `C¹`
variation `δK`. -/
theorem continuousOn_floerConformalZerothOrder_add (hρ : IsWeight U ρ)
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 1 (uncurry δK)) :
    ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt))
      (U ×ˢ Set.univ) := by
  have hX : Continuous fun q : (ℝ × ℝ) × V ↦ ω.hamiltonianVectorField (δK q.1) q.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (by simpa using hδK)).continuous
  refine (hGc.sub ((continuousOn_inv_sqrt_fst hρ.continuousOn hρ.pos).smul
    hX.continuousOn)).congr fun q _ ↦ ?_
  exact ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs q.1 q.2)
    (((hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) q.2)

/-- **The target derivative of the zeroth-order term of a variation in the orthonormal frame.** If
the zeroth-order term `ρ^(-1/2) G` of `(J, K_s, K_t)` in the orthonormal frame has the target
derivative `G'(y)` at every `y` and `K_s(z)` is differentiable, then for a jointly `C²` variation
`δK` the zeroth-order term of `(J, K_s + δK, K_t)` has the target derivative
`G'(y) - ρ(z)^(-1/2) dX_{δK(z)}(y)`. -/
theorem hasFDerivAt_floerConformalZerothOrder_add {G' : V → V →L[ℝ] V} {z : ℝ × ℝ}
    (hG : ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' y) y)
    (hKs : Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 2 (uncurry δK)) (y : V) :
    HasFDerivAt (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z)
      (G' y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y) y := by
  have hX := ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hδK z
  have hδKz : Differentiable ℝ (δK z) :=
    (hδK.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have heq : ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z =
      fun y ↦ ω.floerConformalZerothOrder ρ J Ks Kt z y -
        (√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK z) y :=
    funext fun y ↦ ω.floerConformalZerothOrder_add_apply ρ J Kt (hKs y) (hδKz y)
  rw [heq]
  exact (hG y).sub ((hX y).hasFDerivAt.const_smul _)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A continuous family `F` on `(ℝ × ℝ) × V` whose support lies over `U`, multiplied by
`ρ(z)^(-1/2)` for a conformal weight `ρ` on `U`, is continuous on all of `(ℝ × ℝ) × V`: it is
continuous over `U`, where `ρ` is positive, and vanishes off the support of `F`. -/
private theorem continuous_inv_sqrt_smul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hρ : IsWeight U ρ) {F : (ℝ × ℝ) × V → E} (hF : Continuous F)
    (hFU : tsupport F ⊆ U ×ˢ Set.univ) :
    Continuous fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹ • F q :=
  ContinuousOn.continuous_of_tsupport_subset
    ((continuousOn_inv_sqrt_fst hρ.continuousOn hρ.pos).smul hF.continuousOn)
    (hρ.isOpen.prod isOpen_univ) ((tsupport_smul_subset_right _ _).trans hFU)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A continuous family `F` on `(ℝ × ℝ) × V` with compact support lying over `U`, multiplied by
`ρ(z)^(-1/2)` for a conformal weight `ρ` on `U`, is bounded uniformly in `(z, y)`. -/
private theorem exists_bound_inv_sqrt_smul_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : IsWeight U ρ) {F : (ℝ × ℝ) × V → E}
    (hF : Continuous F) (hFc : HasCompactSupport F) (hFU : tsupport F ⊆ U ×ˢ Set.univ) :
    ∃ M : ℝ≥0, ∀ z y, ‖(√(ρ z))⁻¹ • F (z, y)‖ ≤ M := by
  obtain ⟨M, hM⟩ := Continuous.bounded_above_of_compact_support
    (continuous_inv_sqrt_smul_of_tsupport_subset hρ hF hFU)
    (hFc.smul_left (f := fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹))
  exact ⟨M.toNNReal, fun z y ↦ (hM (z, y)).trans (Real.le_coe_toNNReal M)⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A continuous family `F` on `(ℝ × ℝ) × V` with compact support lying over `U`, multiplied by
`ρ(z)^(-1/2)` for a conformal weight `ρ` on `U`, is uniformly equicontinuous in `y` over all
`z`. -/
private theorem uniformEquicontinuous_inv_sqrt_smul_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : IsWeight U ρ) {F : (ℝ × ℝ) × V → E}
    (hF : Continuous F) (hFc : HasCompactSupport F) (hFU : tsupport F ⊆ U ×ˢ Set.univ) :
    UniformEquicontinuous fun z y ↦ (√(ρ z))⁻¹ • F (z, y) :=
  UniformContinuous.uniformEquicontinuous_curry <| HasCompactSupport.uniformContinuous_of_continuous
    (hFc.smul_left (f := fun q : (ℝ × ℝ) × V ↦ (√(ρ q.1))⁻¹))
    (continuous_inv_sqrt_smul_of_tsupport_subset hρ hF hFU)

/-- **The target derivatives of a variation in the orthonormal frame are continuous.** For a
conformal weight `ρ` on `U` and a jointly `C²` family `δK` of Hamiltonians whose support lies over
`U`, the map `(z, y) ↦ ρ(z)^(-1/2) dX_{δK(z)}(y)` is continuous on all of `(ℝ × ℝ) × V`: it is
continuous over `U`, where `ρ` is positive, and vanishes off the support of `δK`. -/
theorem continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    Continuous fun q : (ℝ × ℝ) × V ↦
      (√(ρ q.1))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK q.1)) q.2 :=
  continuous_inv_sqrt_smul_of_tsupport_subset hρ
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK)
    ((ω.tsupport_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU)

/-- **A uniform bound for variations in the orthonormal frame.** For a conformal weight `ρ` on `U`
and a jointly `C²` family `δK` of Hamiltonians with compact support lying over `U`, the target
derivatives `ρ(z)^(-1/2) dX_{δK(z)}(y)` are bounded uniformly in `(z, y)`. -/
theorem exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ∃ M : ℝ≥0, ∀ z y, ‖(√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y‖ ≤ M :=
  exists_bound_inv_sqrt_smul_of_hasCompactSupport hρ
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK)
    (ω.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry hδKc)
    ((ω.tsupport_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU)

/-- **Uniform equicontinuity of variations in the orthonormal frame.** For a conformal weight `ρ`
on `U` and a jointly `C²` family `δK` of Hamiltonians with compact support lying over `U`, the maps
`y ↦ ρ(z)^(-1/2) dX_{δK(z)}(y)` are uniformly equicontinuous over all `z`. -/
theorem uniformEquicontinuous_inv_sqrt_smul_fderiv_hamiltonianVectorField (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    UniformEquicontinuous fun z y ↦ (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y :=
  uniformEquicontinuous_inv_sqrt_smul_of_hasCompactSupport hρ
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hδK)
    (ω.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry hδKc)
    ((ω.tsupport_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU)

/-- **The zeroth-order term of a variation in the orthonormal frame is Lipschitz.** For a conformal
weight `ρ` on `U`, if the zeroth-order term `ρ^(-1/2) G` of `(J, K_s, K_t)` in the orthonormal
frame has target derivatives `G'(z, y)` bounded by `L` and `K_s(z)` is differentiable, then for a
jointly `C²` variation `δK` with compact support lying over `U` the zeroth-order terms of
`(J, K_s + δK, K_t)` are Lipschitz in the target with one constant for all `z`. -/
theorem exists_lipschitzWith_floerConformalZerothOrder_add (hρ : IsWeight U ρ)
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {L : ℝ≥0}
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hδK : ContDiff ℝ 2 (uncurry δK)) (hδKc : HasCompactSupport (uncurry δK))
    (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ∃ Lδ : ℝ≥0, ∀ z,
      LipschitzWith Lδ (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z) := by
  obtain ⟨M, hM⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKc hδKU
  exact ⟨L + M, fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le
    (hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK)
    fun y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM z y))⟩

/-- **A variation keeps the controls on the zeroth-order term.** For a conformal weight `ρ` on `U`,
let the zeroth-order term `ρ^(-1/2) G` of `(J, K_s, K_t)` in the orthonormal frame be continuous on
`U × V`, with target derivatives `G'` continuous on `U × V`, bounded and uniformly equicontinuous,
and let `K_s(z)` be differentiable. Then for a jointly `C²` variation `δK` with compact support
lying over `U`, the zeroth-order term of `(J, K_s + δK, K_t)` has the same controls, the hypotheses
on it of `TauCeti.SymplecticForm.contDiff_floerConformalSection`. -/
theorem exists_hasFDerivAt_floerConformalZerothOrder_add (hρ : IsWeight U ρ)
    {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ)) {L : ℝ≥0}
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ContDiff ℝ 2 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ∃ (G₁ : ℝ × ℝ → V → V →L[ℝ] V) (L₁ : ℝ≥0),
      ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt))
        (U ×ˢ Set.univ) ∧ ContinuousOn (uncurry G₁) (U ×ˢ Set.univ) ∧
      (∀ z y, HasFDerivAt
        (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK z y) Kt z) (G₁ z y) y) ∧
      (∀ z y, ‖G₁ z y‖ ≤ L₁) ∧ UniformEquicontinuous G₁ := by
  obtain ⟨M, hM⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKc hδKU
  exact ⟨fun z y ↦ G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y, L + M,
    continuousOn_floerConformalZerothOrder_add hρ hGc hKs (hδK.of_le one_le_two),
    hG'c.sub (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKU).continuousOn,
    fun z ↦ hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK,
    fun z y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM z y)),
    hG'u.sub (ω.uniformEquicontinuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ hδK hδKc
      hδKU)⟩

end Variation

/-! ### The section -/

section Section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {U : Set (ℝ × ℝ)}

/-- **The conformal Floer section** around a reference map `w`, for the conformal metric
`ρ (ds² + dt²)`, on a space `X` of `Lᵖ(μ)` jets whose values have the continuous representatives
`e`: the quasilinear section `TauCeti.quasilinearSection` with coefficients `A = J` and
`ρ^(-1/2) G`, `G = -X_{K_s} - J X_{K_t}`, and with `b = ρ^(-1/2) ∂t w`. On the orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of a differentiable section `ξ` it is almost everywhere
`ρ^(-1/2) (F(w + ξ) - F(w))`, under the hypotheses of
`TauCeti.SymplecticForm.floerConformalSection_ae_eq_of_ae_eq_orthonormalJet`. When the pointwise
expression of the section does not lie in `Lᵖ`, its value is `0`. -/
def floerConformalSection (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (x : X) : Lp V p μ :=
  quasilinearSection e J (ω.floerConformalZerothOrder ρ J Ks Kt) w
    (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x

/-- The conformal Floer section is the quasilinear section of the Floer coefficients in the
orthonormal frame. -/
theorem floerConformalSection_def (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) :
    ω.floerConformalSection ρ e J Ks Kt w =
      quasilinearSection e J (ω.floerConformalZerothOrder ρ J Ks Kt) w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) :=
  (rfl)

/-- The conformal Floer section vanishes at the reference map. -/
@[simp]
theorem floerConformalSection_zero (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    (w : ℝ × ℝ → V) :
    ω.floerConformalSection ρ e J Ks Kt w 0 = 0 :=
  quasilinearSection_zero

/-- **The conformal Floer section only sees the reference map almost everywhere.** If `w = w'` and
`∂t w = ∂t w'` almost everywhere, the conformal Floer sections around `w` and `w'` agree. -/
theorem floerConformalSection_congr_ae (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {w w' : ℝ × ℝ → V} (hw : w =ᵐ[μ] w')
    (hdw : ∀ᵐ z ∂μ, fderiv ℝ w z (0, 1) = fderiv ℝ w' z (0, 1)) :
    ω.floerConformalSection ρ e J Ks Kt w = ω.floerConformalSection ρ e J Ks Kt w' := by
  rw [floerConformalSection_def, floerConformalSection_def]
  exact quasilinearSection_congr_ae .rfl .rfl hw (hdw.mono fun z hz ↦ by simp only [hz])

/-- For the flat weight `ρ = 1`, the conformal Floer section is the Floer section
`TauCeti.SymplecticForm.floerSection`. -/
@[simp]
theorem floerConformalSection_one (ω : SymplecticForm V) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) :
    ω.floerConformalSection (fun _ ↦ 1) e J Ks Kt w = ω.floerSection e J Ks Kt w := by
  simp only [floerConformalSection_def, floerSection_def, floerConformalZerothOrder_one,
    Real.sqrt_one, inv_one, one_smul]

variable {ω : SymplecticForm V} {ρ : ℝ × ℝ → ℝ} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- **The pointwise formula of the conformal Floer section.** Let `e` give continuous
representatives of the values of the elements of `X`, let `U` carry almost all of `μ`, let `ρ` be
almost everywhere measurable and `ρ^(-1/2) ∂t w` bounded, and let `J` and the zeroth-order term
`ρ^(-1/2) G` in the orthonormal frame be continuous in `(z, y)` on `U × V` and Lipschitz in `y`
uniformly in `z`, with `J` bounded. Then the
section at `x = (ξ, ξ_s, ξ_t)` is almost everywhere
`ξ_s + J(w + ξ) (ρ^(-1/2) ∂t w + ξ_t) - J(w) ρ^(-1/2) ∂t w + ρ^(-1/2) G(w + ξ) - ρ^(-1/2) G(w)`,
with `ξ` read through `e x`. -/
theorem floerConformalSection_apply_ae
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) (x : X) :
    ω.floerConformalSection ρ e J Ks Kt w x =ᵐ[μ] fun z ↦
      ((x : Lp (V × V × V) p μ) z).2.1 +
        (J z (w z + e x z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
            ((x : Lp (V × V × V) p μ) z).2.2) -
          J z (w z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1))) +
        (ω.floerConformalZerothOrder ρ J Ks Kt z (w z + e x z) -
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z)) :=
  quasilinearSection_apply_ae he hU hJc hGc hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwB hJC hJL hGL x

/-- **The conformal Floer section on orthonormal jets is the change of the Floer operator.** Under
the hypotheses of `TauCeti.SymplecticForm.floerConformalSection_apply_ae`, with `w`
differentiable, if `x ∈ X` is almost everywhere the orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of a differentiable section `ξ`, the conformal Floer section
at `x` is almost everywhere `ρ^(-1/2) (F(w + ξ) - F(w))`. -/
theorem floerConformalSection_ae_eq_of_ae_eq_orthonormalJet
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : Differentiable ℝ w) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) {x : X}
    {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ)
    (hx : (x : Lp (V × V × V) p μ) =ᵐ[μ] orthonormalJet ρ ξ) :
    ω.floerConformalSection ρ e J Ks Kt w x =ᵐ[μ] fun z ↦
      (√(ρ z))⁻¹ • (ω.floerOperator J Ks Kt (w + ξ) z - ω.floerOperator J Ks Kt w z) := by
  filter_upwards [floerConformalSection_apply_ae he hU hJc hGc hρ hw.continuous.aestronglyMeasurable
    hwB hJC hJL hGL x, hx, he x] with z hz hj hv
  rw [hz, ← hv, hj, orthonormalJet_apply, floerOperator_eq_add_floerZerothOrder,
    floerOperator_eq_add_floerZerothOrder, fderiv_add (hw z) (hξ z)]
  simp only [floerConformalZerothOrder_def, Pi.add_apply, add_apply, map_add, map_smul, smul_add,
    smul_sub]
  abel

/-- **The conformal Floer section is `-ρ^(-1/2) F(w)` exactly at the solutions in jet form.** Under
the
hypotheses of `TauCeti.SymplecticForm.floerConformalSection_apply_ae`, the conformal Floer section
around `w` at `x = (ξ, ξ_s, ξ_t)` is almost everywhere `-ρ^(-1/2) F(w)` exactly when `u = w + ξ`,
with `ξ` read through `e x`, solves the Floer equation almost everywhere in the orthonormal frame,
`ρ^(-1/2) ∂s w + ξ_s + J(u) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(u) = 0`, with `∂s w`, `∂t w` the
pointwise derivative `fderiv ℝ w`. No integrability of the defect `ρ^(-1/2) F(w)` and no regularity
of `w` are assumed; this is a weak solution when `fderiv ℝ w` is the weak derivative of `w` and
`ξ_s`, `ξ_t` are the orthonormal weak derivatives of `e x`, as on `TauCeti.ConformalSobolev.W1p`. -/
theorem floerConformalSection_ae_eq_neg_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) (x : X) :
    ω.floerConformalSection ρ e J Ks Kt w x =ᵐ[μ]
        (fun z ↦ -((√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z)) ↔ ∀ᵐ z ∂μ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + e x z) = 0 := by
  refine Filter.eventually_congr ?_
  filter_upwards [floerConformalSection_apply_ae he hU hJc hGc hρ hw hwB hJC hJL hGL x] with z hz
  rw [hz, eq_neg_iff_add_eq_zero]
  refine Eq.congr_left ?_
  rw [floerOperator_eq_add_floerZerothOrder, floerConformalZerothOrder_def,
    floerConformalZerothOrder_def]
  simp only [smul_add, map_smul]
  abel

/-- **The zeros of the conformal Floer section plus the defect solve the Floer equation in jet
form.** Under the hypotheses of `TauCeti.SymplecticForm.floerConformalSection_apply_ae`, let
`c ∈ Lᵖ` represent the Floer operator `ρ^(-1/2) F(w)` of the reference map in the orthonormal frame.
Then `c + S x = 0` for the conformal Floer section `S` around `w` exactly when `u = w + ξ`, with `ξ`
the value of `x = (ξ, ξ_s, ξ_t)`, solves the Floer equation almost everywhere in the orthonormal
frame, `ρ^(-1/2) ∂s w + ξ_s + J(u) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(u) = 0`, with
`ρ^(-1/2) ∂s w + ξ_s` and `ρ^(-1/2) ∂t w + ξ_t` in place of `ρ^(-1/2) ∂s u` and `ρ^(-1/2) ∂t u`.
Here `∂s w`, `∂t w` are the pointwise derivative `fderiv ℝ w`, and no regularity of `w` is assumed:
this is a weak solution only when `fderiv ℝ w` is the weak derivative of `w`, for instance for `w`
continuously differentiable on `U`, and `ξ_s`, `ξ_t` are the orthonormal weak derivatives of `ξ`, as
on `TauCeti.ConformalSobolev.W1p`. -/
theorem add_floerConformalSection_eq_zero_iff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z)) {c : Lp V p μ}
    (hc : c =ᵐ[μ] fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) (x : X) :
    c + ω.floerConformalSection ρ e J Ks Kt w x = 0 ↔ ∀ᵐ z ∂μ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 +
          J z (w z + e x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + e x z) = 0 := by
  rw [← floerConformalSection_ae_eq_neg_iff he hU hJc hGc hρ hw hwB hJC hJL hGL x,
    add_eq_zero_iff_neg_eq, Lp.ext_iff, Filter.eventuallyEq_comm]
  refine Filter.EventuallyEq.congr_right ?_
  filter_upwards [Lp.coeFn_neg c, hc] with z h₁ h₂
  rw [h₁, Pi.neg_apply, h₂]

/-- **The conformal Floer section is strictly differentiable.** Let `e` give continuous
representatives of the values of the elements of `X`, let `U` carry almost all of `μ`, let `ρ` be
almost everywhere measurable and `ρ^(-1/2) ∂t w` bounded. Let `J` and the zeroth-order term
`ρ^(-1/2) G` in the orthonormal frame be differentiable in `y`, with derivatives `J'` and `G'` that
are bounded and uniformly continuous in `y` uniformly in `z`, and let `J`, `J'`, `ρ^(-1/2) G`, `G'`
be continuous in `(z, y)` on `U × V`, with `J` bounded. Then the conformal Floer section is
strictly differentiable at every `x₀ ∈ X`, with derivative the linearization
`TauCeti.quasilinearLinearization` of its coefficients at `x₀`. -/
theorem hasStrictFDerivAt_floerConformalSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : X) :
    HasStrictFDerivAt (ω.floerConformalSection ρ e J Ks Kt w)
      (quasilinearLinearization e J J' G' w (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x₀) x₀ :=
  hasStrictFDerivAt_quasilinearSection he hU hJc
    hGc hJ'c hG'c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- **The conformal Floer section is `C¹`.** Under the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`, the conformal Floer section is
strictly differentiable at every point, hence continuously differentiable. -/
theorem contDiff_floerConformalSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') :
    ContDiff ℝ 1 (ω.floerConformalSection ρ e J Ks Kt w) :=
  contDiff_one_of_forall_hasStrictFDerivAt fun x₀ ↦ hasStrictFDerivAt_floerConformalSection he hU
    hJc hGc hJ'c hG'c hρ hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- **The conformal Floer section of a variation is `C¹`.** Let the data `(J, K_s, K_t)` satisfy
the hypotheses of `TauCeti.SymplecticForm.contDiff_floerConformalSection`, for a conformal weight
`ρ` on `U` and with `K_s(z)` differentiable. Then for every jointly `C²` variation `δK` with
compact support lying over `U`, the conformal Floer section of `(J, K_s + δK, K_t)` around `w` is
`C¹`: the variation keeps the bounds and the uniform equicontinuity of the target derivative of the
zeroth-order term in the orthonormal frame. -/
theorem contDiff_floerConformalSection_add (hρU : IsWeight U ρ)
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 2 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ContDiff ℝ 1 (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w) := by
  obtain ⟨G₁, L₁, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_hasFDerivAt_floerConformalZerothOrder_add hρU hGc hG'c hG hG'K hG'u hKs hδK hδKc hδKU
  exact contDiff_floerConformalSection he hU hJc h₁ hJ'c h₂ hρ hw hwB hJC hJ hJ'K hJ'u h₃ h₄ h₅

section ContDiffTwo

/- The operator-space shortcuts of `TauCeti.Analysis.Normed.Operator.Trilinear`, under which
instance search finds the norm on the space `V →L[ℝ] V →L[ℝ] V →L[ℝ] V` of second derivatives of
the first-order coefficient. -/
attribute [local instance] instNormedAddCommGroupBilinOp instNormedSpaceBilinOp
  instNormedAddCommGroupTrilinOp instNormedSpaceTrilinOp

/-- **The conformal Floer section is `C²`.** Let `e` give continuous representatives of the values
of the elements of `X`, let `U` carry almost all of `μ`, let `ρ` be almost everywhere measurable
and `ρ^(-1/2) ∂t w` bounded. Let
`J` and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame be twice differentiable in `y`,
with `J`, its derivative `J'` and the derivative `G'` bounded, and with second derivatives `J''`
and `G''` that are bounded and uniformly continuous in `y` uniformly in `z`; let all of them be
continuous in `(z, y)` on `U × V`. Then the conformal Floer section is twice continuously
differentiable, the regularity the Sard–Smale theorem asks of it for Fredholm problems of index
one. -/
theorem contDiff_two_floerConformalSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hJ''c : ContinuousOn (uncurry J'') (U ×ˢ Set.univ))
    (hG''c : ContinuousOn (uncurry G'') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'') :
    ContDiff ℝ 2 (ω.floerConformalSection ρ e J Ks Kt w) :=
  contDiff_two_quasilinearSection he hU hJc hGc
    hJ'c hG'c hJ''c hG''c hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwB hJC hJ hJ'K hJ' hJ''K hJ''u hG
    hG'K hG' hG''K hG''u

/-- **The conformal Floer section is `C^(n+1)`.** Let `e` give continuous representatives of the
values of the elements of `X`, let the set `U` carry almost all of `μ`, let `ρ` be almost
everywhere measurable, and let the measurable map `w` and `ρ^(-1/2) ∂t w` be bounded on `U`. Let `J`
and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame be uniformly `C^(n+1)` in the value
over `U`, with `J` bounded on `U × V`. Then the conformal Floer section is `C^(n+1)`, the regularity
the Sard–Smale theorem asks of it for Fredholm problems of index at most `n`. Nothing is asked of
the data outside `U`. -/
theorem contDiff_floerConformalSection_of_isUniformlyContDiffOn
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {R B C : ℝ}
    (hwR : ∀ z ∈ U, ‖w z‖ ≤ R) (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z ∈ U, ∀ y, ‖J z y‖ ≤ C) {n : ℕ} (hJ : IsUniformlyContDiffOn (n + 1) U Set.univ J)
    (hG : IsUniformlyContDiffOn (n + 1) U Set.univ (ω.floerConformalZerothOrder ρ J Ks Kt)) :
    ContDiff ℝ (n + 1) (ω.floerConformalSection ρ e J Ks Kt w) :=
  contDiff_quasilinearSection_of_isUniformlyContDiffOn he hU hw
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ w (0, 1)) hwR hwB hJC hJ hG

/-- **The conformal Floer section of a variation is `C²`.** Let the data `(J, K_s, K_t)` satisfy
the hypotheses of `TauCeti.SymplecticForm.contDiff_two_floerConformalSection`, for a conformal
weight `ρ` on `U` and with `K_s(z)` differentiable. Then for every jointly `C³` variation `δK` with
compact support lying over `U`, the conformal Floer section of `(J, K_s + δK, K_t)` around `w` is
`C²`: the change `-ρ^(-1/2) X_{δK}` of the zeroth-order term in the orthonormal frame has first and
second target derivatives that are continuous with compact support over `U`, so the variation keeps
their bounds and the uniform equicontinuity of the second derivative. -/
theorem contDiff_two_floerConformalSection_add (hρU : IsWeight U ρ)
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hJ''c : ContinuousOn (uncurry J'') (U ×ˢ Set.univ))
    (hG''c : ContinuousOn (uncurry G'') (U ×ˢ Set.univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 3 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) (hδKU : tsupport (uncurry δK) ⊆ U ×ˢ Set.univ) :
    ContDiff ℝ 2 (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK z y) Kt w) := by
  have hδK₂ : ContDiff ℝ 2 (uncurry δK) := hδK.of_le (by norm_num)
  -- The second target derivatives `d²X_{δK(z)}(y)` are continuous with compact support over `U`.
  have hX₂ := ω.continuous_fderiv_fderiv_hamiltonianVectorField_uncurry hδK
  have hX₂c := ω.hasCompactSupport_fderiv_fderiv_hamiltonianVectorField_uncurry hδKc
  have hX₂U : tsupport (fun q : (ℝ × ℝ) × V ↦
      fderiv ℝ (fderiv ℝ (ω.hamiltonianVectorField (δK q.1))) q.2) ⊆ U ×ˢ Set.univ :=
    (ω.tsupport_fderiv_fderiv_hamiltonianVectorField_uncurry_subset δK).trans hδKU
  obtain ⟨M₁, hM₁⟩ := ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK₂ hδKc hδKU
  obtain ⟨M₂, hM₂⟩ := exists_bound_inv_sqrt_smul_of_hasCompactSupport hρU hX₂ hX₂c hX₂U
  exact contDiff_two_floerConformalSection he hU hJc
    (continuousOn_floerConformalZerothOrder_add hρU hGc hKs (hδK.of_le (by norm_num))) hJ'c
    (G' := fun z y ↦ G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK z)) y)
    (hG'c.sub (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρU hδK₂
      hδKU).continuousOn) hJ''c
    (G'' := fun z y ↦
      G'' z y - (√(ρ z))⁻¹ • fderiv ℝ (fderiv ℝ (ω.hamiltonianVectorField (δK z))) y)
    (hG''c.sub (continuous_inv_sqrt_smul_of_tsupport_subset hρU hX₂ hX₂U).continuousOn)
    hρ hw hwB hJC hJ hJ'K hJ' hJ''K hJ''u
    (fun z ↦ hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) hδK₂)
    (L := L + M₁) (fun z y ↦ (norm_sub_le _ _).trans (add_le_add (hG'K z y) (hM₁ z y)))
    (fun z y ↦ (hG' z y).sub
      ((ω.differentiable_fderiv_hamiltonianVectorField_of_contDiff_uncurry hδK z
        y).hasFDerivAt.const_smul (√(ρ z))⁻¹))
    (N := N + M₂) (fun z y ↦ (norm_sub_le _ _).trans (add_le_add (hG''K z y) (hM₂ z y)))
    (hG''u.sub (uniformEquicontinuous_inv_sqrt_smul_of_hasCompactSupport hρU hX₂ hX₂c hX₂U))

/-- **The Floer section of a variation is `C²`.** Let the data `(J, K_s, K_t)` satisfy the
hypotheses of `TauCeti.SymplecticForm.contDiff_two_floerSection`, with `K_s(z)` differentiable. Then
for every jointly `C³` variation `δK` with compact support, the Floer section of
`(J, K_s + δK, K_t)` around `w` is `C²`. This is the case of the weight
`ρ = 1` on the plane. -/
theorem contDiff_two_floerSection_add
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : Continuous (uncurry J))
    (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hJ''c : Continuous (uncurry J'')) (hG''c : Continuous (uncurry G''))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {δK : ℝ × ℝ → V → ℝ} (hδK : ContDiff ℝ 3 (uncurry δK))
    (hδKc : HasCompactSupport (uncurry δK)) :
    ContDiff ℝ 2 (ω.floerSection e J (fun z y ↦ Ks z y + δK z y) Kt w) := by
  simp only [← floerConformalZerothOrder_one] at hGc hG
  rw [← floerConformalSection_one]
  exact contDiff_two_floerConformalSection_add
    ⟨isOpen_univ, continuousOn_const, fun _ _ ↦ one_pos⟩ he (.of_forall Set.mem_univ)
    hJc.continuousOn hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hJ''c.continuousOn
    hG''c.continuousOn
    aemeasurable_const hw (by simpa using hwB) hJC hJ hJ'K hJ' hJ''K hJ''u hG hG'K hG' hG''K hG''u
    hKs hδK hδKc (by simp)

end ContDiffTwo

end Section

/-! ### The coefficient field on orthonormal jets -/

/-- **The coefficient field on orthonormal jets.** The coefficient field
`(a, b, c) ↦ b + J(z, u z) c + ρ(z)^(-1/2) C(z) a` of the linearized Floer operator on conformal
jets, applied to the orthonormal jet `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of a section `ξ`, is
`ρ^(-1/2) D_u ξ`. -/
@[simp]
theorem floerConformalJetCoeff_orthonormalJet (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z (orthonormalJet ρ ξ z) =
      (√(ρ z))⁻¹ • ω.floerLinearization J Ks Kt u ξ z := by
  rw [floerConformalJetCoeff_apply, orthonormalJet_apply, floerLinearization_eq_add,
    stdComplexLineReal_eq, stdComplexLineImag_eq]
  simp only [map_smul, smul_add]

/-- The coefficient formula `TauCeti.SymplecticForm.floerConformalJetCoeff_eq_firstOrderJetCoeff`
when the Hamiltonian vector field of `K_s` is also differentiable. -/
private theorem floerConformalJetCoeff_eq_firstOrderJetCoeff_of_differentiableAt
    (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    {J'₀ : V →L[ℝ] V →L[ℝ] V} {G'₀ : V →L[ℝ] V} (hJ : HasFDerivAt (J z) J'₀ (u z))
    (hG : HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) G'₀ (u z))
    (hKs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (u z))
    (hKt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (u z)) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z =
      firstOrderJetCoeff (J z (u z))
        (J'₀.flip ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)) + G'₀) := by
  have hG₀ := ω.hasFDerivAt_floerZerothOrder hJ hKs.hasFDerivAt hKt.hasFDerivAt
  rw [hG.unique (ω.hasFDerivAt_floerConformalZerothOrder ρ hG₀), floerConformalJetCoeff_def,
    floerLinearizationCoeff_eq_flip_add_fderiv_floerZerothOrder ω hJ.differentiableAt hKs hKt,
    hJ.fderiv, hG₀.fderiv, smul_add, map_smul]

/-- **The conformal Floer coefficient field in terms of derivatives.** Where `J(z, ·)` and the
zeroth-order term `ρ^(-1/2) G` in the orthonormal frame have derivatives `J'₀` and `G'₀` at `u z`,
and the Hamiltonian vector field of `K_t` is differentiable there, the coefficient field of the
linearized Floer operator on conformal jets along `u` is
`(J(z, u z), J'₀(·) (ρ^(-1/2) ∂t u) + G'₀)` at `z`. No differentiability of the Hamiltonian vector
field of `K_s` is assumed: where `√(ρ z) ≠ 0` it follows from the other hypotheses, and where
`√(ρ z) = 0` the derivative `G'₀` vanishes. -/
theorem floerConformalJetCoeff_eq_firstOrderJetCoeff (ω : SymplecticForm V) {ρ : ℝ × ℝ → ℝ}
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    {J'₀ : V →L[ℝ] V →L[ℝ] V} {G'₀ : V →L[ℝ] V} (hJ : HasFDerivAt (J z) J'₀ (u z))
    (hG : HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) G'₀ (u z))
    (hKt : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (u z)) :
    ω.floerConformalJetCoeff ρ J Ks Kt u z =
      firstOrderJetCoeff (J z (u z))
        (J'₀.flip ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)) + G'₀) := by
  rcases eq_or_ne (√(ρ z)) 0 with h0 | h0
  · -- Here the zeroth-order term in the orthonormal frame is `0`, and so is its derivative.
    have hZ : ω.floerConformalZerothOrder ρ J Ks Kt z = fun _ ↦ 0 := funext fun y ↦ by
      rw [floerConformalZerothOrder_def, h0, inv_zero, zero_smul]
    have hG'0 : G'₀ = 0 := hG.unique (hZ ▸ hasFDerivAt_const (0 : V) (u z))
    simp [floerConformalJetCoeff_def, h0, hG'0]
  · -- Elsewhere `X_{K_s}` is differentiable, as `G`, `J` and `X_{K_t}` are.
    have hZ : DifferentiableAt ℝ (ω.floerZerothOrder J Ks Kt z) (u z) :=
      (hG.differentiableAt.const_smul (√(ρ z))).congr_of_eventuallyEq (.of_forall fun y ↦ by
        rw [Pi.smul_apply, floerConformalZerothOrder_def, smul_inv_smul₀ h0])
    have hX : ω.hamiltonianVectorField (Ks z) = fun y ↦
        -ω.floerZerothOrder J Ks Kt z y - J z y (ω.hamiltonianVectorField (Kt z) y) :=
      funext fun y ↦ by rw [floerZerothOrder_def]; abel
    have hKs : DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (u z) := by
      rw [hX]
      exact hZ.neg.sub (hJ.differentiableAt.clm_apply hKt)
    exact ω.floerConformalJetCoeff_eq_firstOrderJetCoeff_of_differentiableAt hJ hG hKs hKt

/-- **The conformal Floer coefficient field is essentially bounded.** Let `U` carry almost all of
`μ`, let `J`, `J'`, `G'` be continuous in `(z, y)` on `U × V`, and let `u` be an almost everywhere
strongly measurable map along which, at almost every point, `J` is bounded, `J'` and `G'` are
bounded derivatives in `y` of `J` and of the zeroth-order term `ρ^(-1/2) G` in the orthonormal
frame, and the Hamiltonian vector field of `K_t` is differentiable. If `ρ` is almost everywhere
measurable and `ρ^(-1/2) ∂t u` essentially bounded, the coefficient field of the linearized Floer
operator on conformal jets along `u` is in `L^∞`. -/
theorem memLp_top_floerConformalJetCoeff (ω : SymplecticForm V) {μ : Measure (ℝ × ℝ)}
    {U : Set (ℝ × ℝ)} (hU : ∀ᵐ z ∂μ, z ∈ U) {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ)) (hρ : AEMeasurable ρ μ)
    {u : ℝ × ℝ → V} (hu : AEStronglyMeasurable u μ) {B C : ℝ} {K L : ℝ≥0}
    (hJC : ∀ᵐ z ∂μ, ‖J z (u z)‖ ≤ C) (hJ'K : ∀ᵐ z ∂μ, ‖J' z (u z)‖ ≤ K)
    (hG'K : ∀ᵐ z ∂μ, ‖G' z (u z)‖ ≤ L)
    (hJ : ∀ᵐ z ∂μ, HasFDerivAt (J z) (J' z (u z)) (u z))
    (hG : ∀ᵐ z ∂μ, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z (u z)) (u z))
    (hKt : ∀ᵐ z ∂μ, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (u z))
    (huB : ∀ᵐ z ∂μ, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ μ := by
  have hcoeff : ω.floerConformalJetCoeff ρ J Ks Kt u =ᵐ[μ] fun z ↦ firstOrderJetCoeff (J z (u z))
      ((J' z (u z)).flip ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)) + G' z (u z)) := by
    filter_upwards [hJ, hG, hKt] with z h₁ h₂ h₃
    exact ω.floerConformalJetCoeff_eq_firstOrderJetCoeff h₁ h₂ h₃
  rw [memLp_congr_ae hcoeff]
  exact memLp_top_firstOrderJetCoeff_flip_add hU hJc hJ'c hG'c hu
    (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ u (0, 1)) hJC hJ'K hG'K huB

/-! ### The `W^{1,p}` realization of the linearized operator -/

section W1p

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (U ρ p) in
/-- The linearized Floer operator `D_u` along `u` in the orthonormal frame of the conformal metric
`ρ (ds² + dt²)`, as an operator from the Sobolev space `W^{1,p}_0(U, V)` of the metric
(`TauCeti.ConformalSobolev.W1p`) to `Lᵖ(U, ρ ds dt; V)`: the first-order operator
`TauCeti.jetOperator` of the coefficient field `TauCeti.SymplecticForm.floerConformalJetCoeff` on
orthonormal jets, which on the orthonormal jet of a test section `ξ` is `ρ^(-1/2) D_u ξ`
(`TauCeti.SymplecticForm.floerConformalW1pOperator_toW1p_ae_eq`). It is `0` by convention when
this field is not essentially bounded for the area measure. -/
def floerConformalW1pOperator (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    W1p V U ρ p →L[ℝ] Lp V p (areaMeasure U ρ) :=
  (jetOperator p (areaMeasure U ρ) (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp
    (W1p V U ρ p).subtypeL

/-- The definition of the `W^{1,p}` realization of the linearized Floer operator of a conformal
metric. -/
theorem floerConformalW1pOperator_def (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    ω.floerConformalW1pOperator U ρ p J Ks Kt u =
      (jetOperator p (areaMeasure U ρ) (ω.floerConformalJetCoeff ρ J Ks Kt u)).comp
        (W1p V U ρ p).subtypeL :=
  (rfl)

/-- **The linearized operator only sees the map on `U`.** Along maps that agree on the open set `U`,
the `W^{1,p}` realizations of the linearized Floer operator of a conformal metric agree. -/
theorem floerConformalW1pOperator_congr_of_eqOn (ω : SymplecticForm V) (hU : IsOpen U)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u u' : ℝ × ℝ → V} (h : Set.EqOn u u' U) :
    ω.floerConformalW1pOperator U ρ p J Ks Kt u = ω.floerConformalW1pOperator U ρ p J Ks Kt u' := by
  rw [floerConformalW1pOperator_def, floerConformalW1pOperator_def, jetOperator_congr_ae]
  filter_upwards [ae_areaMeasure_mem hU.measurableSet] with z hz
  exact ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ J Ks Kt
    (h.eventuallyEq_of_mem (hU.mem_nhds hz))

/-- When the coefficient field on conformal jets is essentially bounded for the area measure, the
`W^{1,p}` realization of the linearized Floer operator of a conformal metric acts pointwise on an
orthonormal `Lᵖ` jet `x ∈ W^{1,p}` by the coefficient field. -/
theorem coeFn_floerConformalW1pOperator (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ)) (x : W1p V U ρ p) :
    ω.floerConformalW1pOperator U ρ p J Ks Kt u x =ᵐ[areaMeasure U ρ]
      fun z ↦ ω.floerConformalJetCoeff ρ J Ks Kt u z
        ((x : Lp (V × V × V) p (areaMeasure U ρ)) z) :=
  coeFn_jetOperator (p := p) hM x

/-- If the `W^{1,p}` realization of the linearized Floer operator of a conformal metric has a right
inverse, its coefficient field on conformal jets is essentially bounded for the area measure:
otherwise the realization is `0` by convention. -/
theorem memLp_floerConformalJetCoeff_of_floerConformalW1pOperator_comp_eq_id (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).comp Q = ContinuousLinearMap.id ℝ _) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ) :=
  memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite (by rwa [floerConformalW1pOperator_def] at hQ)

/-- On the orthonormal jet of a test section `ξ`, the `W^{1,p}` realization of the linearized Floer
operator of a conformal metric is `ρ^(-1/2) D_u ξ`, when the coefficient field on conformal jets is
essentially bounded for the area measure. -/
theorem floerConformalW1pOperator_toW1p_ae_eq (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (ξ : testSection V U) :
    ω.floerConformalW1pOperator U ρ p J Ks Kt u (toW1p p hρ ξ) =ᵐ[areaMeasure U ρ]
      fun z ↦ (√(ρ z))⁻¹ • ω.floerLinearization J Ks Kt u ξ z := by
  filter_upwards [ω.coeFn_floerConformalW1pOperator hM (toW1p p hρ ξ), coeFn_jetLp p hρ ξ]
    with z h₁ h₂
  rw [h₁, coe_toW1p, h₂, floerConformalJetCoeff_orthonormalJet]

variable {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {w : ℝ × ℝ → V} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **A bound on the linearized Floer operator of a conformal metric.** Along a map `w`, that is at
the points `(z, w z)` for almost every `z`, let `J` be bounded by `C`, let `J'`, `G'` be derivatives
in `y` of `J` and of the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame, bounded by `K` and
`L`, let the Hamiltonian vector field of `K_t` be differentiable, and let `ρ^(-1/2) ∂t w` be bounded
by `B`. Then the realization `D_w : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt)` of the linearized Floer
operator satisfies `‖D_w y‖ ≤ (1 + C + (K B + L)) ‖y‖` for every `y`. The bound depends on `w` only
through `C`, `K`, `L` and `B`, so it is uniform over families of maps, such as pre-glued maps, with
common bounds. -/
theorem norm_floerConformalW1pOperator_apply_le {B C : ℝ} {K L : ℝ≥0}
    (hJC : ∀ᵐ z ∂areaMeasure U ρ, ‖J z (w z)‖ ≤ C)
    (hJ : ∀ᵐ z ∂areaMeasure U ρ, HasFDerivAt (J z) (J' z (w z)) (w z))
    (hJ'K : ∀ᵐ z ∂areaMeasure U ρ, ‖J' z (w z)‖ ≤ K)
    (hG : ∀ᵐ z ∂areaMeasure U ρ,
      HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z (w z)) (w z))
    (hG'K : ∀ᵐ z ∂areaMeasure U ρ, ‖G' z (w z)‖ ≤ L)
    (hKt : ∀ᵐ z ∂areaMeasure U ρ, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hwB : ∀ᵐ z ∂areaMeasure U ρ, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (y : W1p V U ρ p) :
    ‖ω.floerConformalW1pOperator U ρ p J Ks Kt w y‖ ≤ (1 + C + (K * B + L)) * ‖y‖ := by
  -- Almost everywhere the coefficient field is `(J, J'(·) (ρ^(-1/2) ∂t w) + G')`.
  have hcoeff : ∀ᵐ z ∂areaMeasure U ρ,
      ‖ω.floerConformalJetCoeff ρ J Ks Kt w z‖ ≤ 1 + C + (K * B + L) := by
    filter_upwards [hJC, hJ, hJ'K, hG, hG'K, hKt, hwB] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [ω.floerConformalJetCoeff_eq_firstOrderJetCoeff h₂ h₄ h₆]
    exact norm_firstOrderJetCoeff_flip_add_le h₁ h₃ h₅ h₇
  rw [floerConformalW1pOperator_def, ContinuousLinearMap.comp_apply]
  exact norm_jetOperator_apply_le hcoeff _

/-- **The linearization of the conformal Floer coefficients is the linearized Floer operator.**
Let `2 < p < ∞` and let `ρ` have bounded geometry on `U`. Let `x₀ = (ξ₀, ξ₀_s, ξ₀_t)` be a point of
`W^{1,p}_0(U, V)`, with continuous value `ξ₀`, and let `u₀ = w + ξ₀`, where `ρ^(-1/2) ∂t w` is
bounded, `ρ^(-1/2) ∂t u₀ = ρ^(-1/2) ∂t w + ξ₀_t` almost everywhere and `ρ^(-1/2) ∂t u₀` is
essentially bounded. Let `J` be bounded, and let `J'`, `G'` be bounded functions which at the points
`(z, u₀ z)`, for almost every `z`, are the derivatives in `y` of `J` and of the zeroth-order term
`ρ^(-1/2) G` in the orthonormal frame, with `J`, `J'`, `G'` continuous in `(z, y)` on `U × V` and
the Hamiltonian vector field of `K_t` differentiable at those points. Then the linearization
`TauCeti.quasilinearLinearization` of the conformal Floer coefficients at `x₀` is the `W^{1,p}`
realization of the linearized Floer operator along `u₀`. -/
theorem quasilinearLinearization_eq_floerConformalW1pOperator (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (x₀ : W1p V U ρ p)
    (hJ : ∀ᵐ z ∂(areaMeasure U ρ), HasFDerivAt (J z) (J' z (w z + continuousValue p hρ x₀ z))
      (w z + continuousValue p hρ x₀ z))
    (hG : ∀ᵐ z ∂(areaMeasure U ρ), HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z)
      (G' z (w z + continuousValue p hρ x₀ z)) (w z + continuousValue p hρ x₀ z))
    (hKt : ∀ᵐ z ∂(areaMeasure U ρ), DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x₀ z))
    (hx₀ : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
          ((x₀ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hx₀B : ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1)‖ ≤ B') :
    quasilinearLinearization (continuousValue p hρ) J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) x₀ =
      ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x₀)) := by
  set u₀ := w + ⇑(continuousValue p hρ x₀)
  -- `u₀ z` unfolds to the point `w z + continuousValue p hρ x₀ z` of the hypotheses
  have hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u₀) ∞ (areaMeasure U ρ) :=
    ω.memLp_top_floerConformalJetCoeff (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc
      hJ'c hG'c hρ.isWeight.aemeasurable
      (hw.add (continuousValue p hρ x₀).continuous.aestronglyMeasurable)
      (.of_forall fun z ↦ hJC z _) (.of_forall fun z ↦ hJ'K z _) (.of_forall fun z ↦ hG'K z _)
      hJ hG hKt hx₀B
  refine ContinuousLinearMap.ext fun h ↦ Lp.ext ?_
  filter_upwards [quasilinearLinearization_apply_ae (e := continuousValue p hρ)
      (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hJ'c hG'c hw
      (aestronglyMeasurable_inv_sqrt_smul_fderiv hρ.isWeight.aemeasurable w (0, 1)) hwB hJC hJ'K
      hG'K x₀ h,
    ω.coeFn_floerConformalW1pOperator hM h, hx₀, fst_ae_eq_continuousValue hρ hp hpt h, hJ, hG,
    hKt] with z e₁ e₂ e₃ e₄ eJ eG eK
  rw [e₁, e₂, ω.floerConformalJetCoeff_eq_firstOrderJetCoeff eJ eG eK,
    firstOrderJetCoeff_apply, e₃, ← e₄]
  simp only [u₀, Pi.add_apply, add_apply, flip_apply, map_add]
  abel

/-- **The derivative of the conformal Floer section is the linearized Floer operator.** Under the
hypotheses of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`, for `2 < p < ∞`, a
weight of bounded geometry and a Hamiltonian vector field of `K_t` differentiable at the points
`(z, u₀ z)` for almost every `z`, at a point
`x₀ = (ξ₀, ξ₀_s, ξ₀_t)` of `W^{1,p}_0(U, V)` for which `u₀ = w + ξ₀` has
`ρ^(-1/2) ∂t u₀ = ρ^(-1/2) ∂t w + ξ₀_t` almost everywhere and `ρ^(-1/2) ∂t u₀` essentially bounded,
the strict derivative of the conformal Floer section is the `W^{1,p}` realization of the
linearized Floer operator along `u₀`. -/
theorem hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B B' C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') (x₀ : W1p V U ρ p)
    (hKt : ∀ᵐ z ∂(areaMeasure U ρ), DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x₀ z))
    (hx₀ : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
          ((x₀ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hx₀B : ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x₀)) z (0, 1)‖ ≤ B') :
    HasStrictFDerivAt (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w)
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x₀))) x₀ := by
  rw [← quasilinearLinearization_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB hJC
    hJ'K hG'K x₀ (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) hKt hx₀ hx₀B]
  exact hasStrictFDerivAt_floerConformalSection (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable
    hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x₀

/-- **The linearization of the conformal Floer coefficients at the reference map is `D_w`.** Let
`2 < p < ∞`, let `ρ` have bounded geometry on `U`, let `ρ^(-1/2) ∂t w` be bounded, let `J` be
bounded, and let `J'`, `G'` be bounded functions which at the points `(z, w z)` are the
derivatives in `y` of `J` and of the zeroth-order term `ρ^(-1/2) G` in the
orthonormal frame, with `J`, `J'`, `G'` continuous in `(z, y)` on `U × V` and the Hamiltonian
vector field of `K_t` differentiable there, both for almost every `z`. Then the
linearization `TauCeti.quasilinearLinearization` of the conformal Floer coefficients at `0` is the
`W^{1,p}` realization of the linearized Floer operator along `w`. -/
theorem quasilinearLinearization_zero_eq_floerConformalW1pOperator (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hJ : ∀ᵐ z ∂(areaMeasure U ρ), HasFDerivAt (J z) (J' z (w z)) (w z))
    (hG : ∀ᵐ z ∂(areaMeasure U ρ),
      HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z (w z)) (w z))
    (hKt : ∀ᵐ z ∂(areaMeasure U ρ),
      DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    quasilinearLinearization (continuousValue p hρ) J J' G' w
        (fun z ↦ (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)) 0 =
      ω.floerConformalW1pOperator U ρ p J Ks Kt w := by
  have hv : w + ⇑(continuousValue p hρ (0 : W1p V U ρ p)) = w := by simp
  have h := quasilinearLinearization_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (B' := B) 0 (hJ.mono fun _ h ↦ by simpa using h)
    (hG.mono fun _ h ↦ by simpa using h) (hKt.mono fun _ h ↦ by simpa using h) ?_ ?_
  · rwa [hv] at h
  · filter_upwards [Lp.coeFn_zero (V × V × V) p (areaMeasure U ρ)] with z hz
    simp only [hv, Submodule.coe_zero, hz, Pi.zero_apply, Prod.snd_zero, add_zero]
  · simpa [hv] using Filter.Eventually.of_forall hwB

/-- **The derivative of the conformal Floer section at the reference map is `D_w`.** Under the
hypotheses of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection`, for `2 < p < ∞`, a
weight of bounded geometry and the Hamiltonian vector field of `K_t` differentiable along `w`
almost everywhere, the
strict derivative of the conformal Floer section on `W^{1,p}_0(U, V)` around `w` at `0` is the
`W^{1,p}` realization of the linearized Floer operator along `w`. -/
theorem hasStrictFDerivAt_floerConformalSection_zero (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKt : ∀ᵐ z ∂(areaMeasure U ρ),
      DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z)) :
    HasStrictFDerivAt (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w)
      (ω.floerConformalW1pOperator U ρ p J Ks Kt w) 0 := by
  rw [← quasilinearLinearization_zero_eq_floerConformalW1pOperator hρ hp hpt hJc hJ'c hG'c hw hwB
    hJC hJ'K hG'K (.of_forall fun z ↦ hJ z _) (.of_forall fun z ↦ hG z _) hKt]
  exact hasStrictFDerivAt_floerConformalSection (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet) hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable
    hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u 0

end W1p

open Topology in
/-- **Data that agree near the values of a map have the same linearized operator along it.** If, for
every `z ∈ U`, the data `J'`, `K_s'`, `K_t'` at `z` agree with `J`, `K_s`, `K_t` near the point
`u z`, then the `W^{1,p}` realizations of the linearized Floer operators of the two data along `u`,
for a conformal metric on `U`, are equal. -/
theorem floerConformalW1pOperator_congr_data_of_eventuallyEq
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) (ρ : ℝ × ℝ → ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {J J' : ℝ × ℝ → V → V →L[ℝ] V} {Ks Ks' Kt Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (h : ∀ z ∈ U, ∀ᶠ y in 𝓝 (u z), J' z y = J z y ∧ Ks' z y = Ks z y ∧
      Kt' z y = Kt z y) :
    ω.floerConformalW1pOperator U ρ p J' Ks' Kt' u =
      ω.floerConformalW1pOperator U ρ p J Ks Kt u := by
  rw [floerConformalW1pOperator_def, floerConformalW1pOperator_def, jetOperator_congr_ae]
  filter_upwards [ae_areaMeasure_mem hU] with z hz
  have hJ : J' z =ᶠ[𝓝 (u z)] J z := (h z hz).mono fun _ hy ↦ hy.1
  rw [floerConformalJetCoeff_def, floerConformalJetCoeff_def, hJ.eq_of_nhds,
    ω.floerLinearizationCoeff_congr_data_of_eventuallyEq u hJ ((h z hz).mono fun _ hy ↦ hy.2.1)
      ((h z hz).mono fun _ hy ↦ hy.2.2)]

/-- Let the Floer data on `U` be continuous for `J` and `C¹` for the Hamiltonians, and let `w` be a
map which is `C¹` on `U` and whose Floer operator vanishes on `U` off a compact subset of `U`. Then
the Floer operator along `w`, in the orthonormal frame of the metric of a weight `ρ` on `U`, lies in
every `Lᵖ` of the area measure. -/
theorem memLp_inv_sqrt_smul_floerOperator_of_eq_zero_of_notMem (ω : SymplecticForm V)
    {U Z : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (hρ : IsWeight U ρ) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ Set.univ))
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w U)
    (h : ∀ z ∈ U, z ∉ Z → ω.floerOperator J Ks Kt w z = 0) (p : ℝ≥0∞) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ) := by
  have hd := hw.continuousOn_fderiv_of_isOpen hρ.isOpen le_rfl
  have hφ : ContinuousOn (fun z ↦ (z, w z)) U := continuousOn_id.prodMk hw.continuousOn
  have hφU : Set.MapsTo (fun z ↦ (z, w z)) U (U ×ˢ Set.univ) := fun z hz ↦ ⟨hz, Set.mem_univ _⟩
  have hF : ContinuousOn (ω.floerOperator J Ks Kt w) U := by
    have hG := (ω.contDiffOn_uncurry_floerZerothOrder (n := 0) hρ.isOpen (contDiffOn_zero.2 hJ)
      (by simpa using hKs) (by simpa using hKt)).continuousOn.comp hφ hφU
    have hd' (v : ℝ × ℝ) : ContinuousOn (fun z ↦ fderiv ℝ w z v) U :=
      hd.clm_apply continuousOn_const
    exact (((hd' (1, 0)).add ((hJ.comp hφ hφU).clm_apply (hd' (0, 1)))).add hG).congr
      fun z _ ↦ ω.floerOperator_eq_add_floerZerothOrder J Ks Kt w z
  have hc : ContinuousOn (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) U :=
    ((Real.continuous_sqrt.comp_continuousOn hρ.continuousOn).inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (hρ.pos z hz)).ne').smul hF
  -- Off `U`, which is a null set for the area measure, the field is changed to zero.
  refine (memLp_areaMeasure_of_continuousOn hρ (g := U.indicator _)
    (hc.congr fun z hz ↦ Set.indicator_of_mem hz _) hZ hZU (fun z hz ↦ ?_) p).ae_eq
    ((ae_areaMeasure_mem hρ.isOpen.measurableSet).mono fun z hz ↦ Set.indicator_of_mem hz _)
  by_cases hzU : z ∈ U
  · rw [Set.indicator_of_mem hzU, h z hzU hz, smul_zero]
  · exact Set.indicator_of_notMem hzU _

end TauCeti.SymplecticForm
