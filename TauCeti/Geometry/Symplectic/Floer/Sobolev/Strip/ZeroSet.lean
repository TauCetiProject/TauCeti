/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet

/-!
# The Floer strips near a regular Floer strip

Let `(V, ω)` be a finite-dimensional symplectic vector space, `F₀` and `F₁` two subspaces of `V`,
such as two linear Lagrangians, and `w` a Floer strip on `ℝ × [0, 1]` for Floer data
`(J, K_s, K_t)`: `F(w) = ∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0`. The strips near `w`
whose difference with `w` has boundary values in `F₀` at `t = 0` and in `F₁` at `t = 1` are
`u = w + ξ` with an increment `x = (ξ, ξ_s, ξ_t)` in `W^{1,p}_F(ℝ × [0, 1], V)`, `2 < p < ∞`
(`TauCeti.StripSobolev.W1p`), for which

`∂s w + ξ_s - X_{K_s}(u) + J(u) (∂t w + ξ_t - X_{K_t}(u)) = 0`

almost everywhere on the strip. This file describes the set of these increments near `0`, in terms
of the realization `D_w : W^{1,p}_F → Lᵖ` of the linearized Floer operator
(`TauCeti.SymplecticForm.floerStripSobolevOperator`).

If `D_w` is Fredholm and onto, of index `n`, a neighbourhood of `w` in this set is homeomorphic to
an open subset of `ℝⁿ`. If `D_w` is injective with closed range, in particular if it is onto of
index `0` with finite-dimensional kernel, then `w` is isolated. This is the local model of the
moduli spaces of Floer strips with boundary on two Lagrangians. No periodicity in `t` is assumed,
and the affine boundary conditions `u(s, 0) ∈ a₀ + F₀` and `u(s, 1) ∈ a₁ + F₁` are allowed, since
only differences of strips take values in `F₀` and `F₁`. An example of an isolated strip is the
constant strip at a transverse intersection point `x` of two linear Lagrangians, when there is no
Hamiltonian perturbation and `J(·, x)` is a single almost complex structure `J` with
`ω(v, J w) = ⟪v, w⟫`: then its linearized operator is invertible
(`TauCeti.SymplecticForm.isInvertible_floerStripSobolevOperator_const`).

These are the results of `TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet`, which hold on any
space of `Lᵖ` jets with continuous representatives, for the Sobolev space of the strip. They do not
assume `J² = -1`. If `w` and `J` are of class `C^ℓ` and `K_s`, `K_t` of class `C^(ℓ+1)` on the open
strip, a solution `u = w + ξ` with `J(z, u z)² = -1` almost everywhere is of class `C^ℓ` on the open
strip (`TauCeti.SymplecticForm.contDiffOn_add_continuousValueIccExtend_of_ae_floer`).

## Main results

* `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floer_continuousValueIccExtend`:
  near a regular Floer strip the Floer strips are parametrized by `ℝⁿ`, `n` the index.
* `TauCeti.SymplecticForm.not_accPt_setOf_ae_floer_continuousValueIccExtend_of_injective` and
  `TauCeti.SymplecticForm.not_accPt_setOf_ae_floer_continuousValueIccExtend_of_index_eq_zero`:
  a strip whose linearization is injective with closed range is isolated.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. 28 (1988),
  513–547.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix A.3.
* D. Auroux, *A beginner's introduction to Fukaya categories*, in *Contact and Symplectic
  Topology*, Bolyai Soc. Math. Stud. 26 (2014), §1.2, on Floer strips with Lagrangian boundary.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open StripSobolev (stripMeasure continuousValueIccExtend fst_ae_eq_continuousValueIccExtend)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : Submodule ℝ V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **Near a regular Floer strip, the Floer strips are parametrized by `ℝⁿ`.** Let `2 < p < ∞`, and
let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero_floerStripSobolevOperator`: `∂t w` and
`J` bounded, `J` and the zeroth-order term `G = -X_{K_s} - J X_{K_t}` continuous and differentiable
in `y` with bounded, continuous, uniformly equicontinuous derivatives `J'` and `G'`, and the
Hamiltonian vector fields differentiable along `w`. Let `w` solve the Floer equation almost
everywhere on the strip, and let its linearized operator
`D_w : W^{1,p}_F(ℝ × [0, 1], V) → Lᵖ` be Fredholm and onto, of index `n`. Then a neighbourhood of
`0` in the set of increments `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F` for which `u = w + ξ` solves the Floer
equation weakly is homeomorphic to an open subset of `ℝⁿ`, by a chart sending `0`, the strip `w`
itself, to `0`. -/
theorem exists_openPartialHomeomorph_setOf_ae_floer_continuousValueIccExtend (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFw : ∀ᵐ z ∂stripMeasure, ω.floerOperator J Ks Kt w z = 0)
    (hFred : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).IsFredholm)
    (hsurj : Function.Surjective (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w)) {n : ℕ}
    (hn : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).index = n) :
    ∃ φ : OpenPartialHomeomorph {x : StripSobolev.W1p F₀ F₁ p | ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + continuousValueIccExtend F₀ F₁ p x z) +
          J z (w z + continuousValueIccExtend F₀ F₁ p x z)
            (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (Kt z) (w z + continuousValueIccExtend F₀ F₁ p x z)) = 0}
        (Fin n → ℝ),
      ∃ h0, ⟨0, h0⟩ ∈ φ.source ∧ φ ⟨0, h0⟩ = 0 :=
  exists_openPartialHomeomorph_setOf_ae_floer_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K
    hG'u hFw (quasilinearLinearization_zero_eq_floerStripSobolevOperator hp hpt hJc hJ'c hG'c hw
      hwB hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hFred hsurj hn

/-- **A Floer strip whose linearization is injective with closed range is isolated.** Under the
hypotheses on the data of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floer_continuousValueIccExtend`, let
`w` solve the Floer equation almost everywhere on the strip, and let its linearized operator
`D_w : W^{1,p}_F(ℝ × [0, 1], V) → Lᵖ` be injective with closed range. Then `0` is not an
accumulation point of the set of increments `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F` for which `w + ξ`
solves the Floer equation weakly. -/
theorem not_accPt_setOf_ae_floer_continuousValueIccExtend_of_injective (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFw : ∀ᵐ z ∂stripMeasure, ω.floerOperator J Ks Kt w z = 0)
    (hinj : Function.Injective (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w))
    (hclosed : IsClosed (Set.range (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w))) :
    ¬ AccPt (0 : StripSobolev.W1p F₀ F₁ p) (𝓟 {x | ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValueIccExtend F₀ F₁ p x z) +
        J z (w z + continuousValueIccExtend F₀ F₁ p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValueIccExtend F₀ F₁ p x z)) = 0}) :=
  not_accPt_setOf_ae_floer_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValueIccExtend hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K
    hG'u hFw (quasilinearLinearization_zero_eq_floerStripSobolevOperator hp hpt hJc hJ'c hG'c hw
      hwB hJC hJ'K hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hinj hclosed

/-- **A rigid regular Floer strip is isolated.** Under the hypotheses on the data of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floer_continuousValueIccExtend`, let
`w` solve the Floer equation almost everywhere on the strip, and let its linearized operator
`D_w : W^{1,p}_F(ℝ × [0, 1], V) → Lᵖ` be onto, of index `0`, with finite-dimensional kernel. Then
`0` is not an accumulation point of the set of increments `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F` for which
`w + ξ` solves the Floer equation weakly. -/
theorem not_accPt_setOf_ae_floer_continuousValueIccExtend_of_index_eq_zero (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hKt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFw : ∀ᵐ z ∂stripMeasure, ω.floerOperator J Ks Kt w z = 0)
    (hsurj : Function.Surjective (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w))
    (hfin : FiniteDimensional ℝ (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).ker)
    (hindex : (ω.floerStripSobolevOperator p F₀ F₁ J Ks Kt w).index = 0) :
    ¬ AccPt (0 : StripSobolev.W1p F₀ F₁ p) (𝓟 {x | ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValueIccExtend F₀ F₁ p x z) +
        J z (w z + continuousValueIccExtend F₀ F₁ p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValueIccExtend F₀ F₁ p x z)) = 0}) :=
  not_accPt_setOf_ae_floer_continuousValueIccExtend_of_injective hp hpt hJc hGc hJ'c hG'c hw hwB
    hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hKt hFw
    (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfin hsurj hindex).injective
    (by rw [hsurj.range_eq]; exact isClosed_univ)

end TauCeti.SymplecticForm
