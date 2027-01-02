/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The zero set of the Floer section near a regular Floer cylinder

Let `(V, ω)` be a finite-dimensional symplectic vector space and `w` a Floer cylinder for Floer
data `(J, K_s, K_t)`: `F(w) = ∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0`. The Floer cylinders
near `w` are sought as `u = w + ξ` with an increment `x = (ξ, ξ_s, ξ_t)` in `W^{1,p}(ℝ × S¹, V)`,
`2 < p < ∞`, and they are the zeros of the Floer section
`TauCeti.SymplecticForm.floerSection` around `w`, the map to which the implicit function theorem
applies. This file describes that zero set.

**Zeros are Floer cylinders.** Since `F(w) = 0`, the Floer section vanishes at `x` exactly when
`u = w + ξ` solves the Floer equation weakly,

`∂s w + ξ_s - X_{K_s}(u) + J(u) (∂t w + ξ_t - X_{K_t}(u)) = 0`

almost everywhere, with the weak derivatives `ξ_s`, `ξ_t` of `ξ` in place of its classical ones
(`TauCeti.SymplecticForm.floerSection_eq_zero_iff`); the left-hand side represents the section
(`TauCeti.SymplecticForm.floerSection_ae_eq_of_ae_floerOperator_eq_zero`). This holds on any space
of `Lᵖ` jets with continuous representatives. On the cylinder, elliptic regularity then makes every
zero with `J(z, u z)² = -1` along `u = w + ξ` as regular as the data: for `w`, `J` of class `C^ℓ`
and `K_s`, `K_t` of class `C^(ℓ+1)`, `ℓ ≥ 1`, all of period one in `t`, the map `u` is of class
`C^ℓ`
(`TauCeti.SymplecticForm.contDiff_add_continuousValue_of_floerSection_eq_zero`).

**The local model at a regular cylinder.** The derivative of the Floer section at `0` is the
Sobolev realization `D_w : W^{1,p} → Lᵖ` of the linearized Floer operator along `w`
(`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`). If `D_w` is Fredholm and onto, of
index `n`, the implicit function theorem
(`TauCeti.levelSetChartModel`) gives a chart of a neighbourhood of `w` in the space of these
solutions onto an open subset of `ℝⁿ`, sending `w` to `0`
(`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floer`). So near a regular
cylinder the weak solutions `w + ξ`, `ξ ∈ W^{1,p}`, are parametrized by `ℝⁿ`, `n` the index. If
instead `D_w` is injective with closed range, in particular if it is onto of index zero with
finite-dimensional kernel, `w` is isolated among these weak solutions
(`TauCeti.SymplecticForm.not_accPt_setOf_floerSection_eq_zero_of_injective`,
`TauCeti.SymplecticForm.not_accPt_setOf_floerSection_eq_zero_of_index_eq_zero`). For data
invariant under translation in `s`, a nonstationary cylinder has the nonzero element `∂s w` in the
kernel of `D_w`, so isolation concerns stationary cylinders and the rigid cylinders of
`s`-dependent data, such as continuation cylinders.

**Regular zero sets.** The Floer section is `C¹` (`TauCeti.SymplecticForm.contDiff_floerSection`),
with derivative at `x` the linearization `TauCeti.quasilinearLinearization` of the Floer
coefficients. On `W^{1,p}`, `2 < p < ∞`, this is `D_{w + ξ}` under the hypotheses of
`TauCeti.SymplecticForm.quasilinearLinearization_eq_floerSobolevOperator`: there the classical
`t`-derivative of `w + ξ` agrees almost everywhere with `∂t w + ξ_t` and is essentially bounded,
and the Hamiltonian vector fields are differentiable along `w + ξ`. If this linearization is
Fredholm and onto of index `n` at every zero, the zero set is a `C¹` manifold of dimension `n`
(`TauCeti.SymplecticForm.isManifold_setOf_floerSection_eq_zero`), by
`TauCeti.isManifold_levelSet`. If it is injective with closed range at every zero in a set `K` on
which the zero set is compact, only finitely many zeros lie in `K`
(`TauCeti.SymplecticForm.finite_setOf_floerSection_eq_zero_inter`): a compact family of rigid
regular cylinders is finite, which is what a count of rigid cylinders needs once compactness has
placed them in such a set.

**Any space of jets.** The chart near a regular solution and the isolation of a solution whose
linearization is injective with closed range hold on every complete space of `Lᵖ` jets with
continuous representatives, for the set of weak solutions
(`TauCeti.SymplecticForm.`
`exists_openPartialHomeomorph_setOf_ae_floer_of_quasilinearLinearization_eq`,
`TauCeti.SymplecticForm.not_accPt_setOf_ae_floer_of_quasilinearLinearization_eq`). They apply to the
cylinder, and to strips with boundary values in two subspaces
(`TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.ZeroSet`).

## Main results

* `TauCeti.SymplecticForm.floerSection_eq_zero_iff` and
  `TauCeti.SymplecticForm.setOf_floerSection_eq_zero_eq_setOf_ae_floer`: the zeros of the Floer
  section around a Floer cylinder are the weak solutions of the Floer equation.
* `TauCeti.SymplecticForm.contDiff_add_continuousValue_of_floerSection_eq_zero`: on the cylinder
  they are as regular as the data, if `J² = -1` along them.
* `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_floerSection_eq_zero` and
  `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floer`: near a regular cylinder
  they are parametrized by `ℝⁿ`, `n` the index.
* `TauCeti.SymplecticForm.not_accPt_setOf_floerSection_eq_zero_of_injective` and
  `TauCeti.SymplecticForm.not_accPt_setOf_floerSection_eq_zero_of_index_eq_zero`: a cylinder
  whose linearization is injective with closed range is isolated.
* `TauCeti.SymplecticForm.`
  `exists_openPartialHomeomorph_setOf_ae_floer_of_quasilinearLinearization_eq` and
  `TauCeti.SymplecticForm.not_accPt_setOf_ae_floer_of_quasilinearLinearization_eq`: the same local
  descriptions of the weak solutions on any complete space of jets.
* `TauCeti.SymplecticForm.isManifold_setOf_floerSection_eq_zero`: a regular zero set of constant
  index `n` is a `C¹` manifold of dimension `n`.
* `TauCeti.SymplecticForm.finite_setOf_floerSection_eq_zero_inter`: a compact piece of the zero set
  along which the linearization is injective with closed range is finite.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix A.3.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 2.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Zeros of the Floer section are Floer cylinders -/

section Zeros

variable {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- The weak Floer expression of `w + ξ` is the pointwise formula of the Floer section plus the
Floer operator of `w`. -/
private theorem weakFloer_eq_add_floerOperator (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (w : ℝ × ℝ → V) (z : ℝ × ℝ) (v a b : V) :
    fderiv ℝ w z (1, 0) + a - ω.hamiltonianVectorField (Ks z) (w z + v) +
        J z (w z + v) (fderiv ℝ w z (0, 1) + b - ω.hamiltonianVectorField (Kt z) (w z + v)) =
      a + (J z (w z + v) (fderiv ℝ w z (0, 1) + b) - J z (w z) (fderiv ℝ w z (0, 1))) +
          (ω.floerZerothOrder J Ks Kt z (w z + v) - ω.floerZerothOrder J Ks Kt z (w z)) +
        ω.floerOperator J Ks Kt w z := by
  rw [floerOperator_eq_add_floerZerothOrder, floerZerothOrder_def, floerZerothOrder_def,
    map_sub]
  abel

section

variable (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
  (hJc : Continuous (Function.uncurry J))
  (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
  (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
  (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
  (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
  (hFw : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0) (x : X)
include he hJc hGc hw hwB hJC hJL hGL hFw

/-- **The Floer section around a Floer cylinder is the weak Floer expression.** Let `e` give
continuous representatives of the values of the elements of `X`, let `∂t w` be bounded, and let `J`
and the zeroth-order term `G = -X_{K_s} - J X_{K_t}` be continuous in `(z, y)` and Lipschitz in `y`
uniformly in `z`, with `J` bounded. If `w` solves the Floer equation almost everywhere, then the
Floer section around `w` at `x = (ξ, ξ_s, ξ_t)` is represented by
`∂s w + ξ_s - X_{K_s}(u) + J(u) (∂t w + ξ_t - X_{K_t}(u))`, where `u = w + ξ`, with `ξ` read through
`e x`. -/
theorem floerSection_ae_eq_of_ae_floerOperator_eq_zero :
    ω.floerSection e J Ks Kt w x =ᵐ[μ] fun z ↦
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) := by
  filter_upwards [floerSection_apply_ae he hJc hGc hw hwB hJC hJL hGL x, hFw] with z hz hFz
  rw [weakFloer_eq_add_floerOperator, hz, hFz, add_zero]

/-- **The zeros of the Floer section are the weak Floer cylinders.** Under the hypotheses of
`TauCeti.SymplecticForm.floerSection_ae_eq_of_ae_floerOperator_eq_zero`, the Floer section around
`w` vanishes at `x = (ξ, ξ_s, ξ_t)` exactly when `u = w + ξ`, with `ξ` read through `e x`, solves
the Floer equation weakly: `∂s w + ξ_s - X_{K_s}(u) + J(u) (∂t w + ξ_t - X_{K_t}(u)) = 0` almost
everywhere. -/
theorem floerSection_eq_zero_iff :
    ω.floerSection e J Ks Kt w x = 0 ↔ ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0 := by
  have h := floerSection_ae_eq_of_ae_floerOperator_eq_zero he hJc hGc hw hwB hJC hJL hGL hFw x
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨fun h0 ↦ h.symm.trans h0, fun h1 ↦ h.trans h1⟩

end

end Zeros

open CylinderSobolev (continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

variable {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {w : ℝ × ℝ → V}

/-- **Zeros of the Floer section on the cylinder are as regular as the data.** Let `2 < p < ∞` and
`1 ≤ ℓ ≤ ∞`, let `w` and `J` be of class `C^ℓ` and `K_s`, `K_t` of class `C^(ℓ+1)`, jointly in all
variables and of period one in `t`. Let `∂t w` and `J` be bounded, and `J` and the zeroth-order
term `G = -X_{K_s} - J X_{K_t}` Lipschitz in `y` uniformly in `z`, and let `w` solve the Floer
equation almost everywhere on the strip. If the Floer section on `W^{1,p}(ℝ × S¹, V)` around `w`
vanishes at `x = (ξ, ξ_s, ξ_t)` and `J(z, u z)² = -1` along `u = w + ξ`, then `u` is of class
`C^ℓ`. -/
theorem contDiff_add_continuousValue_of_floerSection_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hJ : ContDiff ℝ ℓ fun y : (ℝ × ℝ) × V ↦ J y.1 y.2)
    (hKs : ContDiff ℝ (ℓ + 1) (Function.uncurry Ks))
    (hKt : ContDiff ℝ (ℓ + 1) (Function.uncurry Kt))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hw : ContDiff ℝ ℓ w)
    (hwper : ∀ s t, w (s, t + 1) = w (s, t)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z)) (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hFw : ∀ᵐ z ∂stripMeasure, ω.floerOperator J Ks Kt w z = 0) {x : CylinderSobolev.W1p V p}
    (hJ2 : ∀ᵐ z ∂stripMeasure,
      J z (w z + continuousValue p x z) * J z (w z + continuousValue p x z) = -1)
    (hx : ω.floerSection (continuousValue p) J Ks Kt w x = 0) :
    ContDiff ℝ ℓ fun z ↦ w z + continuousValue p x z := by
  have hXs := ω.contDiff_hamiltonianVectorField_uncurry (n := ℓ) hKs
  have hXt := ω.contDiff_hamiltonianVectorField_uncurry (n := ℓ) hKt
  have hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)) :=
    (hXs.neg.sub (hJ.clm_apply hXt)).continuous.congr fun y ↦
      (ω.floerZerothOrder_def J Ks Kt y.1 y.2).symm
  refine ω.contDiff_add_continuousValue_of_ae_floer hp hpt hℓ hJ hKs hKt hJper hKsper hKtper hw
    hwper x hJ2 ?_
  exact (floerSection_eq_zero_iff (fst_ae_eq_continuousValue hp hpt) hJ.continuous hGc
    hw.continuous.aestronglyMeasurable hwB hJC hJL hGL hFw x).1 hx

/-! ### The local model on any space of jets -/

section JetSpace

variable {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
  {D : X →L[ℝ] Lp V p μ}

/-- **The zeros of the Floer section are the weak Floer solutions, for differentiable data.** This
is `TauCeti.SymplecticForm.floerSection_eq_zero_iff` with the Lipschitz conditions on `J` and on the
zeroth-order term `G = -X_{K_s} - J X_{K_t}` replaced by bounds on their derivatives `J'` and `G'`
in the target point, as an equality of subsets of `X`. -/
theorem setOf_floerSection_eq_zero_eq_setOf_ae_floer
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hFw : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0) :
    {x : X | ω.floerSection e J Ks Kt w x = 0} = {x : X | ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0} :=
  Set.ext <| floerSection_eq_zero_iff he hJc hGc hw hwB hJC
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)) hFw

/-- **Near a regular Floer solution, the Floer solutions are parametrized by `ℝⁿ`.** Let `e` give
continuous representatives of the values of the elements of a complete space `X` of `Lᵖ` jets, let
the data satisfy the hypotheses of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, and let
`w` solve the Floer equation almost everywhere. If the linearization `D` of the Floer coefficients
at `0` is Fredholm and onto, of index `n`, then a neighbourhood of `0` in the set of increments
`x = (ξ, ξ_s, ξ_t) ∈ X` for which `u = w + ξ` solves the Floer equation weakly is homeomorphic to
an open subset of `ℝⁿ`, by a chart sending `0`, the solution `w` itself, to `0`. -/
theorem exists_openPartialHomeomorph_setOf_ae_floer_of_quasilinearLinearization_eq
    [CompleteSpace X] (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hFw : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0)
    (hD : quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 = D)
    (hFred : D.IsFredholm) (hsurj : Function.Surjective D) {n : ℕ} (hn : D.index = n) :
    ∃ φ : OpenPartialHomeomorph {x : X | ∀ᵐ z ∂μ,
        fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + e x z) +
          J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0}
        (Fin n → ℝ),
      ∃ h0, ⟨0, h0⟩ ∈ φ.source ∧ φ ⟨0, h0⟩ = 0 := by
  have hS := hasStrictFDerivAt_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K
    hG'u 0
  rw [hD] at hS
  rw [← setOf_floerSection_eq_zero_eq_setOf_ae_floer he hJc hGc hw hwB hJC hJ hJ'K hG hG'K hFw]
  exact ⟨levelSetChartModel hS (LinearMap.range_eq_top.2 hsurj) hFred.closedComplemented_ker
      hFred.finite_ker ((D.finrank_ker_eq_iff_index_eq hsurj).2 hn) (floerSection_zero ..),
    floerSection_zero .., mem_levelSetChartModel_source .., levelSetChartModel_apply_self ..⟩

/-- **A Floer solution whose linearization is injective with closed range is isolated.** Let `e`
give continuous representatives of the values of the elements of a complete space `X` of `Lᵖ` jets,
let the data satisfy the hypotheses of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, and
let `w` solve the Floer equation almost everywhere. If the linearization `D` of the Floer
coefficients at `0` is injective with closed range, then `0` is not an accumulation point of the
set of increments `x = (ξ, ξ_s, ξ_t) ∈ X` for which `w + ξ` solves the Floer equation weakly. -/
theorem not_accPt_setOf_ae_floer_of_quasilinearLinearization_eq [CompleteSpace X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hFw : ∀ᵐ z ∂μ, ω.floerOperator J Ks Kt w z = 0)
    (hD : quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) 0 = D)
    (hinj : Function.Injective D) (hclosed : IsClosed (Set.range D)) :
    ¬ AccPt (0 : X) (𝓟 {x : X | ∀ᵐ z ∂μ,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p μ) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + e x z) +
        J z (w z + e x z) (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p μ) z).2.2 -
          ω.hamiltonianVectorField (Kt z) (w z + e x z)) = 0}) := by
  have hS := hasStrictFDerivAt_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K
    hG'u 0
  rw [hD] at hS
  rw [← setOf_floerSection_eq_zero_eq_setOf_ae_floer he hJc hGc hw hwB hJC hJ hJ'K hG hG'K hFw]
  exact not_accPt_levelSet_of_injective_of_isClosed_range hS.hasFDerivAt hinj hclosed

end JetSpace

/-! ### The local model at a regular cylinder -/

section LocalModel

variable {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **Near a regular cylinder, the zeros of the Floer section are parametrized by `ℝⁿ`.** Let
`2 < p < ∞`, and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`: `∂t w` and `J` bounded, `J` and the
zeroth-order term `G = -X_{K_s} - J X_{K_t}` continuous and differentiable in `y` with bounded,
continuous, uniformly equicontinuous derivatives `J'` and `G'`, and the Hamiltonian vector fields
differentiable along `w`. If the linearized operator `D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ` is Fredholm
and onto, of index `n`, then a neighbourhood of `0` in the zero set of the Floer section around
`w` is homeomorphic to an open subset of `ℝⁿ`, by a chart sending `0` to `0`. -/
theorem exists_openPartialHomeomorph_setOf_floerSection_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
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
    (hFred : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hsurj : Function.Surjective (ω.floerSobolevOperator p J Ks Kt w)) {n : ℕ}
    (hn : (ω.floerSobolevOperator p J Ks Kt w).index = n) :
    ∃ φ : OpenPartialHomeomorph
        {x : CylinderSobolev.W1p V p | ω.floerSection (continuousValue p) J Ks Kt w x = 0}
        (Fin n → ℝ),
      ⟨0, floerSection_zero ..⟩ ∈ φ.source ∧ φ ⟨0, floerSection_zero ..⟩ = 0 := by
  have hS := hasStrictFDerivAt_floerSection_zero hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u
    hG hG'K hG'u hKs hKt
  have hk := ((ω.floerSobolevOperator p J Ks Kt w).finrank_ker_eq_iff_index_eq hsurj).2 hn
  exact ⟨levelSetChartModel hS (LinearMap.range_eq_top.2 hsurj) hFred.closedComplemented_ker
      hFred.finite_ker hk (floerSection_zero ..),
    mem_levelSetChartModel_source .., levelSetChartModel_apply_self ..⟩

/-- **Near a regular Floer cylinder, the Floer cylinders are parametrized by `ℝⁿ`.** Under the
hypotheses of `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_floerSection_eq_zero`,
let `w` be a Floer cylinder whose linearized operator `D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ` is Fredholm
and onto, of index `n`. Then a neighbourhood of `0` in the set of increments
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}` for which `u = w + ξ` solves the Floer equation weakly,
`∂s w + ξ_s - X_{K_s}(u) + J(u) (∂t w + ξ_t - X_{K_t}(u)) = 0` almost everywhere, is homeomorphic
to an open subset of `ℝⁿ`, by a chart sending `0`, the cylinder `w` itself, to `0`. -/
theorem exists_openPartialHomeomorph_setOf_ae_floer (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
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
    (hFred : (ω.floerSobolevOperator p J Ks Kt w).IsFredholm)
    (hsurj : Function.Surjective (ω.floerSobolevOperator p J Ks Kt w)) {n : ℕ}
    (hn : (ω.floerSobolevOperator p J Ks Kt w).index = n) :
    ∃ φ : OpenPartialHomeomorph {x : CylinderSobolev.W1p V p | ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 -
            ω.hamiltonianVectorField (Ks z) (w z + continuousValue p x z) +
          J z (w z + continuousValue p x z)
            (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (Kt z) (w z + continuousValue p x z)) = 0}
        (Fin n → ℝ),
      ∃ h0, ⟨0, h0⟩ ∈ φ.source ∧ φ ⟨0, h0⟩ = 0 :=
  exists_openPartialHomeomorph_setOf_ae_floer_of_quasilinearLinearization_eq
    (fst_ae_eq_continuousValue hp hpt) hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hFw
    (quasilinearLinearization_zero_eq_floerSobolevOperator hp hpt hJc hJ'c hG'c hw hwB hJC hJ'K
      hG'K (fun z ↦ hJ z _) (fun z ↦ hG z _) hKs hKt) hFred hsurj hn

/-- **A cylinder whose linearization is injective with closed range is isolated.** Under the
hypotheses of `TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`, if the linearized
operator `D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ` along `w` is injective with closed range, then `0` is not
an accumulation point of the zero set of the Floer section around `w`: no other zero lies in some
neighbourhood of `0` in `W^{1,p}`. -/
theorem not_accPt_setOf_floerSection_eq_zero_of_injective (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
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
    (hinj : Function.Injective (ω.floerSobolevOperator p J Ks Kt w))
    (hclosed : IsClosed (Set.range (ω.floerSobolevOperator p J Ks Kt w))) :
    ¬ AccPt (0 : CylinderSobolev.W1p V p)
      (𝓟 {x | ω.floerSection (continuousValue p) J Ks Kt w x = 0}) :=
  not_accPt_levelSet_of_injective_of_isClosed_range
    (hasStrictFDerivAt_floerSection_zero hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG
      hG'K hG'u hKs hKt).hasFDerivAt hinj hclosed

/-- **A rigid regular cylinder is isolated.** Under the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_zero`, if the linearized operator
`D_w : W^{1,p}(ℝ × S¹, V) → Lᵖ` along `w` is onto, of index `0`, with finite-dimensional kernel,
then `0` is not an accumulation point of the zero set of the Floer section around `w`. -/
theorem not_accPt_setOf_floerSection_eq_zero_of_index_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : Continuous (Function.uncurry J))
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
    (hsurj : Function.Surjective (ω.floerSobolevOperator p J Ks Kt w))
    (hfin : FiniteDimensional ℝ (ω.floerSobolevOperator p J Ks Kt w).ker)
    (hindex : (ω.floerSobolevOperator p J Ks Kt w).index = 0) :
    ¬ AccPt (0 : CylinderSobolev.W1p V p)
      (𝓟 {x | ω.floerSection (continuousValue p) J Ks Kt w x = 0}) :=
  not_accPt_levelSet_of_index_eq_zero
    (hasStrictFDerivAt_floerSection_zero hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG
      hG'K hG'u hKs hKt).hasFDerivAt (LinearMap.range_eq_top.2 hsurj) hfin hindex

end LocalModel

/-! ### Regular zero sets -/

section Regular

variable {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} [CompleteSpace X]
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **A regular zero set of the Floer section is a `C¹` manifold of dimension the index.** Let `e`
give continuous representatives of the values of the elements of a complete space `X` of `Lᵖ`
jets, and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`. If at every zero `x` of the Floer section
around `w` its derivative, the linearization `TauCeti.quasilinearLinearization` of the Floer
coefficients at `x`, is Fredholm and onto of index `n`, then the implicit-function charts of
`TauCeti.levelSetChartedSpace` make the zero set a `C¹` manifold modelled on `ℝⁿ`. On the
cylinder `W^{1,p}`, `2 < p < ∞`, this linearization is the linearized Floer operator `D_{w + ξ}`
under the hypotheses of `TauCeti.SymplecticForm.quasilinearLinearization_eq_floerSobolevOperator`:
the classical `t`-derivative of `w + ξ` agrees almost everywhere with `∂t w + ξ_t` and is
essentially bounded, and the Hamiltonian vector fields are differentiable along `w + ξ`. -/
theorem isManifold_setOf_floerSection_eq_zero
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') {n : ℕ}
    (hFred : ∀ x ∈ {x | ω.floerSection e J Ks Kt w x = 0},
      (quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x).IsFredholm)
    (hsurj : ∀ x ∈ {x | ω.floerSection e J Ks Kt w x = 0},
      Function.Surjective (quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x))
    (hindex : ∀ x ∈ {x | ω.floerSection e J Ks Kt w x = 0},
      (quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x).index = n) :
    letI := levelSetChartedSpace (fun x _ ↦ hasStrictFDerivAt_floerSection he hJc hGc hJ'c hG'c hw
      hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x) hFred hsurj hindex
    IsManifold 𝓘(ℝ, Fin n → ℝ) 1 {x | ω.floerSection e J Ks Kt w x = 0} :=
  isManifold_levelSet _ hFred hsurj hindex fun _ _ ↦
    (contDiff_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u).contDiffAt

/-- **A compact family of rigid regular zeros is finite.** Under the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection`, let `S` be a set on which the zero set of
the Floer section around `w` is compact. If at every zero in `S` the linearization
`TauCeti.quasilinearLinearization` of the Floer coefficients is injective with closed range, then
only finitely many zeros of the Floer section lie in `S`. -/
theorem finite_setOf_floerSection_eq_zero_inter
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (Function.uncurry J))
    (hGc : Continuous (Function.uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (Function.uncurry J')) (hG'c : Continuous (Function.uncurry G'))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G') {S : Set X}
    (hS : IsCompact ({x | ω.floerSection e J Ks Kt w x = 0} ∩ S))
    (hinj : ∀ x ∈ {x | ω.floerSection e J Ks Kt w x = 0} ∩ S,
      Function.Injective (quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x))
    (hclosed : ∀ x ∈ {x | ω.floerSection e J Ks Kt w x = 0} ∩ S,
      IsClosed (Set.range
        (quasilinearLinearization e J J' G' w (fun z ↦ fderiv ℝ w z (0, 1)) x))) :
    ({x | ω.floerSection e J Ks Kt w x = 0} ∩ S).Finite :=
  finite_levelSet_inter_of_injective_of_isClosed_range hS
    (fun x _ ↦ (hasStrictFDerivAt_floerSection he hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG
      hG'K hG'u x).hasFDerivAt) hinj hclosed

end Regular

end TauCeti.SymplecticForm
