/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.Cover
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Generic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# Generic regularity of Floer cylinders near a compact set

Let `(V, ω)` be a finite-dimensional symplectic vector space, `(J, K_s, K_t)` Floer data on the
cylinder, which may depend on `s` as the data of a continuation map do, and `w` a reference map.
When `w` itself solves the Floer equation of `(J, K_s, K_t)` almost everywhere, the weak Floer
cylinders near `w` are the zeros of the Floer section `S` around `w`
(`TauCeti.SymplecticForm.floerSection`) on `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`, and the derivative of
`S` at a zero `x = (ξ, ξ_s, ξ_t)` is the linearized Floer operator `D_u` along `u = w + ξ`
(`TauCeti.SymplecticForm.hasStrictFDerivAt_floerSection_floerSobolevOperator`). Transversality
perturbs `K_s` by finitely many Hamiltonian variations `δK₁, …, δK_N` with weights `c ∈ ℝᴺ`; for
such `w` the weak Floer cylinders of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` near `w` are the
zeros at `c` of the parametric Floer section (`TauCeti.SymplecticForm.perturbedFloerSection`,
`TauCeti.SymplecticForm.perturbedFloerSection_eq_zero_iff`). The theorems below do not assume that
`w` solves the Floer equation: for a general `w` they concern the zeros of these sections, which at
`c = 0` are the solutions of `F(w + ξ) = F(w)`. Below, the perturbed cylinders are these zeros; they
are perturbed Floer cylinders when `F(J, K_s, K_t)(w) = 0`.

This file proves generic regularity near a compact set `Z` of increments at which `D_u` is Fredholm
of index at most `0` or at most `1`, together with the hypotheses under which Hamiltonian variations
detect its cokernel. Then there are finitely many smooth variations `δKᵢ` of compact support in any
prescribed neighbourhood of the graphs of the maps `w + ξ` over a nonempty open subset of the open
strip `ℝ × (0, 1)`, and a neighbourhood `U'` of `Z × {0}` in the increments and weights, with the
following property for all weights `c` in a residual, hence dense, subset of `ℝᴺ`.

* **Index at most `0`.** There are finitely many perturbed cylinders `(x, c) ∈ U'`, and at each of
  them the linearized operator of the perturbed data is bijective
  (`exists_hamiltonianVariations_mem_residual_forall_bijective_fderiv_floerSection`, in the
  namespace `TauCeti.SymplecticForm`). This is the case of the rigid cylinders counted by a
  continuation map.
* **Index at most `1`.** At each perturbed cylinder `(x, c) ∈ U'` the linearized operator of the
  perturbed data is onto and Fredholm of index at most `1`, so its kernel, the expected tangent
  space, has dimension at most `1`
  (`exists_hamiltonianVariations_mem_residual_forall_surjective_fderiv_floerSection`, in the
  namespace `TauCeti.SymplecticForm`). This is the case of the one-dimensional moduli spaces whose
  broken ends show that a continuation map is a chain map. The Sard–Smale theorem asks the section
  to be `C²` here, which it is when the data have bounded and uniformly continuous second
  derivatives in the value (`TauCeti.SymplecticForm.contDiff_two_floerSection`).

The variations are those of
`exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection`, in the
namespace `TauCeti.SymplecticForm`, whose universal operator is onto near `Z × {0}`. The
generic regularity of zeros of a parametric Floer section with this property is the case `ρ = 1` of
the statement for conformal Floer sections on surfaces with cylindrical ends
(`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Generic`).

The variations depend on `s`, so the perturbed data are not translation invariant, and the theorems
do not by themselves give regular data for the Floer differential. The compactness of `Z`, and the
regularity of `u` and the Fredholm property of `D_u` at each of its points, are hypotheses.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerSection`: for any finite family of
  variations whose universal operator is onto near `Z × {0}`, `C^(n+1)` Floer sections and Fredholm
  derivatives of index at most `n` on `Z`, the zeros near `Z × {0}` are regular for residually many
  weights.
* `exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerSection`: the same for a compact set
  `Z` and index at most `0`, where the zeros are nondegenerate and finite in number.
* `exists_hamiltonianVariations_mem_residual_forall_bijective_fderiv_floerSection`: near a compact
  set of rigid zeros of the Floer section, such as rigid Floer cylinders when `w` is one, finitely
  many Hamiltonian variations of compact support make every perturbed zero nondegenerate, and their
  number finite, for weights in a residual set.
* `exists_hamiltonianVariations_mem_residual_forall_surjective_fderiv_floerSection`: near a compact
  set of zeros of the Floer section of index at most `1`, such as Floer cylinders when `w` is one,
  for data with bounded, uniformly continuous second derivatives, finitely many Hamiltonian
  variations of compact support make every perturbed zero regular, for weights in a residual set.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space and the choice of
  finitely many perturbations over a compact moduli space) and Appendix A.5 (the Sard–Smale
  theorem).
-/

public section

open MeasureTheory Filter Topology Function Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Regular zeros of a parametric Floer section -/

section Residual

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}
  {X : Submodule ℝ (Lp (V × V × V) p μ)} {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {d : ι → Lp V p μ}

/-- **Regular zeros near a set of zeros of bounded index.** Let `X` be complete and second
countable, as `W^{1,p}` of the cylinder is for `p < ∞`, let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.contDiff_perturbedFloerSection_of_contDiff`, and let the Floer sections `S`
of `(J, K_s, K_t)` and `Sᵢ` of `(J, K_s + δKᵢ, K_t)` around `w` be `C^(n+1)`. Let `Z` be a set of
increments such that near `Z × {0}` the universal operator, the derivative of the parametric Floer
section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ`, is onto, and at every `x ∈ Z` the derivative of `S` is Fredholm
of index at most `n`.

Then there is a neighbourhood `U'` of `Z × {0}` such that for all weights `c` in a residual subset
of `ℝᴺ` every zero `(x, c) ∈ U'` is regular: the derivative at `x` of the Floer section of the
perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto, and it is Fredholm of index at most `n`. -/
theorem exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerSection
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {n : ℕ}
    (hS : ContDiff ℝ (n + 1) (ω.floerSection e J Ks Kt w))
    (hSs : ∀ i, ContDiff ℝ (n + 1) (ω.floerSection e J (fun z y ↦ Ks z y + δK i z y) Kt w))
    {Z : Set X}
    (hsurj : ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
      Surjective (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) xc))
    (hD : ∀ x ∈ Z, (fderiv ℝ (ω.floerSection e J Ks Kt w) x).IsFredholm ∧
      (fderiv ℝ (ω.floerSection e J Ks Kt w) x).index ≤ n) :
    ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : ι → ℝ | ∀ x, (x, c) ∈ U' →
      ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
        Surjective (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) ∧
        (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).IsFredholm ∧
        (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).index ≤ n} ∈
      residual (ι → ℝ) := by
  simp only [← floerConformalZerothOrder_one] at hGc hGsc hG hGs
  simp only [← floerConformalSection_one] at hS hSs hD ⊢
  simp only [← perturbedFloerConformalSection_one] at hsurj ⊢
  exact exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerConformalSection he
    (.of_forall mem_univ) hJc.continuousOn hGc.continuousOn (fun i ↦ (hGsc i).continuousOn)
    aemeasurable_const hw (by simpa using hwB) hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK hS hSs hsurj hD

/-- **Finitely many nondegenerate zeros near a compact set of rigid zeros.** Let `X` be complete and
second countable, as `W^{1,p}` of the cylinder is for `p < ∞`, and let the data satisfy the
hypotheses of `TauCeti.SymplecticForm.contDiff_perturbedFloerSection`. Let `Z` be a compact set of
increments such that near `Z × {0}` the universal operator, the derivative of the parametric Floer
section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ`, is onto, and at every `x ∈ Z` the derivative of the Floer
section `S` of `(J, K_s, K_t)` is Fredholm of index at most `0`.

Then there is a neighbourhood `U'` of `Z × {0}` such that for all weights `c` in a residual subset
of `ℝᴺ` there are finitely many zeros `(x, c) ∈ U'`, and each is nondegenerate: the derivative at
`x` of the Floer section of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is bijective. -/
theorem exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerSection
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hGsc : ∀ i, Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hGs'c : ∀ i, Continuous (uncurry (Gs' i)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y,
      HasFDerivAt (ω.floerZerothOrder J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    {Z : Set X} (hZ : IsCompact Z)
    (hsurj : ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
      Surjective (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w d) xc))
    (hD : ∀ x ∈ Z, (fderiv ℝ (ω.floerSection e J Ks Kt w) x).IsFredholm ∧
      (fderiv ℝ (ω.floerSection e J Ks Kt w) x).index ≤ 0) :
    ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : ι → ℝ |
      {x | (x, c) ∈ U' ∧ ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0}.Finite ∧
      ∀ x, (x, c) ∈ U' → ω.perturbedFloerSection e J Ks Kt δK w d (x, c) = 0 →
        Bijective (fderiv ℝ (ω.floerSection e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x)} ∈
      residual (ι → ℝ) := by
  simp only [← floerConformalZerothOrder_one] at hGc hGsc hG hGs
  simp only [← floerConformalSection_one] at hD ⊢
  simp only [← perturbedFloerConformalSection_one] at hsurj ⊢
  exact exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerConformalSection he
    (.of_forall mem_univ) hJc.continuousOn hGc.continuousOn (fun i ↦ (hGsc i).continuousOn)
    hJ'c.continuousOn hG'c.continuousOn (fun i ↦ (hGs'c i).continuousOn) aemeasurable_const hw
    (by simpa using hwB) hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK hZ hsurj hD

end Residual

/-! ### Hamiltonian variations along a compact set of Floer cylinders -/

section Cylinder

open CylinderSobolev (continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

/- The operator-space shortcuts of `TauCeti.Analysis.Normed.Operator.Trilinear`, under which
instance search finds the norm on the space `V →L[ℝ] V →L[ℝ] V →L[ℝ] V` of second derivatives of
the first-order coefficient. -/
attribute [local instance] instNormedAddCommGroupBilinOp instNormedSpaceBilinOp
  instNormedAddCommGroupTrilinOp instNormedSpaceTrilinOp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- The common first step of the generic regularity theorems below: one finite family of smooth
variations `δKᵢ` of compact support in `W` over `O`, whose universal operator is onto near
`Z × {0}`, together with bounds on the derivatives in the value of the zeroth-order terms of the
varied data and, at every `x ∈ Z`, the identification of the derivative of the Floer section with
the linearized operator `D_u`. -/
private theorem exists_hamiltonianVariations_forall_norm_le_and_fderiv_eq_floerSobolevOperator
    [UniformConvexSpace V] (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (CylinderSobolev.W1p V p)} (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂stripMeasure, fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ,
      ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (w z + continuousValue p x z) ∘L
      J z (w z + continuousValue p x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (w + ⇑(continuousValue p x)) z)
    (hD : ∀ x ∈ Z, (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x))).IsFredholm)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p stripMeasure),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∩ O ×ˢ univ ∧
        d i =ᵐ[stripMeasure] fun z ↦ ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
          ω.floerOperator J Ks Kt w z) ∧
      (∃ Ls : Fin n → ℝ≥0, ∀ i z y,
        ‖G' z y - fderiv ℝ (ω.hamiltonianVectorField (δK i z)) y‖ ≤ Ls i) ∧
      (∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
        Surjective (fderiv ℝ (ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d) xc)) ∧
      ∀ x ∈ Z, fderiv ℝ (ω.floerSection (continuousValue p) J Ks Kt w) x =
        ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x)) := by
  -- One finite family of variations, supported in `W` over `O`, makes the universal operator onto
  -- near `Z × {0}`.
  obtain ⟨n, δK, d, hδK, hev⟩ :=
    exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection
      hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hZ hXs hXt hx hxB hJu hJJ
      hKsu hKtu hu (fun x hxZ ↦ (hD x hxZ).isClosed_range) (fun x hxZ ↦ (hD x hxZ).finite_coker)
      hO hOne hOΩ (W := W ∩ O ×ˢ univ)
      fun x hxZ z hz ↦ inter_mem (hW x hxZ z hz) (prod_mem_nhds (hO.mem_nhds hz) univ_mem)
  -- The variations are `C²` with compact support, so the derivatives in the value of the
  -- zeroth-order terms of the varied data stay bounded.
  choose M hM using fun i ↦ ω.exists_bound_fderiv_hamiltonianVectorField
    ((hδK i).1.of_le (WithTop.coe_le_coe.2 le_top)) (hδK i).2.1
  refine ⟨n, δK, d, hδK, ⟨fun i ↦ L + M i, fun i z y ↦ (norm_sub_le _ _).trans
    (by push_cast; exact add_le_add (hG'K z y) (hM i z y))⟩, hev, fun x hxZ ↦ ?_⟩
  -- At `x ∈ Z` the derivative of the Floer section is the linearized operator `D_u`.
  obtain ⟨B', hB'⟩ := hxB x hxZ
  exact (hasStrictFDerivAt_floerSection_floerSobolevOperator hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ
    hJ'K hJ'u hG hG'K hG'u x (hXs x hxZ) (hXt x hxZ) (hx x hxZ) hB').hasFDerivAt.fderiv

/-- **Generic regularity and finiteness of rigid Floer cylinders near a compact set.** Let
`2 < p < ∞`, let `V` be uniformly convex, and let the Floer data `(J, K_s, K_t)` and the reference
map `w` satisfy the hypotheses of `TauCeti.SymplecticForm.contDiff_floerSection`, with `K_s(z)`
differentiable. Let `Z` be a compact set of increments in `W^{1,p}` of the cylinder, such as a
compact moduli space of continuation cylinders near `w` when `w` is one, at each point
`x = (ξ, ξ_s, ξ_t)` of which the map `u = w + ξ` satisfies the hypotheses of
`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerSection_sup_span_eq_top`, except that the
linearized Floer operator `D_u` on `W^{1,p}` is now asked to be Fredholm of index at most `0`. Let
`W` be a neighbourhood of the graphs of all these maps `u` over a nonempty open subset `O` of the
open strip `ℝ × (0, 1)`.

Then there are finitely many smooth variations `δKᵢ` of `K_s`, of compact support in `W` over `O`,
with classes `dᵢ` of the changes `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer
operator, and a neighbourhood `U'` of `Z × {0}`, such that for all weights `c` in a residual subset
of `ℝᴺ` the parametric Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ` has finitely many zeros
`(x, c) ∈ U'`, and each is nondegenerate: the derivative at `x` of the Floer section of the
perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is bijective. The theorem does not assume that `w` solves
the Floer equation; when `F(J, K_s, K_t)(w) = 0` almost everywhere, these zeros are the weak Floer
cylinders of the perturbed data (`TauCeti.SymplecticForm.perturbedFloerSection_eq_zero_iff`). -/
theorem exists_hamiltonianVariations_mem_residual_forall_bijective_fderiv_floerSection
    [UniformConvexSpace V] (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (CylinderSobolev.W1p V p)} (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂stripMeasure, fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ,
      ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (w z + continuousValue p x z) ∘L
      J z (w z + continuousValue p x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (w + ⇑(continuousValue p x)) z)
    (hD : ∀ x ∈ Z, (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x))).IsFredholm)
    (hind : ∀ x ∈ Z,
      (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x))).index ≤ 0)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p stripMeasure),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∩ O ×ˢ univ ∧
        d i =ᵐ[stripMeasure] fun z ↦ ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
          ω.floerOperator J Ks Kt w z) ∧
      ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : Fin n → ℝ |
        {x | (x, c) ∈ U' ∧
          ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0}.Finite ∧
        ∀ x, (x, c) ∈ U' →
          ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0 →
          Bijective (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x)} ∈ residual (Fin n → ℝ) := by
  obtain ⟨n, δK, d, hδK, ⟨Ls, hLs⟩, hev, hfd⟩ :=
    exists_hamiltonianVariations_forall_norm_le_and_fderiv_eq_floerSobolevOperator
      hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hZ hXs hXt hx hxB hJu hJJ
      hKsu hKtu hu hD hO hOne hOΩ hW
  refine ⟨n, δK, d, hδK, ?_⟩
  -- The variations are `C²` with compact support, so they keep the controls on the zeroth-order
  -- term under which the parametric section is `C¹`.
  have h₂ (i : Fin n) : ContDiff ℝ 2 (uncurry (δK i)) :=
    (hδK i).1.of_le (WithTop.coe_le_coe.2 le_top)
  -- `W^{1,p}` of the cylinder is second countable for `p < ∞`, as the Sard–Smale theorem needs.
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  refine exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerSection
    (fst_ae_eq_continuousValue hp hpt) hJc hGc
    (fun i ↦ continuous_floerZerothOrder_add hGc hKs ((h₂ i).of_le one_le_two)) hJ'c hG'c
    (Gs' := fun i z y ↦ G' z y - fderiv ℝ (ω.hamiltonianVectorField (δK i z)) y)
    (fun i ↦ hG'c.sub (ω.continuous_fderiv_hamiltonianVectorField_uncurry (h₂ i)))
    hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u
    (fun i z ↦ hasFDerivAt_floerZerothOrder_add (hG z) (hKs z) (h₂ i)) hLs
    (fun i ↦ hG'u.sub (ω.uniformEquicontinuous_fderiv_hamiltonianVectorField (h₂ i) (hδK i).2.1))
    hKs (fun i z ↦ ((h₂ i).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
    hZ hev fun x hxZ ↦ ?_
  rw [hfd x hxZ]
  exact ⟨hD x hxZ, hind x hxZ⟩

/-- **Generic regularity of Floer cylinders of index at most one near a compact set.** Let
`2 < p < ∞`, let `V` be uniformly convex, and let the Floer data `(J, K_s, K_t)` and the reference
map `w` satisfy the hypotheses of `TauCeti.SymplecticForm.contDiff_two_floerSection`, with `K_s(z)`
differentiable, so that the Floer section around `w` is `C²`. Let `Z` be a compact set of increments
in `W^{1,p}` of the cylinder, such as a compact moduli space of Floer cylinders near `w` when `w`
is one, at each point `x = (ξ, ξ_s, ξ_t)` of which the map `u = w + ξ` satisfies the hypotheses of
`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerSection_sup_span_eq_top`, except that the
linearized Floer operator `D_u` on `W^{1,p}` is now asked to be Fredholm of index at most `1`. Let
`W` be a neighbourhood of the graphs of all these maps `u` over a nonempty open subset `O` of the
open strip `ℝ × (0, 1)`.

Then there are finitely many smooth variations `δKᵢ` of `K_s`, of compact support in `W` over `O`,
with classes `dᵢ` of the changes `F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w)` of the Floer
operator, and a neighbourhood `U'` of `Z × {0}`, such that for all weights `c` in a residual subset
of `ℝᴺ` every zero `(x, c) ∈ U'` of the parametric Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ` is
regular: the derivative at `x` of the Floer section of the perturbed data
`(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto, and it is Fredholm of index at most `1`. The theorem does not
assume that `w` solves the Floer equation; when `F(J, K_s, K_t)(w) = 0` almost everywhere, these
zeros are the weak Floer cylinders of the perturbed data
(`TauCeti.SymplecticForm.perturbedFloerSection_eq_zero_iff`). -/
theorem exists_hamiltonianVariations_mem_residual_forall_surjective_fderiv_floerSection
    [UniformConvexSpace V] (hp : 2 < p) (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V}
    {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    (hJ''c : Continuous (uncurry J'')) (hG''c : Continuous (uncurry G''))
    (hw : AEStronglyMeasurable w stripMeasure) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (CylinderSobolev.W1p V p)} (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂stripMeasure, fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1) =
      fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ,
      ∀ᵐ z ∂stripMeasure, ‖fderiv ℝ (w + ⇑(continuousValue p x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (w z + continuousValue p x z) ∘L
      J z (w z + continuousValue p x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (w + ⇑(continuousValue p x)) z)
    (hD : ∀ x ∈ Z, (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x))).IsFredholm)
    (hind : ∀ x ∈ Z,
      (ω.floerSobolevOperator p J Ks Kt (w + ⇑(continuousValue p x))).index ≤ 1)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p stripMeasure),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∩ O ×ˢ univ ∧
        d i =ᵐ[stripMeasure] fun z ↦ ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
          ω.floerOperator J Ks Kt w z) ∧
      ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : Fin n → ℝ | ∀ x, (x, c) ∈ U' →
        ω.perturbedFloerSection (continuousValue p) J Ks Kt δK w d (x, c) = 0 →
          Surjective (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) ∧
          (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).IsFredholm ∧
          (fderiv ℝ (ω.floerSection (continuousValue p) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).index ≤ 1} ∈
        residual (Fin n → ℝ) := by
  -- The bounded second derivatives make the first derivatives uniformly Lipschitz in the value.
  have hJ'u : UniformEquicontinuous J' := LipschitzWith.uniformEquicontinuous J' M fun z ↦
    lipschitzWith_of_norm_hasFDerivAt_le (hJ' z) (hJ''K z)
  have hG'u : UniformEquicontinuous G' := LipschitzWith.uniformEquicontinuous G' N fun z ↦
    lipschitzWith_of_norm_hasFDerivAt_le (hG' z) (hG''K z)
  obtain ⟨n, δK, d, hδK, ⟨Ls, hLs⟩, hev, hfd⟩ :=
    exists_hamiltonianVariations_forall_norm_le_and_fderiv_eq_floerSobolevOperator
      hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hZ hXs hXt hx hxB hJu hJJ
      hKsu hKtu hu hD hO hOne hOΩ hW
  refine ⟨n, δK, d, hδK, ?_⟩
  -- The variations are smooth with compact support, so the Floer sections of the varied data are
  -- `C²` as well.
  have h₃ (i : Fin n) : ContDiff ℝ 3 (uncurry (δK i)) :=
    (hδK i).1.of_le (WithTop.coe_le_coe.2 le_top)
  have h₂ (i : Fin n) : ContDiff ℝ 2 (uncurry (δK i)) := (h₃ i).of_le (by norm_num)
  have he := fst_ae_eq_continuousValue (V := V) hp hpt
  have hS := contDiff_two_floerSection he hJc hGc hJ'c hG'c hJ''c hG''c hw hwB hJC hJ hJ'K hJ' hJ''K
    hJ''u hG hG'K hG' hG''K hG''u
  have hSs (i : Fin n) := contDiff_two_floerSection_add he hJc hGc hJ'c hG'c hJ''c hG''c hw hwB hJC
    hJ hJ'K hJ' hJ''K hJ''u hG hG'K hG' hG''K hG''u hKs (h₃ i) (hδK i).2.1
  -- `W^{1,p}` of the cylinder is second countable for `p < ∞`, as the Sard–Smale theorem needs.
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  refine exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerSection (n := 1) he hJc hGc
    (fun i ↦ continuous_floerZerothOrder_add hGc hKs ((h₂ i).of_le one_le_two))
    (Gs' := fun i z y ↦ G' z y - fderiv ℝ (ω.hamiltonianVectorField (δK i z)) y)
    hw hwB hJC hJ hJ'K hG hG'K
    (fun i z ↦ hasFDerivAt_floerZerothOrder_add (hG z) (hKs z) (h₂ i)) hLs hKs
    (fun i z ↦ ((h₂ i).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
    (by simpa [one_add_one_eq_two] using hS) (fun i ↦ by simpa [one_add_one_eq_two] using hSs i)
    hev fun x hxZ ↦ ?_
  rw [hfd x hxZ]
  exact ⟨hD x hxZ, by exact_mod_cast hind x hxZ⟩

end Cylinder

end TauCeti.SymplecticForm
