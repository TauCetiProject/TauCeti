/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Metric
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Gluing two Floer pairs of pants broken at an orbit

Composing two pair-of-pants products counts the configurations at the ends of the one-dimensional
moduli spaces of Floer solutions on the plumbed four-punctured sphere: a pair of pants `u'` on
`S' = ℂ ∖ {0, 1}` whose output converges to an orbit `x`, and a pair of pants `u` on `S` whose
input `q` converges to the same orbit. Gluing `u'` into the input `q` of `u` corrects the pre-glued
composition `w_R = preglueComposition q x u u' R` (`TauCeti.Floer.preglueComposition`), a map on
the plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R`, to an actual solution of the Floer
equation of the plumbed perturbation `K_R = TauCeti.Floer.plumbedPerturbation H_a H_b q (2R)` and
of structures `J_R` that are those of the two pairs of pants off the neck. Here `ψ` is the plumbing
map and `r` the other input of the receiving pair of pants.

The correction is the Newton iteration for the cylindrical metric `ρ_R (ds² + dt²)` of the plumbed
sphere, the weight of a sphere with moving input ends at the centers `c_q`, `ψ(1)` and `c_r`
(`TauCeti.Floer.movingEndsWeight`), with `2 < p < ∞`. Unlike the gluing of a cylinder into an end,
the domain and its weight depend on `R`: the fourth puncture `ψ(1)` moves towards `c_q` as the neck
grows. The iteration therefore runs along a family of domains
(`TauCeti.SymplecticForm.`
`exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry`), whose
inputs, uniform in `R`, are the following; the first three are proved together in
`TauCeti.SymplecticForm.exists_uniform_bounds_preglueComposition`:

* **the Sobolev embeddings** `W^{1,p}_0 → C⁰_b` of the plumbed spheres have norms bounded
  independently of `R`, since the weights of spheres with moving input ends have bounded geometry
  with constants independent of the centers
  (`TauCeti.Floer.exists_forall_norm_continuousValue_movingEndsWeight_le`);
* **a bounded `t`-derivative**: `ρ_R^(-1/2) ∂t w_R` is bounded on the plumbed sphere independently
  of `R`
  (`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le`);
* **a small defect**: `ρ_R^(-1/2) F_R(w_R)` is `O(e^{-κ R})` in `Lᵖ(ρ_R ds dt)` (in the namespace
  `TauCeti.SymplecticForm`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueComposition_le`);
* **uniformly bounded right inverses** of the linearized operators
  `D_{w_R} : W^{1,p}_0 → Lᵖ(ρ_R ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`). They
  are a hypothesis of the conditional gluing theorems; for regular `u` and `u'` they come from the
  right inverses along the two pairs of pants (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition`).

**Classical glued solutions.** For data of class `C^ℓ`, `1 ≤ ℓ ≤ ∞`, with Hamiltonians of class
`C^(ℓ+1)`, the weak solutions are classical: for every large `R` a map of class `C^ℓ` on the plumbed
sphere solves the Floer equation of `K_R` and `J_R` at every point of it and lies within
`C' e^{-κ R}` of `w_R` at every point. The plumbed perturbation is then of class `C^(ℓ+1)` on the
plumbed sphere (`TauCeti.Floer.contDiffOn_uncurry_plumbedPerturbation`), and `w_R` is of class
`C^ℓ` there (`TauCeti.Floer.contDiffOn_preglueComposition`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_exists_norm_le_ae_floerConformal_preglueComposition_add`: given uniformly
  bounded right inverses along the pre-glued compositions, each of them is within `C' e^{-κ R}` in
  `W^{1,p}_0` of a solution of the plumbed Floer equation, for every large `R`.
* `exists_eventually_exists_floerOperator_eq_zero_preglueComposition`: under the same hypotheses
  and for `C^ℓ` data, a classical `C^ℓ` solution lies within `C' e^{-κ R}` of the pre-glued
  composition at every point, for every large `R`.
* `exists_eventually_exists_floerOperator_eq_zero_preglueComposition_of_regular`: the same for
  regular `u` and `u'`, whose linearized operators have bounded right inverses.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit and the associativity
  of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q r : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V}

/-- **The uniform inputs of the Newton step at the pre-glued compositions.** Under the hypotheses
of `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueComposition_le`, let
moreover `u` and `u'` have derivatives at most `B` in the cylindrical metric of `S`, and let
`2 < p < ∞`. Then there are constants `E`, `B'` and `C'`, independent of `R`, such that

* the Sobolev embeddings `W^{1,p}_0 → C⁰_b` of all spheres with three moving input ends have norm
  at most `E`;
* for every large `R`, `ρ_R^(-1/2) ∂t w_R` has norm at most `B'` on the plumbed sphere
  `ℂ ∖ {c_q, ψ(1), c_r}`, for the pre-glued composition `w_R = preglueComposition q x u u' R`;
* for every large `R`, the defect `ρ_R^(-1/2) F_R(w_R)` lies in `Lᵖ(ρ_R ds dt)` with norm at most
  `C' e^{-κ R}`.

These are the inputs, besides the right inverses, of the Newton iteration along the plumbed
spheres. -/
theorem exists_uniform_bounds_preglueComposition
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHas : ∀ p, ContDiff ℝ 1 (uncurry (Ha p)))
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ E B' C' : ℝ,
      (∀ c : Fin 3 → ℂ,
        ‖continuousValue (V := V) p (hasBoundedGeometry_movingEndsWeight c)‖ ≤ E) ∧
      (∀ᶠ R in atTop, ∀ z : ℝ × ℝ,
        (∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i) →
        ‖(√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
          fderiv ℝ (preglueComposition q x u u' R) z (0, 1)‖ ≤ B') ∧
      ∀ᶠ R in atTop,
        MemLp (fun z ↦
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
              ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z)
                  x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z)
                  x Complex.I) (preglueComposition q x u u' R) z) p
          (areaMeasure
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) ∧
        (eLpNorm (fun z ↦
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
              ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z)
                  x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z)
                  x Complex.I) (preglueComposition q x u u' R) z) p
          (areaMeasure
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]))).toReal ≤
          C' * Real.exp (-(κ * R)) := by
  obtain ⟨E, hE⟩ := exists_forall_norm_continuousValue_movingEndsWeight_le (ι := Fin 3) (V := V)
    hp hpt
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le
    hq hrq hr hx hxp (hu.differentiableOn one_ne_zero) (hu'.differentiableOn one_ne_zero) hκ.le
    huB hu'B hux hdux hu'x hdu'x
  obtain ⟨C', hF⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueComposition_le hq hrq
      hr hab hHa hHas hHs hJe hJb hJa hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x p
  exact ⟨E, B', C', hE, hB', hF⟩

/-- **Gluing two Floer pairs of pants broken at an orbit.** Let `q` and `r` be the two inputs of a
pair of pants. Let `u` be a Floer pair of pants for the pair-of-pants data of Hamiltonians `H_b`
and structures `J_b`, and `u'` one for `H_a` and `J_a`, both of class `C¹` on `S = ℂ ∖ {0, 1}`
with derivatives at most `B` in its cylindrical metric, such that the input `q` of `u` and the
output of `u'` carry the same Hamiltonian `H_b(q) = H_a(∞)` and converge in `C¹` to the same orbit
`x` at an exponential rate `κ > 0`, with `J_b` and `J_a` equal to the end structures `J_e(t)` far
out on these ends. Let `J_R` be structures on the plumbed sphere of neck length `2R` which are
`J_b` on the receiving part and pull back to `J_a` on the inserted part. Let `2 < p < ∞`, and let
the data `(J_R, K_R)` with the plumbed perturbation `K_R` satisfy the bounds of the Newton iteration
for every large `R`, with constants independent of `R`.

Suppose that for every large `R` the linearized operator
`D_{w_R} : W^{1,p}_0 → Lᵖ(ρ_R ds dt)` along the pre-glued composition
`w_R = preglueComposition q x u u' R`, on the plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` with its
cylindrical weight `ρ_R` (`TauCeti.Floer.movingEndsWeight`), has a right inverse of norm at most
`C₁`. Then for every large `R` some `ξ ∈ W^{1,p}_0` of norm at most `C' e^{-κ R}` makes `w_R + ξ` a
solution of the Floer equation of `J_R` and `K_R` in jet form, read in the orthonormal frame of the
metric, almost everywhere on the plumbed sphere. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueComposition_add
    (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHas : ∀ p, ContDiff ℝ 1 (uncurry (Ha p)))
    (hHs : ContDiff ℝ 2 (uncurry (Hb q))) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ∀ᶠ R in atTop,
      ContinuousOn (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hGc : ∀ᶠ R in atTop, ContinuousOn (uncurry (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
          (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])),
        (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
              fderiv ℝ (preglueComposition q x u u' R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                Complex.equivRealProdCLM.symm z ≠
                  ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]))) z).2.1 +
          (J R z (preglueComposition q x u u' R z + continuousValue p
              (hasBoundedGeometry_movingEndsWeight
                ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) ξ z)).toLinearMap
            ((√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                fderiv ℝ (preglueComposition q x u u' R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                  Complex.equivRealProdCLM.symm z ≠
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]))) z).2.2) +
          ω.floerConformalZerothOrder
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
              Complex.I) z
            (preglueComposition q x u u' R z + continuousValue p
              (hasBoundedGeometry_movingEndsWeight
                ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) ξ z) = 0 := by
  -- The Sobolev embeddings, the `t`-derivative and the defect are bounded uniformly in `R`.
  obtain ⟨E, B', CF, hE, hB', hF⟩ := ω.exists_uniform_bounds_preglueComposition hq hrq hr hab hHa
    hHas hHs hJe hJb hJa hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x huB hu'B hp hpt
  -- The pre-glued composition is continuous on the plumbed sphere.
  have hxc : ContDiff ℝ 0 x :=
    contDiff_zero.2 (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
  have hw := (eventually_contDiffOn_preglueComposition hq hrq hr hxc hxp (hu.of_le zero_le_one)
    (hu'.of_le zero_le_one)).mono fun _ h ↦ h.continuousOn
  exact ω.exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry
    (w := fun R ↦ preglueComposition q x u u' R)
    (fun R ↦ hasBoundedGeometry_movingEndsWeight _)
    (.of_forall fun _ ↦ finite_compl_setOf_forall_equivRealProdCLM_symm_ne _) hκ hp hpt
    (.of_forall fun _ ↦ hE _) hw hB' hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG
    hG'K hG'L hKs hKt hQ

/-- **Gluing two Floer pairs of pants broken at an orbit gives classical solutions.** Under the
hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_exists_norm_le_ae_floerConformal_preglueComposition_add`, with `1 ≤ ℓ ≤ ∞`, let
moreover the Hamiltonians `H_a(p)` and `H_b(p)` of all ends be of class `C^(ℓ+1)` and of period one,
the pairs of pants `u` and `u'` of class `C^ℓ` on `S`, and, for every large `R`, the structures
`J_R` of class `C^ℓ` on the plumbed sphere times `V`. Suppose that for every large `R` the
linearized operator `D_{w_R}` along the pre-glued composition `w_R = preglueComposition q x u u' R`
has a right inverse of norm at most `C₁`. Then for every large `R` there is a map `w`, of class
`C^ℓ` on the plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R`, which solves the Floer
equation of `J_R` and the plumbed perturbation `K_R` at every point of it and lies within
`C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueComposition
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    (hab : Hb q = Ha inf) (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Ha p)))
    (hHbs : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ ℓ u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ∀ᶠ R in atTop,
      ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i}
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
          (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          (preglueComposition q x u u' R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V,
      ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueComposition q x u u' R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hu₁ := hu.of_le hℓ'
  have hu'₁ := hu'.of_le hℓ'
  -- The Sobolev embeddings, the `t`-derivative and the defect are bounded uniformly in `R`.
  obtain ⟨E, B', CF, hE, hB', hF⟩ := ω.exists_uniform_bounds_preglueComposition hq hrq hr hab hHa
    (fun p ↦ (hHas p).of_le (le_trans hℓ' le_self_add)) ((hHbs q).of_le h2) hJe hJb hJa hJbe hJae
    hx hxp hu₁ hu'₁ huF hu'F hκ hux hdux hu'x hdu'x huB hu'B hp hpt
  -- The orbit, the pre-glued composition and the plumbed perturbation are of class `C^ℓ`, and
  -- `C^(ℓ+1)` for the perturbation, on the plumbed sphere.
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (hHbs q) hx).of_le le_self_add
  have hw := eventually_contDiffOn_preglueComposition hq hrq hr hxℓ hxp hu hu'
  have hK (v : ℂ) : ∀ᶠ R in atTop, ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x v)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ) := by
    filter_upwards [eventually_gt_atTop 2] with R hR
    rw [← Puncture.plumbedCenters_def, setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr]
    exact contDiffOn_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab (by linarith) v
  exact ω.exists_eventually_exists_floerOperator_eq_zero_of_forall_hasBoundedGeometry
    (w := fun R ↦ preglueComposition q x u u' R)
    (fun R ↦ hasBoundedGeometry_movingEndsWeight _)
    (.of_forall fun _ ↦ finite_compl_setOf_forall_equivRealProdCLM_symm_ne _) hℓ hκ hp hpt
    (.of_forall fun _ ↦ hE _) hw hB' hF hJℓ (hK 1) (hK Complex.I) hJ'c hG'c hJC
    hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- **Gluing two regular Floer pairs of pants broken at an orbit.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueComposition`, suppose
instead of uniformly bounded right inverses along the pre-glued compositions that `u` and `u'` are
regular: their linearized operators `D_u, D_{u'} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical
metric have bounded right inverses. Then for every large `R` there is a map `w`, of class `C^ℓ` on
the plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R`, which solves the Floer equation of
`J_R` and the plumbed perturbation `K_R` at every point of it and lies within `C' e^{-κ R}` of the
pre-glued composition `w_R = preglueComposition q x u u' R` at every point of the plane. No
regularity is assumed of the end structures `J_e(t)`: they are those of `J_R` on the neck, hence of
class `C^ℓ`. The right inverses along `w_R` are those of `TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueComposition_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    (hab : Hb q = Ha inf) (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Ha p)))
    (hHbs : ∀ p, ContDiff ℝ (ℓ + 1) (uncurry (Hb p)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJb : ∀ R z, (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 2 → J R z = Jb z)
    (hJa : ∀ R w, Complex.equivRealProdCLM.symm w ≠ 0 →
      2 - 2 * R ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J R (realChart (q.plumbingMap (2 * R)) w) = Ja w)
    {T : ℝ} (hJbe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2)
    (hJae : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Ja (endChart inf ζ) = Je ζ.2)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb q t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ ℓ u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ ℓ u' thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hu'F : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u' z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u' (endChart inf (s, t)) - x t‖ ≤ C * Real.exp (κ * s))
    (hdu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb q t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hu'B : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u' z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ∀ᶠ R in atTop,
      ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R))
      ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
        Complex.I)) y)
    {Qu Qu' : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (Jb z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
          Qu = ContinuousLinearMap.id ℝ _)
    (hQu' : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (Ja z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Ha (Complex.equivRealProdCLM.symm z) x Complex.I)
        u').comp Qu' = ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V,
      ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] i},
        ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
            Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueComposition q x u u' R z‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  -- At a fixed height of the end `q` the structures `J_R` of a long neck are the end structures.
  have hJe : ContDiff ℝ ℓ (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) := by
    obtain ⟨R, hR, hTR⟩ := (hJℓ.and (eventually_ge_atTop (max T 1 + 2))).exists
    have hs (t : ℝ) := endSign_mul_re_endCoord_positiveEndChart q (max T 1, t)
    have hT1 := le_max_right T 1
    refine contDiff_uncurry_of_comp_eq (χ := fun t ↦ positiveEndChart q (max T 1, t)) hR
      ((contDiff_positiveEndChart q ℓ).comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ ?_)
      fun t ↦ ?_
    · have hS : positiveEndChart q (max T 1, t) ∈ thricePuncturedSphereReal :=
        positiveEndChart_mem_thricePuncturedSphereReal (zero_lt_one.trans_le hT1)
      exact (forall_ne_endCenter_plumbingMap_endCenter_iff hq hrq hr).2 ⟨hS,
        (mem_plumbedSphere_of_endSign_mul_re_endCoord_le hq (by linarith)
          (mem_thricePuncturedSphereReal_iff.1 hS) (by rw [hs]; linarith)).2⟩
    · have h := hs t
      rw [endSign_eq_one hq, one_mul] at h
      rw [hJb R _ (by rw [h]; linarith), hJbe _ (le_max_left T 1)]
  -- The regular pieces give uniformly bounded right inverses along the pre-glued compositions.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueComposition ω hq hrq hr
      hab hHa hHb (fun p ↦ (hHas p).of_le h2) (fun p ↦ (hHbs p).of_le h2) (hJe.of_le hℓ')
      hJb hJa hJbe hJae (hJℓ.mono fun R hR z hz ↦ (hR.contDiffAt (prod_mem_nhds
        ((isWeight_movingEndsWeight _).isOpen.mem_nhds hz) univ_mem)).of_le hℓ')
      hx hxp (hu.of_le hℓ') (hu'.of_le hℓ') huF hu'F hκ hux hdux hu'x hdu'x (p := p)
      hQu hQu'
  exact ω.exists_eventually_exists_floerOperator_eq_zero_preglueComposition hℓ hq hrq hr hab hHa hHb
    hHas hHbs hJe.continuous hJb hJa hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x huB
    hu'B hp hpt hJℓ hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

end TauCeti.SymplecticForm
