/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Gluing
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Unique
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Solutions on the plumbed spheres near two broken pairs of pants are glued solutions

Composing two pair-of-pants products counts the configurations at the ends of the one-dimensional
moduli spaces of Floer solutions on the plumbed four-punctured sphere: a pair of pants `u'` whose
output converges to an orbit `x`, glued into the input `q` of a pair of pants `u` whose input `q`
converges to the same orbit. Gluing starts from the pre-glued composition
`w_R = preglueComposition q x u u' R` (`TauCeti.Floer.preglueComposition`), a map on the plumbed
sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2R`, with the cylindrical weight
`ρ_R = TauCeti.Floer.movingEndsWeight ![c_q, ψ(1), c_r]` of a sphere with moving input ends, and
the Floer data of `J_R` and of the plumbed perturbation
`K_R = TauCeti.Floer.plumbedPerturbation H_a H_b q (2R)`. Given right inverses of the linearized
operators `D_{w_R} : W^{1,p}_0 → Lᵖ(ρ_R ds dt)`, `2 < p < ∞`, of norm bounded independently of `R`,
the Newton iteration corrects `w_R` to a solution
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueComposition_add`).
This file proves that the gluing construction is locally onto, uniformly in `R`, in the namespace
`TauCeti.SymplecticForm`:

* **Local surjectivity.** There is `r₀ > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` with
  `‖ξ‖ ≤ r₀` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: two of them satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, and every `k ∈ ker D_{w_R}` with
  `‖k‖ ≤ r₀ / 2` is the kernel component of one of them
  (`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueComposition_add_sub_apply_eq`).
* **Surjectivity along sequences.** Let `w_k` be Floer solutions of class `C²` on the plumbed
  spheres of neck lengths `2 R_k`, `R_k → ∞`, such that the orthonormal jets of
  `w_k - w_{R_k}` tend to zero in `Lᵖ(ρ_{R_k} ds dt)`. Then for every `ε > 0` and every large `k`
  the class `ξ` of that jet and its kernel component have norm at most `ε`, and `ξ` is the only
  solution of norm at most `r₀` with that kernel component
  (`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition`):
  `w_k` is the solution that the gluing construction attaches to a small kernel element.
* **Uniqueness.** If moreover `‖ξ‖ ≤ C₂ ‖D_{w_R} ξ‖` with `C₂` independent of `R`, so that the
  kernels vanish, then for every large `R` there is exactly one solution `w_R + ξ` with `‖ξ‖ ≤ r₀`
  (`exists_pos_eventually_ae_floerConformal_preglueComposition_add_iff_eq`).

The plumbed spheres move with `R`: the fourth puncture `ψ(1)` approaches `c_q` as the neck grows.
The radius `r₀` is uniform because it only involves the norms of the Sobolev embeddings
`W^{1,p}_0 → C⁰_b` of the plumbed spheres, which are bounded independently of the centers
(`TauCeti.Floer.exists_forall_norm_continuousValue_movingEndsWeight_le`), and the bounds on
`ρ_R^(-1/2) ∂t w_R` and on the defect of `w_R` that the Newton step already uses
(`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueComposition_apply_le`
and, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueComposition_le`). The
results are the statements for a family of domains of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family` and
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Unique`, in the namespace
`TauCeti.SymplecticForm`
(`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq_of_forall`,
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_of_forall`,
`exists_pos_eventually_ae_floerConformal_add_iff_eq_of_forall`), applied to
the plumbed spheres, on which `C²` maps with `Lᵖ` orthonormal jets have their jets in `W^{1,p}_0`
(`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_movingEnds`).

As in the Newton step, the uniformly bounded right inverses of `D_{w_R}` are a hypothesis, and so is
the convergence of the jets of `w_k - w_{R_k}` in `Lᵖ`. For regular pieces the right inverses are
constructed in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Linearization`, and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Limit` derives the convergence of
the jets from convergence of the `w_k` to the broken configuration without loss of energy. The
target is a symplectic vector space.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q r : Puncture} {Ha Hb : Puncture → ℝ → V → ℝ} {x : ℝ → V} {u u' : ℝ × ℝ → V}

/- The hypotheses of the Newton step at the pre-glued compositions,
`exists_eventually_exists_norm_le_ae_floerConformal_preglueComposition_add`, other than the
regularity of the two pairs of pants, which differs between the two statements below. -/
variable (ω : SymplecticForm V) (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hab : Hb q = Ha inf)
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
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
  (hGc : ∀ᶠ R in atTop, ContinuousOn (uncurry (ω.floerConformalZerothOrder
    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
    (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
      Complex.I)))
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
  (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R))
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
  (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R))
    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] ×ˢ univ))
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
        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) →L[ℝ]
      W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
    (ω.floerConformalW1pOperator
        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
        (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        (preglueComposition q x u u' R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
include hq hrq hr hab hHa hHas hHs hJe hJb hJa hJbe hJae hx hxp huF hu'F hκ hux hdux hu'x hdu'x huB
  hu'B hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- **The solutions near two pairs of pants broken at an orbit form a graph over the kernel.**
Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_exists_norm_le_ae_floerConformal_preglueComposition_add`, suppose that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0 → Lᵖ(ρ_R ds dt)` along the pre-glued
composition `w_R = preglueComposition q x u u' R`, on the plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}`
with its cylindrical weight `ρ_R`, has a right inverse of norm at most `C₁`. Then there is `r₀ > 0`
such that for every large `R` some right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes
the solutions `w_R + ξ` of the Floer equation of `J_R` and `K_R` in jet form with `‖ξ‖ ≤ r₀` by
their kernel components `ξ - Q (D_{w_R} ξ)`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r₀ / 2` is the kernel component of such a solution.

The radius `r₀` does not depend on `R`, although the plumbed spheres do. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueComposition_add_sub_apply_eq
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure
            (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) →L[ℝ]
          W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
        (ω.floerConformalW1pOperator
            (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
            (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
              (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueComposition q x u u' R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
          ‖ξ‖ ≤ r₀ → ‖η‖ ≤ r₀ →
          (∀ᵐ z ∂(areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])),
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                  fderiv ℝ (preglueComposition q x u u' R) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                  z).2.1 +
              (J R z (preglueComposition q x u u' R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) ξ z)).toLinearMap
                ((√(movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                    z).2.2) +
              ω.floerConformalZerothOrder (movingEndsWeight
                  ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                  (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueComposition q x u u' R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])),
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                  fderiv ℝ (preglueComposition q x u u' R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                  z).2.1 +
              (J R z (preglueComposition q x u u' R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z)).toLinearMap
                ((√(movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                    z).2.2) +
              ω.floerConformalZerothOrder (movingEndsWeight
                  ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                  (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueComposition q x u u' R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator
                  (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                  (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
                  (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x Complex.I)
                  (preglueComposition q x u u' R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator
                  (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                  (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
                  (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x Complex.I)
                  (preglueComposition q x u u' R) η))‖) ∧
        ∀ k : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
          ω.floerConformalW1pOperator
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
              (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueComposition q x u u' R) k = 0 →
          ‖k‖ ≤ r₀ / 2 →
          ∃ ξ : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
            ‖ξ‖ ≤ r₀ ∧
            (∀ᵐ z ∂(areaMeasure
                (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])),
              (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                    z).2.1 +
                (J R z (preglueComposition q x u u' R z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight
                        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) ξ z)).toLinearMap
                  ((√(movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                      fderiv ℝ (preglueComposition q x u u' R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p (areaMeasure
                        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                      z).2.2) +
                ω.floerConformalZerothOrder (movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                  (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x Complex.I) z
                  (preglueComposition q x u u' R z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight
                        ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator
                  (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                  (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
                  (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                    (Complex.equivRealProdCLM.symm z) x Complex.I)
                  (preglueComposition q x u u' R) ξ) = k := by
  -- The Sobolev embeddings, the `t`-derivative and the defect are bounded uniformly in `R`.
  obtain ⟨E, B', CF, hE, hB', hF⟩ := ω.exists_uniform_bounds_preglueComposition hq hrq hr hab hHa
    hHas hHs hJe hJb hJa hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x huB hu'B hp hpt
  -- The pre-glued composition is continuous on the plumbed sphere.
  have hxc : ContDiff ℝ 0 x :=
    contDiff_zero.2 (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
  have hw := (eventually_contDiffOn_preglueComposition hq hrq hr hxc hxp (hu.of_le zero_le_one)
    (hu'.of_le zero_le_one)).mono fun _ h ↦ h.continuousOn
  exact ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq_of_forall
    (w := fun R ↦ preglueComposition q x u u' R)
    (fun R ↦ hasBoundedGeometry_movingEndsWeight _)
    (.of_forall fun _ ↦ finite_compl_setOf_forall_equivRealProdCLM_symm_ne _) hκ hp hpt
    (.of_forall fun _ ↦ hE _) hw hB' hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- **Uniqueness of the solutions near two rigid pairs of pants broken at an orbit.** Under the
hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_exists_norm_le_ae_floerConformal_preglueComposition_add`, suppose that for every
large `R` the linearized operator `D_{w_R}` along the pre-glued composition
`w_R = preglueComposition q x u u' R` has a right inverse of norm at most `C₁`, and that
`‖ξ‖ ≤ C₂ ‖D_{w_R} ξ‖` for all `ξ`. Then there are a radius `r₀ > 0`, a constant `C'` and sections
`ξ_R` with `‖ξ_R‖ ≤ C' e^{-κ R}` and `‖ξ_R‖ ≤ r₀`, for every large `R`, such that for `‖η‖ ≤ r₀` the
map `w_R + η` solves the Floer equation of `J_R` and `K_R` in jet form if and only if `η = ξ_R`.

Since the kernels vanish, the graph of
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueComposition_add_sub_apply_eq`
is a point. -/
theorem exists_pos_eventually_ae_floerConformal_preglueComposition_add_iff_eq
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) {C₂ : ℝ}
    (hD : ∀ᶠ R in atTop, ∀ ξ, ‖ξ‖ ≤ C₂ * ‖ω.floerConformalW1pOperator
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueComposition q x u u' R) ξ‖) :
    ∃ r₀ > 0, ∃ C', ∃ ξ : (R : ℝ) → W1p V
        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
      ∀ᶠ R in atTop, ‖ξ R‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ R‖ ≤ r₀ ∧
        ∀ η : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) p,
          ‖η‖ ≤ r₀ →
          ((∀ᵐ z ∂areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]),
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                  fderiv ℝ (preglueComposition q x u u' R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                  z).2.1 +
              (J R z (preglueComposition q x u u' R z + continuousValue p
                  (hasBoundedGeometry_movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z)).toLinearMap
                ((√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])))
                    z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
                (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R) (Complex.equivRealProdCLM.symm z) x
                  Complex.I) z
                (preglueComposition q x u u' R z + continuousValue p
                  (hasBoundedGeometry_movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) η z) = 0) ↔
            η = ξ R) := by
  -- The Sobolev embeddings, the `t`-derivative and the defect are bounded uniformly in `R`.
  obtain ⟨E, B', CF, hE, hB', hF⟩ := ω.exists_uniform_bounds_preglueComposition hq hrq hr hab hHa
    hHas hHs hJe hJb hJa hJbe hJae hx hxp hu hu' huF hu'F hκ hux hdux hu'x hdu'x huB hu'B hp hpt
  -- The pre-glued composition is continuous on the plumbed sphere.
  have hxc : ContDiff ℝ 0 x :=
    contDiff_zero.2 (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
  have hw := (eventually_contDiffOn_preglueComposition hq hrq hr hxc hxp (hu.of_le zero_le_one)
    (hu'.of_le zero_le_one)).mono fun _ h ↦ h.continuousOn
  exact ω.exists_pos_eventually_ae_floerConformal_add_iff_eq_of_forall
    (w := fun R ↦ preglueComposition q x u u' R)
    (fun R ↦ hasBoundedGeometry_movingEndsWeight _)
    (.of_forall fun _ ↦ finite_compl_setOf_forall_equivRealProdCLM_symm_ne _) hκ hp hpt
    (.of_forall fun _ ↦ hE _) hw hB' hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
    hD

/-- **Floer solutions on the plumbed spheres converging to two pairs of pants broken at an orbit
are glued solutions.** Under the hypotheses of
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueComposition_add_sub_apply_eq`,
in the namespace `TauCeti.SymplecticForm`, with `u` and `u'` of class `C²`, let `w_k` be maps and
`R_k → ∞` gluing parameters such that each `w_k` is of class `C²` on the plumbed sphere
`ℂ ∖ {c_q, ψ(1), c_r}` of neck length `2 R_k` and solves the Floer equation of `J_{R_k}` and of
the plumbed perturbation `K_{R_k}` there, and the orthonormal jets of `w_k - w_{R_k}`, for the
pre-glued compositions `w_{R_k} = preglueComposition q x u u' R_k`, eventually lie in
`Lᵖ(ρ_{R_k} ds dt)` with `Lᵖ` norms tending to zero.

Then there is `r₀ > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of `D_{w_{R_k}}` of norm at most
`C₁`. The class `ξ ∈ W^{1,p}_0` of the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its
kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer
equation in the orthonormal frame, and `ξ` is the only such solution of norm at most `r₀` with that
kernel component. For `ε ≤ r₀ / 2`, `w_k` is thus the solution that the gluing construction
attaches to a kernel element of norm at most `r₀ / 2`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueComposition
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 2 u' thricePuncturedSphereReal)
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hwF : ∀ k, ∀ z ∈ movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter],
      ω.floerOperator (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k) (Complex.equivRealProdCLM.symm z) x
          Complex.I) (w k) z = 0)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (w k - preglueComposition q x u u' (R k))) p
      (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
    (hwlim : Tendsto (fun k ↦ eLpNorm (orthonormalJet
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (w k - preglueComposition q x u u' (R k))) p
      (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) l (𝓝 0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure
            (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])) →L[ℝ]
          W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p,
        (ω.floerConformalW1pOperator
            (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
            (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
              (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
              (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueComposition q x u u' (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
            (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p,
          (ξ : Lp (V × V × V) p (areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
              =ᵐ[areaMeasure
                  (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                  (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])]
            orthonormalJet
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (w k - preglueComposition q x u u' (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator
                (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
                (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueComposition q x u u' (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure
              (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])),
            (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                  fderiv ℝ (preglueComposition q x u u' (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                  z).2.1 +
              (J (R k) z (preglueComposition q x u u' (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) ξ z)).toLinearMap
                ((√(movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                    z).2.2) +
              ω.floerConformalZerothOrder (movingEndsWeight
                  ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                  (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueComposition q x u u' (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) ξ z) = 0) ∧
          ∀ η : W1p V (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
              (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p,
            ‖η‖ ≤ r₀ →
            (∀ᵐ z ∂(areaMeasure
                (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])),
              (√(movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                    fderiv ℝ (preglueComposition q x u u' (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure
                      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                      (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                    z).2.1 +
                (J (R k) z (preglueComposition q x u u' (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight
                        ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) η z)).toLinearMap
                  ((√(movingEndsWeight
                      ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter] z))⁻¹ •
                      fderiv ℝ (preglueComposition q x u u' (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure
                        (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])))
                      z).2.2) +
                ω.floerConformalZerothOrder (movingEndsWeight
                    ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                  (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                    (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                    (Complex.equivRealProdCLM.symm z) x Complex.I) z
                  (preglueComposition q x u u' (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight
                        ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) η z) = 0) →
            η - Q (ω.floerConformalW1pOperator
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
                    (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x 1)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x Complex.I)
                    (preglueComposition q x u u' (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator
                    (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
                    (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) p
                    (fun z y ↦ (J (R k) z y).toLinearMap.toContinuousLinearMap)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x 1)
                    (fun z x ↦ plumbedPerturbation Ha Hb q (2 * R k)
                      (Complex.equivRealProdCLM.symm z) x Complex.I)
                    (preglueComposition q x u u' (R k)) ξ) →
            η = ξ := by
  have hu₁ := hu.of_le one_le_two
  have hu'₁ := hu'.of_le one_le_two
  -- The Sobolev embeddings, the `t`-derivative and the defect are bounded uniformly in `R`.
  obtain ⟨E, B', CF, hE, hB', hF⟩ := ω.exists_uniform_bounds_preglueComposition hq hrq hr hab hHa
    hHas hHs hJe hJb hJa hJbe hJae hx hxp hu₁ hu'₁ huF hu'F hκ hux hdux hu'x hdu'x huB hu'B hp hpt
  -- The orbit is `C²`, so the pre-glued composition is `C²` on the plumbed sphere.
  have hx₂ : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hHs hx
  have hw₂ := eventually_contDiffOn_preglueComposition hq hrq hr hx₂ hxp hu hu'
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_of_forall
    (w := fun R ↦ preglueComposition q x u u' R)
    (fun R ↦ hasBoundedGeometry_movingEndsWeight _)
    (.of_forall fun _ ↦ finite_compl_setOf_forall_equivRealProdCLM_symm_ne _) hp hpt
    (fun _ _ hξ hj ↦ toLp_orthonormalJet_mem_W1p_movingEnds hpt hξ hj) hκ
    (.of_forall fun _ ↦ hE _) hw₂ hB' hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
    hR hw hwF hwj hwlim

end TauCeti.SymplecticForm
