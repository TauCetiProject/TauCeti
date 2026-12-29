/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Constraint
import TauCeti.Analysis.Normed.Operator.BallBound
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Continuity
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Range
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.ContinuousMap.Bounded.LocallyUniformConvergence

/-!
# The one-parameter family of PSS planes glued from a broken plane

Let `u` be a solution of the Floer equation on the positive PSS plane `ℂ`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, whose end, read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges
exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder breaking off that end at
`x`. Suppose that `u` is regular and rigid, so that the linearized operator `D_u` is invertible, and
that `v` is regular of index one, so that `D_v` is onto with a one-dimensional kernel, spanned by
the infinitesimal translation `∂s v`. These broken planes are the ends of the one-dimensional spaces
of PSS planes, and counting them shows that the chains counting rigid planes, such as the one
representing the unit of the pair-of-pants product, are cycles. This file constructs the family of
PSS planes that each of them ends, for maps into a finite-dimensional symplectic vector space
`(V, ω)`.

Along the pre-glued plane `w_R = preglueEnd x u v R` (`TauCeti.Floer.PSSPlane.preglueEnd`) the
linearized operator has a one-dimensional kernel, so the solutions near `w_R` form a one-parameter
family for each `R`, all of which move along the end by a translation of `v`. One condition picks
out one of them. Choose a point `z₀` of the cylinder and a functional `l` on `V` with
`l (∂s v z₀) ≠ 0`: the hyperplane `l = l (v z₀)` is transverse to `v` at `z₀`. The pre-glued plane
meets it at `φ(z₀ + (2R, 0))`, and the sections `ξ` for which `w_R + ξ` still does so are the kernel
of the end constraint `TauCeti.Floer.PSSPlane.endConstraint`
(`TauCeti.Floer.PSSPlane.endConstraint_eq_zero_iff`).

* **Existence and uniqueness for each `R`.** For every large `R` there is exactly one `ξ_R` in this
  kernel, in a ball of `W^{1,p}(ℂ)` of radius independent of `R`, for which `w_R + ξ_R` solves the
  Floer equation, and `‖ξ_R‖ = O(e^{-κ R})`. The map `w_R + ξ_R` is a classical solution on the
  plane, as smooth as the data
  (`exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add`, in the
  namespace `TauCeti.Floer.PSSPlane`).
* **Continuity in `R`.** The sections `ξ_R` depend continuously on `R` in `W^{1,p}(ℂ)` for large
  `R`, by the same theorem. So the maps `w_R + ξ_R` depend continuously on `R` for uniform
  convergence on the plane
  (`TauCeti.Floer.PSSPlane.tendstoUniformly_preglueEnd_add_continuousValue`): the glued planes form
  a path.
* **The end of the family is the broken plane.** As `R → ∞` the glued maps `w_R + ξ_R` converge to
  `u`, locally uniformly on the plane, and, read in the end lift and translated by `2R`, to `v`,
  locally uniformly on the cylinder
  (`TauCeti.Floer.PSSPlane.tendstoLocallyUniformly_preglueEnd_add_continuousValue` and
  `TauCeti.Floer.PSSPlane.tendstoLocallyUniformly_preglueEnd_add_continuousValue_realChart`).
* **The glued planes stay near the broken plane.** If `u` and `v` take values in a compact set `K`,
  then for every large `R` the maps `w_R + ξ` with `ξ` small in `W^{1,p}(ℂ)` take values in any
  given neighbourhood of `K`
  (`TauCeti.Floer.PSSPlane.exists_pos_eventually_preglueEnd_add_continuousValue_mem`).

The proof is the Newton step of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Range`
for the right inverse of `D_{w_R}` whose range is the kernel of the end constraint. That right
inverse is bounded independently of `R`, since `D_{w_R}` together with the end constraint is
uniformly invertible (`TauCeti.Floer.PSSPlane.`
`exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint`). The
same uniform bounds give the continuity in `R`
(`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Continuity`). This is the counterpart for PSS
planes of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter` for pairs of pants.

Every PSS plane is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the results cover the negative plane as
well. That every sequence of PSS planes converging to the broken one eventually lies in this family
is `TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter.Surjectivity`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

section Family

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-- **The one-parameter family of PSS planes glued from a broken plane.** Let `2 < p < ∞`, let `H`
be a period-one Hamiltonian of class `C^(ℓ+1)` and `J` a family of almost complex structures on the
positive PSS plane of class `C^ℓ`, `1 ≤ ℓ ≤ ∞`, equal beyond the height `R₁ ≥ 2` of the end lift to
a family `J_e(t)`, satisfying the bounds of the Newton iteration as in
`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_regular`. Let
`u` be a `C²` solution of the Floer equation on the plane for `J` and the perturbation of the plane
for `H`, and `v` a `C³` Floer cylinder for `(J_e, H)` of period one, with bounded derivatives,
converging to the orbit `x` in `C¹` at the exponential rate `κ > 0` at the end of the plane and at
`-∞`, and let the jet of `∂s v` be in `Lᵖ`. Suppose that `D_u` has a bounded right inverse and zero
kernel, and that `D_v` has a bounded right inverse and a one-dimensional kernel. Let `z₀` be a point
and `l` a functional with `l (∂s v z₀) ≠ 0`.

Then there are constants `C'` and `r > 0` and sections `ξ_R ∈ W^{1,p}(ℂ)`, depending continuously on
`R` for large `R`, such that for every large gluing parameter `R` the section `ξ_R` satisfies the
end constraint of `l` at `z₀`, `‖ξ_R‖ ≤ C' e^{-κ R}` and `‖ξ_R‖ ≤ r`, and `ξ_R` is the unique `η`
satisfying the end constraint with `‖η‖ ≤ r` for which `w_R + η`, with `w_R = preglueEnd x u v R`,
solves the Floer equation in jet form almost everywhere on the plane. Moreover `w_R + ξ_R` is of
class `C^ℓ` and solves the Floer equation at every point. By
`TauCeti.Floer.PSSPlane.endConstraint_eq_zero_iff` the constraint says that `w_R + η` meets the
hyperplane `l = l (v z₀)` at `φ(z₀ + (2R, 0))`. -/
theorem exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (ℓ + 1) (uncurry H)) (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiff ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z)
        (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    {Qu : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker = ⊥)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker = 1)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) p StripSobolev.stripMeasure)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ v z₀ (1, 0)) ≠ 0) :
    ∃ (C' r : ℝ) (ξ : ℝ → W1p V univ cylindricalWeight p), 0 < r ∧
      (∃ R₀, ContinuousOn ξ (Ioi R₀)) ∧
      ∀ᶠ R in atTop, endConstraint p z₀ l R (ξ R) = 0 ∧ ‖ξ R‖ ≤ C' * exp (-(κ * R)) ∧
        ‖ξ R‖ ≤ r ∧
        (∀ η : W1p V univ cylindricalWeight p, endConstraint p z₀ l R η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure univ cylindricalWeight,
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) ↔ η = ξ R)) ∧
        ContDiff ℝ ℓ (fun z ↦ preglueEnd x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) ∧
        ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
          (fun z ↦ preglueEnd x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0 := by
  obtain ⟨hu1, hv1⟩ := And.intro (hu.of_le one_le_two) (hv.of_le (by norm_num) : ContDiff ℝ 1 v)
  have hJ1 := hJℓ.of_le (by exact_mod_cast hℓ : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ)
  have hHs2 : ContDiff ℝ 2 (uncurry H) :=
    hHs.of_le (WithTop.coe_le_coe.2 (add_le_add_left hℓ 1) : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1))
  have hJeq' (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) := hJeq ζ hζ.le
  have hJe := contDiff_uncurry_endStructure_of_eq hJeq' hJ1
  -- The Hamiltonian components of the perturbation are as regular as `H`.
  have hKℓ (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs τ
  have hK2 (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs2 τ
  have hKd (τ : ℂ) := ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry (hK2 τ)
  -- The infinitesimal translation of `v` lies in the kernel of `D_v`, and crosses the level of `l`.
  obtain ⟨ζ, hζ, hζv⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hp hpt hHs2
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe hv hvp hvF
    (memLp_endRotation_and_floerJetCoeff ω (Hv := fun p ↦ H p.2)
      (hHs2.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv1 hvBv).2.2 hj
  -- So `D_{w_R}` with the end constraint is uniformly invertible.
  obtain ⟨A, hA⟩ :=
    exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint ω hH
      hHs2 hJe hJ1 hR₁ hJeq hx hxp hu1
      (fun ζ _ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _)) hv1 hvp hvF hvBv hκ hux hdux
      hvx hdvx hp hpt hQu hDu hQv hdim (LinearMap.mem_ker.1 hζ) (z₀ := z₀) (l := l) (by rwa [hζv])
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx hxp
    (hu1.differentiable one_ne_zero) (hv1.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω hH hHs2 hJeq' (fun _ _ ↦ ⟨rfl, rfl⟩) hJe.continuous hx hxp hu1 huF hv1 hvp hvF hκ hux hdux hvx
    hdvx hp.le hpt
  have hx2 : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hHs2 hx
  have hw {R : ℝ} (hR : 1 ≤ R) := contDiff_preglueEnd (hx2.of_le one_le_two) hxp hu1 hv1 hvp hR
  have hρ := hasBoundedGeometry_cylindricalWeight
  obtain ⟨hGc, hJ'c, hG'c⟩ := ω.continuous_fderiv_structure_and_floerConformalZerothOrder
    continuous_cylindricalWeight (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ _)) hJ1
    (hK2 1) (hK2 Complex.I) hJ hG
  obtain ⟨C', r, ξ, hr, hξ⟩ := ω.exists_eventually_exists_apply_eq_zero_ae_floerConformal_add
    hρ (by simp) hκ ((eventually_ge_atTop 1).mono fun R hR ↦ (hw hR).continuous.continuousOn)
    (hB'.mono fun R hR z _ ↦ hR z) hp hpt hCF hJℓ.continuous.continuousOn (fun _ ↦ hGc.continuousOn)
    hJ'c.continuousOn (fun _ ↦ hG'c.continuousOn) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKd 1) (fun _ ↦ hKd Complex.I) hA
  refine ⟨C', r, ξ, hr, exists_continuousOn_of_eventually_ae_floerConformal_preglueEnd_add ω hx2 hxp
    hu (hv.of_le (by norm_num)) hvp hp hpt hj hJℓ.continuous hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K
    hG'L (hKd 1) (hKd Complex.I) hB' (hA.mono fun R ⟨S, _, hS⟩ ↦ ⟨S, hS⟩) (squeeze_zero_norm'
      (hξ.mono fun R hR ↦ hR.2.1) (tendsto_const_mul_exp_neg_mul_atTop C' hκ))
    (hξ.mono fun R hR ↦ hR.1) (hξ.mono fun R ⟨h0, _, hr, h⟩ ↦ (h _ h0 hr).2 rfl), ?_⟩
  filter_upwards [hξ, eventually_ge_atTop 1] with R ⟨hξ0, hξn, hξr, huniq⟩ hR
  -- By elliptic regularity `w_R + ξ_R` is a classical solution.
  have hreg := ω.contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal hρ hp
    hpt hℓ hJℓ.contDiffOn (hKℓ 1).contDiffOn (hKℓ Complex.I).contDiffOn (hw hR).contDiffOn
    ((huniq (ξ R) hξ0 hξr).2 rfl)
  exact ⟨hξ0, hξn, hξr, huniq, contDiffOn_univ.1 hreg.1, fun z ↦ hreg.2 z (mem_univ z)⟩

end Family

section Limit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {x : ℝ → V} {u v : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : ℝ → W1p V univ cylindricalWeight p}

/-- **The glued family breaks at its end, the plane.** Let `ξ_R ∈ W^{1,p}(ℂ)` be corrections tending
to zero as `R → ∞`, such as those of the gluing theorem. Then the maps `w_R + ξ_R`, with
`w_R = preglueEnd x u v R`, converge to `u`, locally uniformly on the plane. -/
theorem tendstoLocallyUniformly_preglueEnd_add_continuousValue (hξ : Tendsto ξ atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun (R : ℝ) z ↦ preglueEnd x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) u atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  refine TendstoLocallyUniformlyOn.add_comp_of_tendsto_norm (fun U hU z _ ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.1 (((continuousValue p
      hasBoundedGeometry_cylindricalWeight).continuous.tendsto' _ _ (map_zero _)).comp hξ))
    fun _ z ↦ z
  obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds z
  exact ⟨K, mem_nhdsWithin_of_mem_nhds hKz, (eventually_eqOn_preglueEnd hK).mono fun R hR y hy ↦ by
    rw [hR hy]; exact refl_mem_uniformity hU⟩

/-- **The glued family breaks at its end, the cylinder.** Let `ξ_R ∈ W^{1,p}(ℂ)` be corrections
tending to zero as `R → ∞`, such as those of the gluing theorem, and let the orbit `x` and the
cylinder `v` have period one in `t`. Then the maps `w_R + ξ_R`, read in the end lift and translated
by `2R`, converge to `v`, locally uniformly on the cylinder. -/
theorem tendstoLocallyUniformly_preglueEnd_add_continuousValue_realChart
    (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hξ : Tendsto ξ atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun (R : ℝ) (ζ : ℝ × ℝ) ↦
      preglueEnd x u v R (realChart positive.cylindricalEndLift (ζ + (2 * R, 0))) +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R)
          (realChart positive.cylindricalEndLift (ζ + (2 * R, 0)))) v atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  refine TendstoLocallyUniformlyOn.add_comp_of_tendsto_norm (fun U hU ζ _ ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.1 (((continuousValue p
      hasBoundedGeometry_cylindricalWeight).continuous.tendsto' _ _ (map_zero _)).comp hξ))
    fun R ζ ↦ realChart positive.cylindricalEndLift (ζ + (2 * R, 0))
  obtain ⟨K, hK, hKζ⟩ := exists_compact_mem_nhds ζ
  exact ⟨K, mem_nhdsWithin_of_mem_nhds hKζ,
    (eventually_preglueEnd_realChart_add_eq hx hv hK).mono fun R hR y hy ↦ by
      rw [hR y hy]; exact refl_mem_uniformity hU⟩

/-- **Glued planes stay near the broken plane.** Let `u` and `v` take values in a compact set `K`,
let the loops of `u`, read in the end lift, converge uniformly to `x` as `s → ∞` and those of `v` as
`s → -∞`, and let `U` be a neighbourhood of `K`. Then there is `r > 0` such that for every large
gluing parameter `R` the maps `w_R + ξ`, for the pre-glued plane `w_R = preglueEnd x u v R` and
`ξ ∈ W^{1,p}(ℂ)` of norm at most `r`, take values in `U`. -/
theorem exists_pos_eventually_preglueEnd_add_continuousValue_mem {K : Set V} (hK : IsCompact K)
    (huK : ∀ z, u z ∈ K) (hvK : ∀ z, v z ∈ K)
    (hux : TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot) {U : Set V} (hU : U ∈ 𝓝ˢ K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ r > 0, ∀ᶠ R in atTop, ∀ ξ : W1p V univ cylindricalWeight p, ‖ξ‖ ≤ r → ∀ z,
      preglueEnd x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z ∈ U := by
  obtain ⟨W, hW, hKW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_thickening_subset_open hW hKW
  set T := continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight
  -- The pre-glued plane is `u`, or the pre-glued cylinder of `u ∘ φ` and `v`, near `K`.
  obtain ⟨r₀, hr₀, h⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK
    (fun z ↦ huK _) hvK hux hvx (Metric.isOpen_thickening.mem_nhdsSet.2
      (Metric.self_subset_thickening (half_pos hδ) K)) p
  refine ⟨δ / 2 / (‖T‖ + 1), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with R hR hR₁ ξ hξ z
  have hpre : preglueEnd x u v R z ∈ Metric.thickening (δ / 2) K := by
    rcases le_or_gt (positive.endCoord (Complex.equivRealProdCLM.symm z)).re (R - 1) with hz | hz
    · rw [preglueEnd_of_le hz]
      exact Metric.self_subset_thickening (half_pos hδ) K (huK z)
    · have h₀ := hR 0 (by simpa using hr₀.le)
        ((positive.endCoord (Complex.equivRealProdCLM.symm z)).re - R,
          (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
      rw [map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero] at h₀
      rwa [preglueEnd_def, ite_eq_left (by linarith)]
  have hval : ‖T ξ z‖ ≤ δ / 2 :=
    ((T ξ).norm_coe_le_norm z).trans (T.norm_apply_le_of_norm_le_div hξ)
  obtain ⟨y, hy, hyz⟩ := Metric.mem_thickening_iff.1 hpre
  refine hWU (hδW (Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩))
  rw [dist_eq_norm] at hyz ⊢
  rw [add_sub_right_comm]
  linarith [norm_add_le (preglueEnd x u v R z - y) (T ξ z)]

end Limit

end TauCeti.Floer.PSSPlane
