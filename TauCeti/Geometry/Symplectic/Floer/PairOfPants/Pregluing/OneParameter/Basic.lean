/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Constraint
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Continuity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Range
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.Topology.ContinuousMap.Bounded.LocallyUniformConvergence

/-!
# The one-parameter family of pairs of pants glued from a broken pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder
breaking off that end at `x`. Suppose that `u` is regular and rigid, so that the linearized operator
`D_u` is invertible, and that `v` is regular of index one, so that `D_v` is onto with a
one-dimensional kernel, spanned by the infinitesimal translation `∂s v`. These broken pairs of pants
are the ends of the one-dimensional spaces of Floer pairs of pants, and counting them gives the
Leibniz rule for the pair-of-pants product. This file constructs the family of Floer pairs of pants
that each of them ends, for maps into a finite-dimensional symplectic vector space `(V, ω)`.

Along the pre-glued pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`) the
linearized operator has a one-dimensional kernel, so the solutions near `w_R` form a one-parameter
family for each `R`, all of which move along the end by a translation of `v`. One condition picks
out one of them. Choose a point `z₀` of the cylinder and a functional `l` on `V` with
`l (∂s v z₀) ≠ 0`: the hyperplane `l = l (v z₀)` is transverse to `v` at `z₀`. The pre-glued map
meets it at `φ'_q(z₀ + (2R, 0))`, where `φ'_q` is the positive end chart, and the sections `ξ` for
which `w_R + ξ` still does so are the kernel of the end constraint `TauCeti.Floer.endConstraint`
(`TauCeti.Floer.endConstraint_eq_zero_iff`).

* **Existence and uniqueness for each `R`.** For every large `R` there is exactly one `ξ_R` in this
  kernel, in a ball of `W^{1,p}_0(S)` of radius independent of `R`, for which `w_R + ξ_R` solves the
  Floer equation, and `‖ξ_R‖ = O(e^{-κ R})`. The map `w_R + ξ_R` is a classical solution on `S`, as
  smooth as the data
  (`exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add`, in the
  namespace `TauCeti.SymplecticForm`).
* **Continuity in `R`.** The sections `ξ_R` depend continuously on `R` in `W^{1,p}_0(S)` for large
  `R`, by the same theorem. So the maps `w_R + ξ_R` depend continuously on `R` for uniform
  convergence on `S` (`TauCeti.Floer.tendstoUniformlyOn_preglueEnd_add_continuousValue`): the glued
  pairs of pants form a path.
* **The end of the family is the broken pair of pants.** As `R → ∞` the glued maps `w_R + ξ_R`
  converge to `u`, locally uniformly on `S`, and, read in the end chart and translated by `2R`, to
  `v`, locally uniformly on the cylinder
  (`TauCeti.Floer.tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue` and
  `TauCeti.Floer.tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart`).
* **The family stays near the broken pair of pants.** For large `R` and small `ξ`, the maps
  `w_R + ξ` take values in a given neighbourhood of any compact set containing the values of `u` and
  `v` (`TauCeti.Floer.exists_pos_eventually_preglueEnd_add_continuousValue_mem`).

The proof is the Newton step of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Range`
for the right inverse of `D_{w_R}` whose range is the kernel of the end constraint. That right
inverse is bounded independently of `R`, since `D_{w_R}` together with the end constraint is
uniformly invertible (`TauCeti.SymplecticForm.`
`exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint`). The
same uniform bounds give the continuity in `R`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Continuity`). This is the
counterpart, at an end of the pair of pants, of
`TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter` for a trajectory broken once.

Sequences of Floer pairs of pants converging to the broken one in `C¹` and in action, with
their far ends in a compact set in which every one-periodic orbit is nondegenerate, eventually lie
in this family after a change `R'_k - R_k → 0` of the gluing parameter, under further conditions on
the Floer data and the other ends
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Surjectivity`). The maps of
the family have finite energy, so they are points of the moduli space of Floer pairs of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.ModuliSpace`).
If the glued maps are smooth and `v` converges at `+∞`, different large `R` give different maps
`w_R + ξ_R` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Injectivity`).
For smooth data satisfying the conditions of the surjectivity statement, let `M` be a set of Floer
pairs of pants whose far ends lie in the compact set and whose ends have the actions of the broken
one. If `M` contains `w_R + ξ_R` for all large `R`, then the family is one end of `M`, and contains
all elements of `M` near the broken pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.End`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {q : Puncture} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **The one-parameter family of Floer pairs of pants glued from a broken pair of pants.** Let
`2 < p < ∞`, let the data `J`, `K = Ks ds + Kt dt` on `S`, bounded in the metric with two
derivatives as in `exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, be of class
`C^ℓ` and `C^(ℓ+1)` with `1 ≤ ℓ ≤ ∞`, and let them agree beyond the height `R₁` of the end `q` with
the data `Je`, `positiveEndHamiltonian H q` of the end. Let `u` be a `C²` Floer pair of pants and
`v` a `C³` Floer cylinder of period one, with bounded derivatives, converging to the orbit `x` in
`C¹` at the exponential rate `κ > 0` at the end `q` and at `-∞`, and let the jet of `∂s v` be in
`Lᵖ`. Suppose that `D_u` has a bounded right inverse and zero kernel, and that `D_v` has a bounded
right inverse and a one-dimensional kernel. Let `z₀` be a point and `l` a functional with
`l (∂s v z₀) ≠ 0`.

Then there are constants `C'` and `r > 0` and sections `ξ_R ∈ W^{1,p}_0(S)`, depending continuously
on `R` for large `R`, such that for every large gluing parameter `R` the section `ξ_R` satisfies the
end constraint of `l` at `z₀`, `‖ξ_R‖ ≤ C' e^{-κ R}` and `‖ξ_R‖ ≤ r`, and `ξ_R` is the unique `η`
satisfying the end constraint with `‖η‖ ≤ r` for which `w_R + η`, with `w_R = preglueEnd q x u v R`,
solves the Floer equation in jet form almost everywhere on `S`. Moreover `w_R + ξ_R` is of class
`C^ℓ` on `S` and solves the Floer equation at every point of `S`. By
`TauCeti.Floer.endConstraint_eq_zero_iff` the constraint says that `w_R + η` meets the hyperplane
`l = l (v z₀)` at `φ'_q(z₀ + (2R, 0))`. -/
theorem exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add
    (ω : SymplecticForm V)
    {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) (hR₁ : 2 ≤ R₁)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKsℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKtℓ : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = ⊥)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker = 1)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) p StripSobolev.stripMeasure)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ v z₀ (1, 0)) ≠ 0) :
    ∃ (C' r : ℝ) (ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p), 0 < r ∧
      (∃ R₀, ContinuousOn ξ (Ioi R₀)) ∧
      ∀ᶠ R in atTop, endConstraint q p z₀ l R (ξ R) = 0 ∧ ‖ξ R‖ ≤ C' * exp (-(κ * R)) ∧
        ‖ξ R‖ ≤ r ∧
        (∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p,
          endConstraint q p z₀ l R η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd q x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) ↔ η = ξ R)) ∧
        ContDiffOn ℝ ℓ (fun z ↦ preglueEnd q x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
            thricePuncturedSphereReal ∧
        ∀ z ∈ thricePuncturedSphereReal,
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (fun z ↦ preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0 := by
  obtain ⟨hu1, hv1⟩ := And.intro (hu.of_le one_le_two) (hv.of_le (by norm_num) : ContDiff ℝ 1 v)
  have hJ1 := hJℓ.of_le (by exact_mod_cast hℓ : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ)
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 (add_le_add_left hℓ 1)
  obtain ⟨hKs2, hKt2⟩ := And.intro (hKsℓ.of_le h2) (hKtℓ.of_le h2)
  -- The infinitesimal translation of `v` lies in the kernel of `D_v`, and crosses the level of `l`.
  obtain ⟨ζ, hζ, hζv⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hp hpt
    (contDiff_uncurry_positiveEndHamiltonian hHs)
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe hv hvp hvF
    (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q
      (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJe hv1 hvBv).2.2 hj
  -- So `D_{w_R}` with the end constraint is uniformly invertible.
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) (univ_mem (f := 𝓝 y))
  have hmem {ζ : ℝ × ℝ} (hζ : R₁ ≤ ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  obtain ⟨A, hA⟩ :=
    exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint ω hH
      q hHs hJe hJep (fun z hz y ↦ hJ1.contDiffAt (hS z hz y)) hR₁ hJeq
      (fun z hz y ↦ hKs2.contDiffAt (hS z hz y)) (fun z hz y ↦ hKt2.contDiffAt (hS z hz y))
      (fun ζ hζ ↦ hK _ (hmem hζ) (by rwa [fst_positiveEndCoord_positiveEndChart])) hx hxp hu1
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J Ks Kt u _).1 (huF _ (hmem hζ))) hv1 hvp hvF hvBv
      hκ hux hdux hvx hdvx hp hpt hQu hDu hQv hdim (LinearMap.mem_ker.1 hζ)
      (z₀ := z₀) (l := l) (by rwa [hζv])
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨B', hB'⟩ := Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le
    hx hxp (hu1.differentiableOn one_ne_zero) (hv1.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω (hH q) hHs hJe.continuous hJeq hK hx hxp hu1 huF hv1 hvp hvF hκ hux hdux hvx hdvx p
  have hx2 : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hx
  have hw {R : ℝ} := contDiffOn_preglueEnd (q := q) (R := R) (hx2.of_le one_le_two) hxp hu1 hv1 hvp
  obtain ⟨hGc, hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    isOpen_thricePuncturedSphereReal isWeight_cylindricalWeight.continuousOn
    isWeight_cylindricalWeight.pos hJ1 hKs2 hKt2 (fun z _ ↦ hJ z) (fun z _ ↦ hG z)
  obtain ⟨C', r, ξ, hr, hξ⟩ := ω.exists_eventually_exists_apply_eq_zero_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hκ
    ((eventually_ge_atTop 1).mono fun R hR ↦ (hw hR).continuousOn) hB' hp hpt hCF
    hJℓ.continuousOn (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hA
  refine ⟨C', r, ξ, hr, ω.exists_continuousOn_of_eventually_ae_floerConformal_preglueEnd_add hx2
    hxp hu (hv.of_le (by norm_num)) hvp hp hpt hj hJℓ.continuousOn hGc hJ'c hG'c hJC hJ hJ'K hJ'L
    hG hG'K hG'L hKs hKt hB' (hA.mono fun R ⟨S, _, hS⟩ ↦ ⟨S, hS⟩) (squeeze_zero_norm'
      (hξ.mono fun R hR ↦ hR.2.1) (tendsto_const_mul_exp_neg_mul_atTop C' hκ))
    (hξ.mono fun R hR ↦ hR.1) (hξ.mono fun R ⟨h0, _, hr, h⟩ ↦ (h _ h0 hr).2 rfl), ?_⟩
  filter_upwards [hξ, eventually_ge_atTop 1] with R ⟨hξ0, hξn, hξr, huniq⟩ hR
  exact ⟨hξ0, hξn, hξr, huniq,
    contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal _ hp hpt hℓ hJℓ
      hKsℓ hKtℓ (hw hR) ((huniq (ξ R) hξ0 hξr).2 rfl)⟩

end TauCeti.SymplecticForm

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {q : Puncture}
  {x : ℝ → V} {u v : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p}

/-- Corrections tending to zero in `W^{1,p}_0(S)` tend to zero in the supremum norm. -/
private theorem tendsto_norm_continuousValue (hξ : Tendsto ξ atTop (𝓝 0)) :
    Tendsto (fun R ↦ ‖continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R)‖) atTop
      (𝓝 0) := by
  simpa using (((continuousValue p hasBoundedGeometry_cylindricalWeight).continuous.tendsto
    0).comp hξ).norm

/-- **The glued family breaks at its end, the pair of pants.** Let `ξ_R ∈ W^{1,p}_0(S)` be
corrections tending to zero as `R → ∞`, such as those of the gluing theorem. Then the maps
`w_R + ξ_R`, with `w_R = preglueEnd q x u v R`, converge to `u`, locally uniformly on `S`. -/
theorem tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue (hξ : Tendsto ξ atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun (R : ℝ) z ↦ preglueEnd q x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) u atTop
        thricePuncturedSphereReal := by
  refine TendstoLocallyUniformlyOn.add_comp_of_tendsto_norm
    (fun U hU z hz ↦ ⟨{y | (positiveEndCoord q y).1 < (positiveEndCoord q z).1 + 1}, ?_, ?_⟩)
    (tendsto_norm_continuousValue hξ) fun _ z ↦ z
  · exact mem_nhdsWithin_of_mem_nhds ((continuousAt_fst_positiveEndCoord q
      (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)).eventually_lt_const
        (lt_add_one _))
  · filter_upwards [eventually_ge_atTop ((positiveEndCoord q z).1 + 2)] with R hR y hy
    rw [preglueEnd_of_le (by
      linarith [show (positiveEndCoord q y).1 < (positiveEndCoord q z).1 + 1 from hy])]
    exact refl_mem_uniformity hU

/-- **The glued family breaks at its end, the cylinder.** Let `ξ_R ∈ W^{1,p}_0(S)` be corrections
tending to zero as `R → ∞`, such as those of the gluing theorem, and let the orbit `x` and the
cylinder `v` have period one in `t`. Then the maps `w_R + ξ_R`, read in the positive end chart of
the end `q` and translated by `2R`, converge to `v`, locally uniformly on the cylinder. -/
theorem tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart
    (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hξ : Tendsto ξ atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun (R : ℝ) (ζ : ℝ × ℝ) ↦
      preglueEnd q x u v R (positiveEndChart q (ζ + (2 * R, 0))) +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R)
          (positiveEndChart q (ζ + (2 * R, 0)))) v atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  refine TendstoLocallyUniformlyOn.add_comp_of_tendsto_norm
    (fun U hU ζ _ ↦ ⟨{y | ζ.1 - 1 < y.1}, ?_, ?_⟩) (tendsto_norm_continuousValue hξ)
      fun R ζ ↦ positiveEndChart q (ζ + (2 * R, 0))
  · exact mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually_const_lt (sub_one_lt _))
  · filter_upwards [eventually_ge_atTop (max 0 (2 - ζ.1))] with R hR y hy
    rw [preglueEnd_positiveEndChart_add_of_one_le hx hv ((le_max_left _ _).trans hR)
      (by linarith [(le_max_right _ _).trans hR, show ζ.1 - 1 < y.1 from hy])]
    exact refl_mem_uniformity hU

/-- **Glued pairs of pants stay near the broken one.** Let `u` map `S`, and `v` the cylinder, to a
compact set `K`, with `v` and the orbit `x` of period one in `t`. Let the loops of `u` along the end
`q` converge uniformly to `x`, and those of `v` as `s → -∞`, and let `U` be a neighbourhood of `K`.
Then there is `r > 0` such that for every large gluing parameter `R` the maps `w_R + ξ`, with
`w_R = preglueEnd q x u v R` and `ξ ∈ W^{1,p}_0(S)` of norm at most `r`, map `S` to `U`. -/
theorem exists_pos_eventually_preglueEnd_add_continuousValue_mem {K : Set V} (hK : IsCompact K)
    (huK : MapsTo u thricePuncturedSphereReal K) (hvK : ∀ z, v z ∈ K) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hux : TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart q) (s, t)) x atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot) {U : Set V} (hU : U ∈ 𝓝ˢ K)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ r > 0, ∀ᶠ R in atTop, ∀ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r →
      ∀ z ∈ thricePuncturedSphereReal, preglueEnd q x u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight ξ z ∈ U := by
  obtain ⟨W, hW, hKW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_thickening_subset_open hW hKW
  obtain ⟨c, hc₀, hc⟩ := (continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight).bound
  refine ⟨δ / 4 / c, by positivity, ?_⟩
  -- Off the neck `w_R` has values in `K`, and on the neck it is near `x`.
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_preglue_of_abs_le hux hvx 1)
    (δ / 2) (half_pos hδ), eventually_gt_atTop 1] with R hneck hR ξ hξ z hz
  have hval : ‖continuousValue p hasBoundedGeometry_cylindricalWeight ξ z‖ < δ / 2 := by
    calc _ ≤ c * ‖ξ‖ := ((continuousValue p hasBoundedGeometry_cylindricalWeight
          ξ).norm_coe_le_norm z).trans (hc ξ)
      _ ≤ c * (δ / 4 / c) := by gcongr
      _ < δ / 2 := by rw [mul_div_cancel₀ _ hc₀.ne']; linarith
  have hpre : ∃ y ∈ K, ‖preglueEnd q x u v R z - y‖ < δ / 2 := by
    rcases le_total (positiveEndCoord q z).1 (R - 1) with h | h
    · exact ⟨_, huK hz, by rw [preglueEnd_of_le h]; simpa using hδ⟩
    obtain ⟨⟨s, t⟩, rfl⟩ : ∃ ζ, positiveEndChart q ζ = z :=
      ⟨_, positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (by linarith)⟩
    rw [fst_positiveEndCoord_positiveEndChart] at h
    rcases le_total (R + 1) s with h' | h'
    · refine ⟨_, hvK (s - 2 * R, t), ?_⟩
      rw [preglueEnd_positiveEndChart_of_add_one_le hx hv (by linarith) h']
      simpa using hδ
    refine ⟨x t, hK.isClosed.mem_of_tendsto (hvx.tendsto_at t) (.of_forall fun _ ↦ hvK _), ?_⟩
    rw [preglueEnd_positiveEndChart hx hv (by linarith), ← dist_eq_norm']
    exact hneck (s - R, t) (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨y, hy, hyz⟩ := hpre
  refine hWU (hδW (Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩))
  rw [dist_eq_norm, add_sub_right_comm]
  linarith [norm_add_le (preglueEnd q x u v R z - y)
    (continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)]

end TauCeti.Floer
