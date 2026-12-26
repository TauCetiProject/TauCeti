/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Constraint
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Range
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev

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
* **The end of the family is the broken pair of pants.** As `R → ∞` the glued maps `w_R + ξ_R`
  converge to `u`, locally uniformly on `S`, and, read in the end chart and translated by `2R`, to
  `v`, locally uniformly on the cylinder
  (`TauCeti.Floer.tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue` and
  `TauCeti.Floer.tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart`).

The proof is the Newton step of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Range`
for the right inverse of `D_{w_R}` whose range is the kernel of the end constraint. That right
inverse is bounded independently of `R`, since `D_{w_R}` together with the end constraint is
uniformly invertible (`TauCeti.SymplecticForm.`
`exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint`). This is
the counterpart, at an end of the pair of pants, of
`TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter` for a trajectory broken once.

That every sequence of Floer pairs of pants converging to the broken one eventually lies in this
family, and the dependence of the family on `R`, are not addressed here.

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

/-- A `W^{1,p}` correction `ξ` of a `C¹` map `w` that solves the Floer equation in jet form almost
everywhere on `S` gives a classical solution `w + ξ`, as smooth as the data. -/
private theorem contDiffOn_and_floerOperator_add_continuousValue_eq_zero (ω : SymplecticForm V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w thricePuncturedSphereReal)
    {ξ : W1p V thricePuncturedSphereReal cylindricalWeight p}
    (h : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
        (J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p
            (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z +
      continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) thricePuncturedSphereReal ∧
    ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) z = 0 := by
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 (add_le_add_left hℓ 1)
  have hJ2 (z : ℝ × ℝ) (y : V) : (J z y).toLinearMap.toContinuousLinearMap *
      (J z y).toLinearMap.toContinuousLinearMap = -1 :=
    ContinuousLinearMap.ext fun w ↦ (J z y).apply_apply w
  exact ⟨contDiffOn_add_continuousValue_of_ae_floerConformal hasBoundedGeometry_cylindricalWeight
      hp hpt hJ hKs hKt hw (.of_forall fun z ↦ hJ2 z _) h,
    fun z hz ↦ floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
      hasBoundedGeometry_cylindricalWeight hp hpt
      (hJ.of_le (by exact_mod_cast hℓ : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ)) (hKs.of_le h2)
      (hKt.of_le h2) hw (.of_forall fun z ↦ hJ2 z _) h hz⟩

/-- **The one-parameter family of Floer pairs of pants glued from a broken pair of pants.** Let
`2 < p < ∞`, let the data `J`, `K = Ks ds + Kt dt` on `S`, bounded in the metric with two
derivatives as in `exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, be of class
`C^ℓ` and `C^(ℓ+1)` with `1 ≤ ℓ ≤ ∞`, and let them agree beyond the height `R₁` of the end `q` with
the data `Je`, `positiveEndHamiltonian H q` of the end. Let `u` be a `C¹` Floer pair of pants and
`v` a `C³` Floer cylinder of period one, with bounded derivatives, converging to the orbit `x` in
`C¹` at the exponential rate `κ > 0` at the end `q` and at `-∞`, and let the jet of `∂s v` be in
`Lᵖ`. Suppose that `D_u` has a bounded right inverse and zero kernel, and that `D_v` has a bounded
right inverse and a one-dimensional kernel. Let `z₀` be a point and `l` a functional with
`l (∂s v z₀) ≠ 0`.

Then there are constants `C'` and `r > 0` and sections `ξ_R ∈ W^{1,p}_0(S)` such that for every
large gluing parameter `R` the section `ξ_R` satisfies the end constraint of `l` at `z₀`,
`‖ξ_R‖ ≤ C' e^{-κ R}` and `‖ξ_R‖ ≤ r`, and `ξ_R` is the unique `η` satisfying the end constraint
with `‖η‖ ≤ r` for which `w_R + η`, with `w_R = preglueEnd q x u v R`, solves the Floer equation in
jet form almost everywhere on `S`. Moreover `w_R + ξ_R` is of class `C^ℓ` on `S` and solves the
Floer equation at every point of `S`. By `TauCeti.Floer.endConstraint_eq_zero_iff` the constraint
says that `w_R + η` meets the hyperplane `l = l (v z₀)` at `φ'_q(z₀ + (2R, 0))`. -/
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
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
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
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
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
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hJ1 := hJℓ.of_le (by exact_mod_cast hℓ : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ)
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 (add_le_add_left hℓ 1)
  have hKs2 := hKsℓ.of_le h2
  have hKt2 := hKtℓ.of_le h2
  -- The infinitesimal translation of `v` lies in the kernel of `D_v`, and crosses the level of `l`.
  obtain ⟨ζ, hζ, hζv⟩ := ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hp hpt
    (contDiff_uncurry_positiveEndHamiltonian hHs)
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJe hv hvp hvF
    (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q
      (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJe hv1 hvBv).2.2 hj
  -- So `D_{w_R}` with the end constraint is uniformly invertible.
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) univ_mem
  have hmem {ζ : ℝ × ℝ} (hζ : R₁ ≤ ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  obtain ⟨A, hA⟩ :=
    exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint ω hH
      q hHs hJe hJep (fun z hz y ↦ hJ1.contDiffAt (hS z hz y)) hR₁ hJeq
      (fun z hz y ↦ hKs2.contDiffAt (hS z hz y)) (fun z hz y ↦ hKt2.contDiffAt (hS z hz y))
      (fun ζ hζ ↦ hK _ (hmem hζ) (by rwa [fst_positiveEndCoord_positiveEndChart])) hx hxp hu
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J Ks Kt u _).1 (huF _ (hmem hζ))) hv1 hvp hvF hvBv
      hκ hux hdux hvx hdvx hM hp hpt hQu hDu hQv hdim (LinearMap.mem_ker.1 hζ)
      (z₀ := z₀) (l := l) (by rwa [hζv])
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨B', hB'⟩ := Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le
    hx hxp (hu.differentiableOn one_ne_zero) (hv1.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω (hH q) hHs hJe.continuous hJeq hK hx hxp hu huF hv1 hvp hvF hκ hux hdux hvx hdvx p
  have hxc : ContDiff ℝ 1 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le (by norm_num)) hx
  have hw {R : ℝ} (hR : 1 ≤ R) := contDiffOn_preglueEnd (q := q) hxc hxp hu hv1 hvp hR
  obtain ⟨hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    isOpen_thricePuncturedSphereReal isWeight_cylindricalWeight.continuousOn
    isWeight_cylindricalWeight.pos hJ1 hKs2 hKt2 (fun z _ ↦ hJ z) (fun z _ ↦ hG z)
  have hGc := ω.continuousOn_floerConformalZerothOrder
    isWeight_cylindricalWeight.continuousOn isWeight_cylindricalWeight.pos
    (ω.contDiffOn_uncurry_floerZerothOrder (n := 1) isOpen_thricePuncturedSphereReal hJ1 hKs2
      hKt2).continuousOn
  obtain ⟨C', r, ξ, hr, hξ⟩ := ω.exists_eventually_exists_apply_eq_zero_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hκ
    ((eventually_ge_atTop 1).mono fun R hR ↦ (hw hR).continuousOn) hB' hp hpt hCF
    hJℓ.continuousOn (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hA
  refine ⟨C', r, ξ, hr, ?_⟩
  filter_upwards [hξ, eventually_ge_atTop 1] with R ⟨hξ0, hξn, hξr, huniq⟩ hR
  exact ⟨hξ0, hξn, hξr, huniq, contDiffOn_and_floerOperator_add_continuousValue_eq_zero ω hp hpt hℓ
    hJℓ hKsℓ hKtℓ (hw hR) ((huniq (ξ R) hξ0 hξr).2 rfl)⟩

end TauCeti.SymplecticForm

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {q : Puncture}
  {x : ℝ → V} {u v : ℝ × ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p}

/-- Corrections tending to zero in `W^{1,p}_0(S)` tend to zero uniformly, read along any maps. -/
private theorem tendstoLocallyUniformlyOn_of_eventually_eq_add (hξ : Tendsto ξ atTop (𝓝 0))
    {f : ℝ → ℝ × ℝ → V} {g : ℝ × ℝ → V} {c : ℝ → ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (hf : ∀ z ∈ s, ∃ t ∈ 𝓝[s] z, ∀ᶠ R in atTop, ∀ y ∈ t, f R y = g y) :
    TendstoLocallyUniformlyOn (fun R z ↦ f R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) (c R z)) g atTop s := by
  have h0 : Tendsto (fun R ↦ ‖continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R)‖) atTop
      (𝓝 0) := by
    simpa using (((continuousValue p hasBoundedGeometry_cylindricalWeight).continuous.tendsto
      0).comp hξ).norm
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε z hz ↦ ?_
  obtain ⟨t, ht, hft⟩ := hf z hz
  refine ⟨t, ht, ?_⟩
  filter_upwards [hft, h0.eventually_lt_const hε] with R hR hRξ y hy
  rw [hR y hy, dist_eq_norm, sub_add_cancel_left, norm_neg]
  exact ((continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R)).norm_coe_le_norm
    _).trans_lt hRξ

/-- **The glued family breaks at its end, the pair of pants.** Let `ξ_R ∈ W^{1,p}_0(S)` be
corrections tending to zero as `R → ∞`, such as those of the gluing theorem. Then the maps
`w_R + ξ_R`, with `w_R = preglueEnd q x u v R`, converge to `u`, locally uniformly on `S`. -/
theorem tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue (hξ : Tendsto ξ atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun (R : ℝ) z ↦ preglueEnd q x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) u atTop
        thricePuncturedSphereReal := by
  refine tendstoLocallyUniformlyOn_of_eventually_eq_add (c := fun _ z ↦ z) hξ fun z hz ↦
    ⟨{y | (positiveEndCoord q y).1 < (positiveEndCoord q z).1 + 1}, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds ((continuousAt_fst_positiveEndCoord q
      (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)).eventually_lt_const
        (lt_add_one _))
  · filter_upwards [eventually_ge_atTop ((positiveEndCoord q z).1 + 2)] with R hR y hy
    exact preglueEnd_of_le (by
      linarith [show (positiveEndCoord q y).1 < (positiveEndCoord q z).1 + 1 from hy])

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
  refine tendstoLocallyUniformlyOn_of_eventually_eq_add
    (c := fun R ζ ↦ positiveEndChart q (ζ + (2 * R, 0))) hξ fun ζ _ ↦
      ⟨{y | ζ.1 - 1 < y.1}, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually_const_lt (sub_one_lt _))
  · filter_upwards [eventually_ge_atTop (max 0 (2 - ζ.1))] with R hR y hy
    exact preglueEnd_positiveEndChart_add_of_one_le hx hv ((le_max_left _ _).trans hR)
      (by linarith [(le_max_right _ _).trans hR, show ζ.1 - 1 < y.1 from hy])

end TauCeti.Floer
