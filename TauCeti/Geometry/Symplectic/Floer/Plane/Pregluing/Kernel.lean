/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Index
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Rotation
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.MeasureTheory.Function.Holder

/-!
# The index and the kernel of the linearized operator along the pre-glued PSS plane

Let `u` be a map of the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end,
read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges exponentially to a one-periodic
orbit `x` of a Hamiltonian `H`, and let `v` be a Floer cylinder breaking off that end at `x`.
Gluing the broken plane `(u, v)` starts from the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, and the expected tangent space of the glued
planes near `w_R` is the kernel of the realization `D_{w_R} : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the
linearized Floer operator of the plane along `w_R`, for the cylindrical weight of the plane
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`). For long necks `D_{w_R}` has right
inverses bounded independently of `R` when `D_u` and the operator
`D_v : W^{1,2}(ℝ × S¹) → L²` of the end datum `H(t) dt` along `v` have bounded right inverses
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, in the
namespace `TauCeti.Floer.PSSPlane`). This file computes the index and the kernel of `D_{w_R}`, in
the same namespace.

* **The index is additive.** If `D_u` and `D_v` are Fredholm, then for every large `R` so is
  `D_{w_R}`, and `ind D_{w_R} = ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`). So the index of
  the linearized operator along a PSS plane is that of a reference plane with the same
  asymptotic orbit, corrected by the index of a cylinder.
* **The dimension of the kernel is additive.** If `D_u` and `D_v` have bounded right inverses and
  finite-dimensional kernels, then for every large `R` the kernel of `D_{w_R}` is
  finite-dimensional and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`
  (`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`).
* **The kernel is glued from the kernels of the pieces.** Pregluing `ξ₁ ∈ ker D_u` and
  `ξ₂ ∈ ker D_v` gives `ξ₁ + transfer (β_R ξ₂(· - 2R, ·))`
  (`TauCeti.ConformalBandChart.endPreglue` along `TauCeti.Floer.PSSPlane.farEndTransfer`, with the
  zero stabilizers). Its projection `p ↦ p - Q (D_{w_R} p)` to the kernel along the range of a
  right inverse `Q` of `D_{w_R}` is a linear bijection from `ker D_u × ker D_v` onto
  `ker D_{w_R}`, for every bound `C₁`, every large `R` and every right inverse of norm at most
  `C₁` (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`).
* **A rigid plane and an index-one cylinder.** The boundary of a one-dimensional moduli space of
  PSS planes consists of rigid planes with an index-one Floer cylinder broken off at the end. If
  `D_u` is onto with zero kernel and `D_v` is onto with a one-dimensional kernel, that kernel is
  spanned by the infinitesimal translation `∂s v`
  (`TauCeti.SymplecticForm.exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one`),
  and the kernel of `D_{w_R}` is the line spanned by the glued translation of `v`, its pregluing
  projected to the kernel, for every large `R`
  (`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton`).

Each statement is a linear gluing theorem at the end of a plane, from
`TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Index`, applied to the coefficient fields
of `D_u`, of the rotated `D_v` and of `D_{w_R}`, which satisfy its hypotheses by
`TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`.
Read in the end lift, `D_v` is followed by the multiplication by the rotation of the end lift
(`TauCeti.Floer.PSSPlane.endRotation`), which is invertible, with inverse the rotation of `-J`
(`TauCeti.Floer.PSSPlane.endRotation_neg_comp_endRotation`). So the rotated operator has the
index and the kernel of `D_v` (`ker_jetOperator_endRotation_comp_floerJetCoeff`). The gluing of
the kernels is proved once for a cylinder `v` of any jointly `C²` Hamiltonian `H_{(s, t)}` and any
family `w_R` whose coefficient field is glued from those of `D_u` and of the rotated `D_v`
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued`), such as a continuation
cylinder glued with the datum of a continuation neck.

These are the plane counterparts of the index and kernel of the linearized operator along a pair
of pants pre-glued at an end, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel`. The end lift is that of the
positive plane; for the negative plane given by a Hamiltonian `H`, whose datum read in that end
lift is the datum of the positive plane for `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed Hamiltonian.
The target is a symplectic vector space.

## Main results

All in the namespace `TauCeti.Floer.PSSPlane`:

* `eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`: the index along the
  pre-glued plane is the sum of the indices of the pieces.
* `eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`: for
  onto pieces, the dimension of the kernel is the sum of the dimensions of their kernels.
* `eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`: the kernel along the
  pre-glued plane is glued from the kernels of the pieces.
* `eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued`: the same for any glued
  coefficient field.
* `exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton`: for a
  rigid plane and an index-one cylinder, the kernel is the line of the glued translation.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the kernel and the index of the linearized operator along a pre-glued curve.
-/

public section

open Set Function Filter Topology MeasureTheory Real
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Read in the end lift, the operator of the cylinder piece on `W^{1,p}` is `D_v` followed by the
invertible multiplication by the rotation of the end lift for `J_e(t, v)`, so it has the kernel of
`D_v`. This holds for the operator `D_v` of any jointly `C²` cylinder Hamiltonian `H_{(s, t)}`, such
as the end datum `H(t) dt` or a continuation homotopy. -/
theorem ker_jetOperator_endRotation_comp_floerJetCoeff (ω : SymplecticForm V) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ((jetOperator p stripMeasure fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v ζ)).comp (CylinderSobolev.W1p V p).subtypeL).ker =
      (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker := by
  simpa only [endRotation_def] using
    ker_jetOperator_rotation_comp_floerJetCoeff ω p hHv hJe hv
      (e := fun ζ ↦ (cos (2 * π * ζ.2), sin (2 * π * ζ.2))) (by fun_prop)
      (fun _ ↦ cos_sq_add_sin_sq _) hvB

/-- If `D_v` has a finite-dimensional kernel, so has the operator of the cylinder piece read in the
end lift. -/
theorem finiteDimensional_ker_jetOperator_endRotation_comp_floerJetCoeff
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker] :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker := by
  rw [ker_jetOperator_endRotation_comp_floerJetCoeff ω 2 hHv hJe hv hvB]
  infer_instance

/-- **The index along the pre-glued plane is additive.** Let `H` be a jointly `C²` Hamiltonian of
period one, and let `J` be `C¹` structures on the positive PSS plane which beyond the height
`T₀ ≥ 2` of the end lift `φ(s, t) = exp (2π (s + i t))` are a `C¹` family `J_e(t)`. Let `x` be a
one-periodic orbit of `H`, let `u` be a `C¹` map of the plane which beyond the height `T₀` solves
the Floer equation of the perturbation of the plane, and let `v` be a `C¹` Floer cylinder for
`J_e(t)` and `H(t) dt`, of period one in `t`, with bounded coefficients. Suppose that `u ∘ φ`
converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the
linearized operators `D_u : W^{1,2}(ℂ) → L²(ℂ)` of the cylindrical weight of the plane, with an
essentially bounded coefficient field, and `D_v : W^{1,2}(ℝ × S¹) → L²` are Fredholm, then for
every large gluing parameter `R` the linearized operator `D_{w_R}` along the pre-glued plane
`w_R = preglueEnd x u v R` is Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    (hDu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R)).index =
          (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endRotation_and_floerJetCoeff ω (Hv := fun p ↦ H p.2)
    (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation of the end lift is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ := isFredholm_and_index_jetOperator_endRotation_comp
    (L := fun ζ ↦ Je ζ.2 (v ζ)) hRot hRot' hFv hDv
  -- The index additivity of the linear gluing at the end of the plane.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq hM
    hN hMG hNG hDu hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hFw, hind⟩ := hglue R hR _ hM' hM'B hcore hend
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hFw, hind⟩

/-- **The dimension of the kernel along the pre-glued plane is additive.** Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, suppose
moreover that the kernels of `D_u` and `D_v` are finite-dimensional, as they are along regular PSS
planes and cylinders between nondegenerate orbits. Then for every large gluing parameter `R` the
kernel of the linearized operator `D_{w_R}` along the pre-glued plane `w_R = preglueEnd x u v R` is
finite-dimensional, and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
              (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
                (fun p ↦ H p.2) v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu := surjective_of_comp_eq_id hQu
  have hsv := surjective_of_comp_eq_id hQv
  obtain ⟨C₁, hQ⟩ := exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd
    ω hH hHs hJe hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM hQu hQv
  filter_upwards [eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd
    ω hH hHs hJe hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
    (IsFredholm.of_surjective hsu) (IsFredholm.of_surjective hsv), hQ]
    with R ⟨hFw, hind⟩ ⟨Q, hQR, _⟩
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hFw.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ (surjective_of_comp_eq_id hQR), index_of_surjective _ hsu,
    index_of_surjective _ hsv] at hind
  exact_mod_cast hind

/-- **The kernel is glued from the kernels of the pieces, for a glued coefficient field.** Let `v`
be a `C¹` map of the cylinder along which the coefficient field of `D_v` on jets of the Floer data
`(J_e(t), 0, H_{(s, t)})` is bounded, for a jointly `C²` Hamiltonian `H_{(s, t)}`, and let `N` be
its reading in the end lift, `D_v` followed by the rotation of the end lift
(`TauCeti.Floer.PSSPlane.endRotation`). Suppose that the coefficient field `M` of `D_u` on the plane
is essentially bounded, that `M` read in the end lift as `s → ∞` and `N` as `s → -∞` converge to
the same limit, and that for a family of data `(J, K'_s(R), K'_t(R))` and of maps `w_R` the
coefficient field of `D_{w_R}` is glued from `M` and `N` along the neck `R`. If `D_u` and `D_v` have
bounded right inverses and finite-dimensional kernels, then for every bound `C₁`, every large `R`
and every right inverse `Q` of `D_{w_R}` with `‖Q‖ ≤ C₁`, the map sending
`(ξ₁, ξ₂) ∈ ker D_u × ker D_v` to `p - Q (D_{w_R} p)`, where
`p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` is their pregluing at the end of the plane
(`TauCeti.ConformalBandChart.endPreglue` along `TauCeti.Floer.PSSPlane.farEndTransfer`), is a
bijection onto `ker D_{w_R}`. -/
theorem eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
            (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v).ker ↦
          (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
              (w R)).projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
              (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  have hker := ker_jetOperator_endRotation_comp_floerJetCoeff ω 2 hHv hJe hv hvB
  -- The kernels of the pieces, read as kernels of first-order operators, are finite-dimensional.
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff univ cylindricalWeight ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endRotation_comp_floerJetCoeff ω hHv hJe hv hvB
  rw [floerConformalSobolevOperator_def] at hQu
  rw [floerSobolevOperator_def] at hQv
  -- The gluing isomorphism of the kernels at the end of the plane, for the coefficient fields of
  -- `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hbij⟩ := exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
    hM (hRot.clm_comp ∞ hFv) hMG hNG hQu (jetOperator_comp_comp_operatorMultiplication_eq_id hRot
      hRot' hFv (.of_forall fun _ ↦ endRotation_comp_endRotation_neg _ _) hQv) B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact hbij R hR _ hM' hM'B hcore hend

/-- **The kernel along the pre-glued plane is glued from the kernels of the pieces.** Under the
hypotheses of
`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`, for every
bound `C₁`, every large gluing parameter `R` and every right inverse `Q` of the linearized operator
`D_{w_R}` along the pre-glued plane `w_R = preglueEnd x u v R` with `‖Q‖ ≤ C₁`, the map sending
`(ξ₁, ξ₂) ∈ ker D_u × ker D_v` to `p - Q (D_{w_R} p)`, where
`p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` is their pregluing at the end of the plane
(`TauCeti.ConformalBandChart.endPreglue` along `TauCeti.Floer.PSSPlane.farEndTransfer`), is a
bijection onto `ker D_{w_R}`. Right inverses of norm bounded independently of `R` exist
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`). This is
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued` for the coefficient fields
of `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`. -/
theorem eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u).ker ×
            (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker ↦
          (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R)).projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
              (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued ω
    (Hv := fun p ↦ H p.2) (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv hvB hM hMG hNG
    (Ks' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (w := preglueEnd x u v) hglued hQu hQv C₁

/-- **The kernel along a rigid plane glued to an index-one cylinder.** Under the hypotheses of
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`, with `v` of class `C³`,
suppose that `D_u` has zero kernel, so that `u` is a rigid regular PSS plane, and that `D_v` has a
one-dimensional kernel, as for a regular Floer cylinder of index one, that `v` is not stationary,
`∂s v ≠ 0` somewhere, and that the jet of `∂s v` is square integrable on the cylinder. Then the
class `ξ` of the jet of `∂s v` is a nonzero element of `W^{1,2}`, and for every bound `C₁`, every
large gluing parameter `R` and every right inverse `Q` of `D_{w_R}` with `‖Q‖ ≤ C₁`, the kernel of
`D_{w_R}` is the line spanned by the glued translation `p - Q (D_{w_R} p)`,
`p = transfer (β_R ξ(· - 2R, ·))` the pregluing of `(0, ξ)`. -/
theorem exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).ker = ⊥)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) 2 stripMeasure)
    (hne : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker = 1) :
    ∃ ξ : CylinderSobolev.W1p V 2, ξ ≠ 0 ∧
      (ξ : Lp (V × V × V) 2 stripMeasure) =
        hj.toLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) ∧
      ∀ C₁ : ℝ, ∀ᶠ R in atTop,
        ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
            ConformalSobolev.H1 V univ cylindricalWeight)
          (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R))),
          ‖Q‖ ≤ C₁ →
          (ω.floerConformalSobolevOperator univ cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueEnd x u v R)).ker =
            ℝ ∙ ((ω.floerConformalSobolevOperator univ cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueEnd x u v R)).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
                ((0, ()), (ξ, ()))).1 : ConformalSobolev.H1 V univ cylindricalWeight) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  obtain ⟨-, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω (Hv := fun p ↦ H p.2)
    (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv1 hvB
  -- The kernel of `D_v` is the line spanned by the class `ξ` of the jet of `∂s v`.
  obtain ⟨ξ, hξ0, hξ, hspan⟩ := exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one
    ω (q := 2) (by norm_num) (H := H) (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    hHs hJe hv (fun s t ↦ hvp s t) hvF hFv hj hne hdim
  refine ⟨ξ, hξ0, hξ, fun C₁ ↦ ?_⟩
  have : FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker := by
    rw [hDu]
    infer_instance
  have : FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact Nat.one_pos)
  filter_upwards [eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd ω hH hHs
    hJe hJ hT₀ hJeq hx hxp hu hF hv1 hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM hQu hQv C₁]
    with R hR Q hQ hQn
  -- Every element of the kernel is glued from `(0, c ξ)`, since `D_u` has zero kernel.
  exact ConformalBandChart.ker_eq_span_singleton_of_surjective_projKerOfRightInverse_endPreglue
    (hR Q hQ hQn).2 hDu hspan

end TauCeti.Floer.PSSPlane
