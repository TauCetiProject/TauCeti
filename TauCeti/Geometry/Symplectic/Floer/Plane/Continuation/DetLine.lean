/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Index
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.DetLine

/-!
# The determinant line along a PSS plane glued to a continuation cylinder

PSS planes for two Hamiltonians `G` and `H` at the end are compared through the planes with a
continuation neck (`TauCeti.Floer.PSSPlane.continuationPerturbation`): the perturbation of the
plane given by `G` below the height `L` of the end lift `φ(s, t) = exp (2π (s + i t))` and by `H`
beyond it. As the neck moves out to `2R`, `R → ∞`, these planes break into a PSS plane `u` of `G`
and a continuation cylinder `v` from `G` to `H`, meeting at a loop `x`. Counting the moduli spaces
of this family with signs needs the orientation of the glued solutions near the broken
configuration `(u, v)` to be the product of the orientations of the pieces, through an isomorphism
of determinant lines

`det D_u ⊗ det D_v ≃ det D_{w_R}`

for the realizations `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` (for the cylindrical weight of the plane),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_{w_R}` along the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, for the datum with its neck at `2R`.

The isomorphism is the gluing isomorphism of a cylinder into the end of the plane, for any
stabilizers (`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`) and for regular pieces
(`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`); both are stated for any cylinder Hamiltonian
`H_{(s, t)}`, here the continuation homotopy from `G` to `H`, and for any glued map, here `w_R`
with the datum of the neck at `2R`. Read through the kernels it is the exterior product transported
along the gluing of the kernels, with no sign
(`TauCeti.Floer.PSSPlane.detLineEquivOfSurjective_preglueEndDetLineEquiv`).

This file proves, in the namespace `TauCeti.Floer.PSSPlane`, that for regular pieces the glued
orientation is defined and well defined for long necks. For every bound `C₁` and every large `R`,
the pregluing of `ker D_u × ker D_v` projected to `ker D_{w_R}` along a right inverse of norm at
most `C₁` is a bijection, as `TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv` requires
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuation`), and the
isomorphisms built from two such right inverses differ by a positive factor
(`eventually_forall_exists_pos_preglueEndDetLineEquiv_continuation_apply_eq_smul`). These are the
statements for glued coefficient fields
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued`,
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued`),
whose hypotheses the coefficient fields of `D_u`, of `D_v` read in the end lift and of `D_{w_R}`
satisfy by `exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued`, here with no
error term: below the height `R` the coefficient field of `D_{w_R}` is that of `D_u`, and beyond it,
read in the end lift, that of `D_v` at `(s - 2R, t)`. In the form those hypotheses take, within
every `δ > 0`, this is
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued`. With the same
coefficient fields,
`eventually_forall_endGluingKerMap_bijective_of_glued` and
`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued` give the glued
orientation of pieces that are not regular, through finite-dimensional stabilizers.

## Main results

* `eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuation`, in the namespace
  `TauCeti.Floer.PSSPlane`: for long necks the kernel along a PSS plane glued to a continuation
  cylinder is glued from the kernels of the pieces.
* `eventually_forall_exists_pos_preglueEndDetLineEquiv_continuation_apply_eq_smul`, in the
  namespace `TauCeti.Floer.PSSPlane`: for long necks the glued orientation along a PSS plane glued
  to a continuation cylinder does not depend on the right inverse.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS maps and their compatibility with continuation.
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
-/

public section

open Set Function Filter Topology MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → AlmostComplexStructure V}
  {x : ℝ → V} {u v : ℝ × ℝ → V} {T₀ : ℝ}

/-- **The linearized operator along the pre-glued plane with a continuation neck is glued, within
every `δ > 0`.** Under the hypotheses of
`exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued`, the coefficient field of
`D_u` read in the end lift as `s → ∞` and the rotated coefficient field `N` of the continuation
cylinder as `s → -∞` converge uniformly to the same limit, and there is a bound `B` such that, for
every `δ > 0` and every large `R`, the coefficient field of the datum with the continuation neck at
`2R` along `w_R = preglueEnd x u v R` is essentially bounded by `B`, within `δ` of that of `D_u`
below the height `R`, and, read in the end lift, within `δ` of the translate `N(s - 2R, t)` beyond
it: the glued hypothesis of the linear gluing theorems at the end of the plane, such as
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued`. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ)))) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2) ζ.2).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v ζ))
      (fun t ↦ (endRotation (Je t) t).comp
        (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy G H) v (-T₀ - 2, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)) ∞ (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict (univ : Set (ℝ × ℝ)), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R) (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2) ζ.2).comp
            (ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (continuationHomotopy G H) v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued ω hG hH hGs hHs hJ hJe
      hT₀ hJeq hu hux hv hvp hvx hvB hM
  -- The coefficient field along `w_R` is glued from those along `u` and `v` with no error term,
  -- so within every `δ > 0`.
  exact ⟨hMG, hNG, B, fun δ hδ ↦ hglued.mono fun R ⟨hM', hM'B, hcore, hend⟩ ↦
    ⟨hM', hM'B, .of_forall fun z hz ↦ (norm_sub_eq_zero_iff.2 (hcore z hz)).le.trans hδ.le,
      .of_forall fun ζ hζ ↦ (norm_sub_eq_zero_iff.2 (hend ζ hζ)).le.trans hδ.le⟩⟩

/-- **For long necks the glued orientation along a PSS plane glued to a continuation cylinder does
not depend on the right inverse.** Let `G` and `H` be period-one, jointly `C²` Hamiltonians, and
let `J` be a `C¹` family of almost complex structures on the positive PSS plane which beyond the
height `T₀ ≥ 2` of the end lift `φ(s, t) = exp (2π (s + i t))` is a `C¹` loop `J_e(t)` not
depending on the target point. Let `u` be a `C¹` map of the plane with `u ∘ φ = x` beyond the
height `T₀`, for a loop `x`, and `v` a `C¹` map of the cylinder, of period one in `t`, with `v = x`
for `s ≤ 0`, along which the coefficient field of the continuation cylinder from `G` to `H` with
the structures `J_e(t)` is bounded. Let the realizations `D_u` of the linearized operator of the
perturbation of the plane given by `G`, with essentially bounded coefficients, and `D_v` of the
continuation cylinder have bounded right inverses `Q_u` and `Q_v`, as for regular pieces, and fix a
bound `C₁`. For every large gluing parameter `R` and any two right inverses `Q` and `Q'` of norm at
most `C₁` of the linearized operator `D_{w_R}` of the datum with the continuation neck at `2R`
along `w_R = preglueEnd x u v R`, the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built
from `Q` and from `Q'` (`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`) differ by a positive
factor, so they carry an orientation of `det D_u ⊗ det D_v` to the same orientation of
`det D_{w_R}`. Here `h` and `h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`,
which the isomorphisms take as hypotheses and which hold for every large `R`
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuation`). -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_continuation_apply_eq_smul
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy G H) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω (Je := fun t _ ↦ Je t)
                (contDiff_uncurry_continuationHomotopy hGs hHs) (hJe.comp contDiff_fst) (J := J)
                (u := u) hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ' h' t =
              c • preglueEndDetLineEquiv ω (Je := fun t _ ↦ Je t)
                (contDiff_uncurry_continuationHomotopy hGs hHs) (hJe.comp contDiff_fst) (J := J)
                (u := u) hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ h t := by
  obtain ⟨hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued ω hG hH hGs
      hHs hJ hJe hT₀ hJeq hu hux hv hvp hvx hvB hM
  exact eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued ω
    (Je := fun t _ ↦ Je t) (contDiff_uncurry_continuationHomotopy hGs hHs) (hJe.comp contDiff_fst)
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ positive.continuationPerturbation G H (2 * R)
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ positive.continuationPerturbation G H (2 * R)
      (Complex.equivRealProdCLM.symm z) y Complex.I)
    (w := preglueEnd x u v) hglued hQu hQv C₁

/-- **The kernel along a PSS plane glued to a continuation cylinder is glued from the kernels of the
pieces.** Under the hypotheses of
`eventually_forall_exists_pos_preglueEndDetLineEquiv_continuation_apply_eq_smul`, for every bound
`C₁`, every large gluing parameter `R` and every right inverse `Q` of norm at most `C₁` of the
linearized operator `D_{w_R}` of the datum with the continuation neck at `2R` along
`w_R = preglueEnd x u v R`, the map sending `(ξ₁, ξ₂) ∈ ker D_u × ker D_v` to `p - Q (D_{w_R} p)`,
where `p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` is their pregluing at the end of the plane
(`TauCeti.ConformalBandChart.endPreglue` along `TauCeti.Floer.PSSPlane.farEndTransfer`), is a
bijection onto `ker D_{w_R}`. This is the bijectivity that
`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv` takes as a hypothesis. -/
theorem eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuation
    (ω : SymplecticForm V) (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJe : ContDiff ℝ 1 fun t ↦ (Je t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = fun _ ↦ Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (realChart positive.cylindricalEndLift ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy G H) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy G H) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ positive.continuationPerturbation G H (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd x u v R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.perturbation G (Complex.equivRealProdCLM.symm z) y Complex.I)
            u).ker ×
            (ω.floerSobolevOperator 2 (fun p _ ↦ (Je p.2).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (continuationHomotopy G H) v).ker ↦
          (ω.floerConformalSobolevOperator univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ positive.continuationPerturbation G H (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd x u v R)).projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
              (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_continuation_glued ω hG hH hGs
      hHs hJ hJe hT₀ hJeq hu hux hv hvp hvx hvB hM
  exact eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued ω
    (Je := fun t _ ↦ Je t) (contDiff_uncurry_continuationHomotopy hGs hHs) (hJe.comp contDiff_fst)
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ positive.continuationPerturbation G H (2 * R)
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ positive.continuationPerturbation G H (2 * R)
      (Complex.equivRealProdCLM.symm z) y Complex.I)
    (w := preglueEnd x u v) hglued hQu hQv C₁

end TauCeti.Floer.PSSPlane
