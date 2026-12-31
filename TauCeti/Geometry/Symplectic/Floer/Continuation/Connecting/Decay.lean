/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Ends
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential decay of continuation cylinders

Let `(V, ω)` be a symplectic vector space, let `H_{(s, t)}` be a homotopy from the Hamiltonian `H₋`
to `H₊` and `J_{(s, t)}` a family of almost complex structures, cylindrical near the ends, and let
`u` be a continuation cylinder, with values in a compact set on which `ω` tames `J`, from an orbit
`x₋` of `H₋` to an orbit `x₊` of `H₊`. Suppose that both orbits are nondegenerate and that the
suspended Hamiltonian vector fields of `H₋` and `H₊` are globally Lipschitz, so that the time-one
flows, whose fixed points the orbits are, are defined. Then `u` and its first derivatives converge
exponentially at both ends (`TauCeti.SymplecticForm.`
`exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet`): beyond the radius
where the data are cylindrical, `u` solves the Floer equation of `(H₋, J₋)` or `(H₊, J₊)`, and the
estimate for maps that solve Floer equations near their two ends applies
(`TauCeti.SymplecticForm.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoUniformly`).

Let `u` be a continuation cylinder of another such homotopy, which ends at the data `(H₋, J₋)`, from
a nondegenerate orbit `x₀` to `x₋`, and `v` a continuation cylinder from `x₋` to `x₊`. Then `u` and
`v` converge exponentially to their ends at one rate and with one constant
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet`). For the
constant homotopy at `(H₋, J₋)`, `u` is a connecting trajectory and `(u, v)` is a broken
continuation cylinder
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken`).

Consequently, under the same assumptions, the difference of two continuation cylinders between the
same orbits lies in `W^{1,p}(ℝ × S¹, V)` for `1 ≤ p < ∞`
(`TauCeti.SymplecticForm.exists_ae_eq_jet_sub_of_mem_connectingCylinderSet`), so all of them are
perturbations of one cylinder by elements of a Banach space. The two cylinders may belong to
different data `(J, H)` and `(J', H')` with the same ends. For `2 < p < ∞`, where the elements of
`W^{1,p}` have continuous representatives, the second cylinder is the first one plus such an element
at every point
(`TauCeti.SymplecticForm.`
`exists_ae_eq_jet_sub_and_eq_add_continuousValue_of_mem_connectingCylinderSet`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Proposition 1.21 on exponential decay, and Lecture 3 on continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Sections 8.9 and 11.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Manifold

namespace TauCeti.SymplecticForm

open Floer
open StripSobolev (jet stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ u v : ℝ × ℝ → V} {xm xp : ℝ → V} {Mm Mp : ℝ≥0}

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
  (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
include hcyl hH hHper hJ hJper hB hJt hxm hndm hxp hndp

/-- **Continuation cylinders converge exponentially at both ends.** Let `H` be a smooth homotopy and
`J` a smooth family of almost complex structures, of period one in `t` and cylindrical near the
ends, with `J` tamed by `ω` on the compact set `B`, and let the suspended vector fields of `H₋` and
`H₊` be globally Lipschitz. Let `u` be a Floer cylinder in `B` from the nondegenerate orbit `x₋` of
`H₋` to the nondegenerate orbit `x₊` of `H₊`. There are `κ > 0`, `C` and `T` such that, for
`t ∈ [0, 1]`, the sum of the distances of `u(s, t)` and `du(s, t)` to the value and the derivative
of the stationary cylinder at `x₋` is at most `C e^{-κ |s|}` for `s ≤ -T`, and likewise at `x₊` for
`s ≥ T`. -/
theorem exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    ∃ κ > 0, ∃ C T, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -T → ‖u (s, t) - xm t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C * Real.exp (-(κ * |s|))) ∧
      (T ≤ s → ‖u (s, t) - xp t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
          C * Real.exp (-(κ * |s|))) := by
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJ hH
  have hfl := isComplexLinearMap_of_mem_floerCylinderSet hu
  exact exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_tendstoUniformly (R := R)
    (hHm.of_le (by simp)) (hcyl.periodic_hamiltonian_neg hHper) (hJm.of_le (by simp))
    (hcyl.periodic_almostComplex_neg hJper) (hcyl.tames_almostComplex_neg hJt)
    (hHp.of_le (by simp)) (hcyl.periodic_hamiltonian_pos hHper) (hJp.of_le (by simp))
    (hcyl.periodic_almostComplex_pos hJper) (hcyl.tames_almostComplex_pos hJt) hB hxm
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLm (hHm.of_le (by simp)) hxm hndm) hxp
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLp (hHp.of_le (by simp)) hxp hndp)
    (contDiff_of_mem_floerCylinderSet hu) (periodic_of_mem_floerCylinderSet hu)
    (mem_of_mem_floerCylinderSet hu)
    (fun z hz ↦ (hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le_neg u hz.le).2 (hfl z))
    (fun z hz ↦ (hcyl.isComplexLinearMap_perturbedFDeriv_iff_of_le u hz.le).2 (hfl z)) hum
    (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ (fun _ _ ↦ rfl)
      hHper hB hJt hHm hu hxm hum) hup
    (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ (fun _ _ ↦ rfl)
      hHper hB hJt hHp hu hxp hup)

section Consecutive

variable {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℝ × ℝ → V → ℝ}
  {J₀ : ℝ → V → AlmostComplexStructure V} {H₀ : ℝ → V → ℝ} {S : ℝ} {w : ℝ × ℝ → V} {x₀ : ℝ → V}
  {M₀ : ℝ≥0} (hcyl' : IsCylindricalNearEnds J' (fun _ _ ↦ 0) H' J₀ Jm H₀ Hm S w)
  (hH' : ContDiff ℝ (⊤ : ℕ∞) (uncurry H')) (hH'per : ∀ s t, H' (s, t + 1) = H' (s, t))
  (hJ' : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJ'per : ∀ s t, J' (s, t + 1) = J' (s, t)) (hJ't : ∀ z, ∀ x ∈ B, ω.Tames (J' z x))
  (hL₀ : LipschitzWith M₀ (ω.timeDependentHamiltonianSuspension H₀))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H₀ t) (x₀ t)) t)
  (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H₀ hL₀ 0 1) (x₀ 0))
  (hu : u ∈ ω.connectingCylinderSet J' (fun _ _ ↦ 0) H' B x₀ xm)
  (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
include hcyl' hH' hH'per hJ' hJ'per hJ't hx₀ hnd₀ hu hv

/-- **Two consecutive continuation cylinders converge exponentially at one rate.** In the situation
of `exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet`, let `(J', H')` be
a second homotopy with the same properties, from `(J₀, H₀)` to the data `(J₋, H₋)` at which
`(J, H)` begins, and let `u` be a continuation cylinder of `(J', H')` in `B` from a nondegenerate
orbit `x₀` of `H₀` to `x₋`. Then `u` and the continuation cylinder `v` of `(J, H)` from `x₋` to `x₊`
converge exponentially in `C¹` to the stationary cylinders at their ends, at a common rate `κ` and
with a common constant. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H₀ t) (x₀ t))‖ ≤
          C * Real.exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xm t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  obtain ⟨κ₁, hκ₁, C₁, R₁, h₁⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl' hH' hH'per
      hJ' hJ'per hB hJ't hL₀ hLm hx₀ hnd₀ hxm hndm hu
  obtain ⟨κ₂, hκ₂, C₂, R₂, h₂⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl hH hHper hJ
      hJper hB hJt hLm hLp hxm hndm hxp hndp hv
  exact exists_pos_eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs hκ₁ hκ₂ h₁ h₂

end Consecutive

/-- **The pieces of a broken continuation cylinder converge exponentially at one rate.** In the
situation of `exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet`, let
`u` be a connecting trajectory of `(H₋, J₋)` in `B` from a nondegenerate orbit `x₀` of `H₋` to `x₋`.
Then `u` and the continuation cylinder `v` from `x₋` to `x₊` converge exponentially in `C¹` to the
stationary cylinders at their ends, at a common rate `κ` and with a common constant. This is the
case of `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet` in
which the first homotopy is the constant one at `(J₋, H₋)`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_broken {x₀ : ℝ → V}
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x₀ 0))
    (hu : ω.IsConnectingTrajectory Hm Jm B x₀ xm u)
    (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x₀ t))‖ ≤
          C * Real.exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xm t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  have hst : ContDiff ℝ (⊤ : ℕ∞) fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2) :=
    contDiff_fst.snd.prodMk contDiff_snd
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl
    hH hHper hJ hJper hB hJt hLm hLp hxm hndm hxp hndp
    (isCylindricalNearEnds_comp_snd (R := R) (hJm.of_le (by simp)) (hHm.of_le (by simp)) u)
    (hHm.comp hst) (fun _ ↦ hcyl.periodic_hamiltonian_neg hHper) (hJm.comp hst)
    (fun _ ↦ hcyl.periodic_almostComplex_neg hJper)
    (fun z ↦ hcyl.tames_almostComplex_neg hJt z.2) hLm hx₀ hnd₀
    (mem_connectingCylinderSet_comp_snd_iff.2 hu) hv

/-- **The difference of two continuation cylinders lies in `W^{1,p}`.** Let `H` and `H'` be smooth
homotopies and `J` and `J'` smooth families of almost complex structures, of period one in `t` and
cylindrical near the ends with the same end data `(H₋, J₋)` and `(H₊, J₊)`, for example a homotopy
and a perturbation of it, with `J` and `J'` tamed by `ω` on the compact set `B`, and let the
suspended vector fields of `H₋` and `H₊` be globally Lipschitz. If `u` and `v` are Floer cylinders
of `(J, H)` and of `(J', H')` in `B` between the same nondegenerate orbits `x₋` of `H₋` and `x₊` of
`H₊`, and `1 ≤ p < ∞`, then `v - u` represents an element of `W^{1,p}(ℝ × S¹, V)`, since its jet
decays exponentially. -/
theorem exists_ae_eq_jet_sub_of_mem_connectingCylinderSet {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℝ × ℝ → V → ℝ} {R' : ℝ}
    {u₀' : ℝ × ℝ → V} (hcyl' : IsCylindricalNearEnds J' (fun _ _ ↦ 0) H' Jm Jp Hm Hp R' u₀')
    (hH' : ContDiff ℝ (⊤ : ℕ∞) (uncurry H')) (hHper' : ∀ s t, H' (s, t + 1) = H' (s, t))
    (hJ' : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper' : ∀ s t, J' (s, t + 1) = J' (s, t)) (hJt' : ∀ z, ∀ x ∈ B, ω.Tames (J' z x))
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hv : v ∈ ω.connectingCylinderSet J' (fun _ _ ↦ 0) H' B xm xp) :
    ∃ x : CylinderSobolev.W1p V p,
      ((x : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) := by
  obtain ⟨κ₁, hκ₁, C₁, R₁, hdu⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl hH hHper hJ
      hJper hB hJt hLm hLp hxm hndm hxp hndp hu
  obtain ⟨κ₂, hκ₂, C₂, R₂, hdv⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl' hH' hHper' hJ'
      hJper' hB hJt' hLm hLp hxm hndm hxp hndp hv
  obtain ⟨⟨E, hu⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hv⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨C, hC⟩ := StripSobolev.exists_forall_norm_jet_sub_le_exp
    (contDiff_of_mem_floerCylinderSet (n := 1) hu) (contDiff_of_mem_floerCylinderSet (n := 1) hv)
    hdu hdv
  obtain ⟨hj, hmem, -⟩ := CylinderSobolev.exists_mem_W1p_norm_le hpt
    ((contDiff_of_mem_floerCylinderSet (n := 2) hv).sub (contDiff_of_mem_floerCylinderSet hu))
    (fun s t ↦ congrArg₂ (· - ·) (periodic_of_mem_floerCylinderSet hv s t)
      (periodic_of_mem_floerCylinderSet hu s t))
    ((memLp_exp_neg_mul_abs (lt_min hκ₁ hκ₂) p
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').const_mul C) hC
  exact ⟨⟨_, hmem⟩, hj.coeFn_toLp⟩

/-- **A continuation cylinder is a `W^{1,p}` perturbation of another one with the same ends.** In
the setting of `TauCeti.SymplecticForm.exists_ae_eq_jet_sub_of_mem_connectingCylinderSet`, let
`2 < p < ∞`. Then `v = u + ξ` for an element `ξ` of `W^{1,p}(ℝ × S¹, V)`, read through its
continuous representative, and `ξ` represents the jet of `v - u`. -/
theorem exists_ae_eq_jet_sub_and_eq_add_continuousValue_of_mem_connectingCylinderSet
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℝ × ℝ → V → ℝ} {R' : ℝ}
    {u₀' : ℝ × ℝ → V} (hcyl' : IsCylindricalNearEnds J' (fun _ _ ↦ 0) H' Jm Jp Hm Hp R' u₀')
    (hH' : ContDiff ℝ (⊤ : ℕ∞) (uncurry H')) (hHper' : ∀ s t, H' (s, t + 1) = H' (s, t))
    (hJ' : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper' : ∀ s t, J' (s, t + 1) = J' (s, t)) (hJt' : ∀ z, ∀ x ∈ B, ω.Tames (J' z x))
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hv : v ∈ ω.connectingCylinderSet J' (fun _ _ ↦ 0) H' B xm xp) :
    ∃ ξ : CylinderSobolev.W1p V p,
      ((ξ : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) ∧
        ∀ z, v z = u z + CylinderSobolev.continuousValue p ξ z := by
  obtain ⟨ξ, hξ⟩ := exists_ae_eq_jet_sub_of_mem_connectingCylinderSet hcyl hH hHper hJ hJper hB hJt
    hLm hLp hxm hndm hxp hndp hpt hcyl' hH' hHper' hJ' hJper' hJt' hu hv
  obtain ⟨⟨E, hu⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hv⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  refine ⟨ξ, hξ, fun z ↦ ?_⟩
  rw [CylinderSobolev.coe_continuousValue_eq_of_ae_eq_jet hp hpt
    ((contDiff_of_mem_floerCylinderSet (n := 1) hv).continuous.sub
      (contDiff_of_mem_floerCylinderSet (n := 1) hu).continuous)
    (fun s t ↦ congrArg₂ (· - ·) (periodic_of_mem_floerCylinderSet hv s t)
      (periodic_of_mem_floerCylinderSet hu s t)) ξ hξ, Pi.sub_apply, add_sub_cancel]

end TauCeti.SymplecticForm
