/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Transversality.Perturbation
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Continuation.Transversality.UniversalSection
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm
import TauCeti.Geometry.Symplectic.Floer.Transversality.TimeVariation

/-!
# Generic homotopies have regular continuation cylinders

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, let `H` be a homotopy between two time-dependent Hamiltonians `H₋` and `H₊` and
`J` a family of compatible almost complex structures, of period one in `t` and cylindrical near the
ends, and let `B` be a compact set in which the one-periodic orbits of `H₋` and `H₊` are
nondegenerate. The continuation map between the Floer complexes of `H₋` and `H₊` counts the Floer
cylinders of `(J, H)` in `B`, and is defined when they are regular: the linearized operator
`D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` is onto along each of them.

This file proves that this holds after a generic perturbation of `H`, with the ends, `J`, `B` and
the period fixed. The perturbations are the periodizations
(`TauCeti.Floer.perturbHomotopy`) of the elements `h` of the separable Banach carrier
`TauCeti.SupportedInCarrier` of smooth functions supported in a compact set `C` over the rectangle
`(-R, R) × (0, 1)`. If the interior of `C` contains `{z₀} × B` for some point `z₀`, then the `h` for
which every Floer cylinder in `B` of finite energy is regular form a residual set
(`TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_floerSobolevOperator`). There is no
restriction on the index of the cylinders or on their energy.

The proof is by the Sard–Smale theorem. Every Floer cylinder in `B` converges to one-periodic orbits
at its ends, and there are finitely many of those, so it suffices to consider the cylinders between
two given orbits
(`mem_residual_setOf_forall_connectingCylinderSet_surjective_floerSobolevOperator`, in the
namespace `TauCeti.SymplecticForm`). By exponential decay these are, for all `h` together, the zeros
`(ξ, h)` of one universal section on `W^{1,p}(ℝ × S¹, F)` times the carrier, `2 < p < ∞`
(`TauCeti.SymplecticForm.exists_universalSection_perturbHomotopy`). At a zero its derivative in `ξ`
is `D_u`, a Fredholm operator whose index is the difference of the Conley–Zehnder indices of the two
orbits, and its total derivative is onto by unique continuation
(`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianTimeVariation_eq_top`).
The surjectivity of `D_u` does not depend on the exponent `p`.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Theorem 3.1.6.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Manifold Topology

namespace TauCeti.SymplecticForm

open Floer
open CylinderSobolev (continuousValue)
open StripSobolev (jet stripMeasure)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {B : Set F}
  {u₀ : ℝ × ℝ → F} {Lm Lp : ℝ≥0} {xm xp : ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
include hω hcyl hH hHper hJ hJper hB hJc

section Orbits

variable (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
  (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
  (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
include hxm hxp hndm hndp

/-- **The linearized operator of a continuation cylinder on `W^{1,p}`**, `2 ≤ p < ∞`: it has bounded
coefficients, it is Fredholm, its index is the difference of the Conley–Zehnder indices of the ends,
and it is onto exactly when the operator on `W^{1,2}` is. -/
private theorem memLp_and_isFredholm_and_index_eq_and_surjective_iff
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHp : ContDiff ℝ 3 (uncurry Hp))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {u : ℝ × ℝ → F} (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    let D (q : ℝ≥0∞) [Fact (1 ≤ q)] := ω.floerSobolevOperator q
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u
    MemLp (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H
        u) ∞ stripMeasure ∧ (D p).IsFredholm ∧
      ((D p).index : ℝ) =
        ω.orbitConleyZehnderIndex (hHp.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
          ω.orbitConleyZehnderIndex (hHm.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) ∧
      (Surjective (D p) ↔ Surjective (D 2)) := by
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  have hJ₂ := hJ.of_le (hle (n := 2))
  have hKs : ContDiff ℝ 2 (uncurry fun (_ : ℝ × ℝ) (_ : F) ↦ (0 : ℝ)) := contDiff_const
  have hKt := hH.of_le (hle (n := 2))
  have hcu := isCylindricalNearEnds_of_contDiff hcyl (hJ.of_le (hle (n := 1))) hKs hKt u
  have hδm := tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
    (fun _ _ ↦ rfl) hHper hB hJt hu hxm hum
  have hδp := tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
    (fun _ _ ↦ rfl) hHper hB hJt hu hxp hup
  have hxmper := periodic_of_tendsto_of_mem_floerCylinderSet hu hum.tendsto_at
  have hxpper := periodic_of_tendsto_of_mem_floerCylinderSet hu hup.tendsto_at
  have hHmper := hcyl.periodic_hamiltonian_neg hHper
  have hHpper := hcyl.periodic_hamiltonian_pos hHper
  have hu₂ := contDiff_of_mem_floerCylinderSet (n := 2) hu
  have huper := periodic_of_mem_floerCylinderSet hu
  exact ⟨ω.memLp_floerJetCoeff_of_cylindrical hcu (hu₂.of_le one_le_two)
      (hHm.of_le (by norm_num)) (hcyl.contDiff_almostComplex_neg (hJ.of_le (hle (n := 1))))
      hum.tendstoUniformlyOn hδm (hHp.of_le (by norm_num))
      (hcyl.contDiff_almostComplex_pos (hJ.of_le (hle (n := 1)))) hup.tendstoUniformlyOn hδp,
    ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω hcu hJ₂ hJper hJc
      hu₂ huper hLm hHm hHmper hxm hxmper hndm hum.tendstoUniformlyOn hδm hLp hHp hHpper hxp hxpper
      hndp hup.tendstoUniformlyOn hδp hp hpt,
    ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le hω hcu hJ₂ hJper hJc
      hu₂ huper hLm hHm hHmper hxm hxmper hndm hum.tendstoUniformlyOn hδm hLp hHp hHpper hxp hxpper
      hndp hup.tendstoUniformlyOn hδp hp hpt hKs hKt,
    ω.surjective_floerSobolevOperator_iff hω hcu hJ₂ hJper hJc hu₂ huper hLm hHm hHmper hxm hxmper
      hndm hum.tendstoUniformlyOn hδm hLp hHp hHpper hxp hxpper hndp hup.tendstoUniformlyOn hδp
      hp hpt le_rfl ENNReal.ofNat_ne_top⟩

omit hω in
/-- A Floer cylinder `u` of a homotopy `H'` with the same ends as `H`, between the same orbits as
the Floer cylinder `w` of `H`, is `w + ξ` for some `ξ ∈ W^{1,p}(ℝ × S¹, F)`, `2 < p < ∞`. -/
private theorem exists_add_continuousValue_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {H' : ℝ × ℝ → F → ℝ} (hcyl' : IsCylindricalNearEnds J (fun _ _ ↦ 0) H' Jm Jp Hm Hp R u₀)
    (hH' : ContDiff ℝ (⊤ : ℕ∞) (uncurry H')) (hHper' : ∀ s t, H' (s, t + 1) = H' (s, t))
    {w u : ℝ × ℝ → F} (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H' B xm xp) :
    ∃ ξ : CylinderSobolev.W1p F p, (fun z ↦ w z + continuousValue p ξ z) = u := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨ξ, hξ⟩ := exists_ae_eq_jet_sub_of_mem_connectingCylinderSet hcyl hH hHper hJ hJper hB
    (fun z x _ ↦ (hJc z x).tames) hLm hLp hxm hndm hxp hndp hpt hcyl' hH' hHper' hw hu
  obtain ⟨⟨E, hw⟩, -, -⟩ := mem_connectingCylinderSet.1 hw
  obtain ⟨⟨E', hu⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  refine ⟨ξ, funext fun z ↦ ?_⟩
  rw [CylinderSobolev.coe_continuousValue_eq_of_ae_eq_jet hp hpt
    ((contDiff_of_mem_floerCylinderSet (n := 1) hu).continuous.sub
      (contDiff_of_mem_floerCylinderSet (n := 1) hw).continuous)
    (fun s t ↦ congrArg₂ (· - ·) (periodic_of_mem_floerCylinderSet hu s t)
      (periodic_of_mem_floerCylinderSet hw s t)) ξ hξ, Pi.sub_apply, add_sub_cancel]

variable {C : Compacts ((ℝ × ℝ) × F)}
  (hC : (C : Set ((ℝ × ℝ) × F)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ)
  {z₀ : ℝ × ℝ} (hz₀ : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F)))
include hC hz₀

/-- **The universal operator is onto.** A continuous linear map on `W^{1,p}(ℝ × S¹, F)` times the
carrier, `2 ≤ p < ∞`, that is `D_u` on the first factor, for a Floer cylinder `u` in `B` between
nondegenerate orbits, and the variation `-J(u) X_k(u)` on the second, is onto. -/
private theorem surjective_of_comp_inl_eq_floerSobolevOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hpt : p ≠ ∞) {u : ℝ × ℝ → F}
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    {L : CylinderSobolev.W1p F p × SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C →L[ℝ]
      MeasureTheory.Lp F p stripMeasure}
    (hL₁ : L.comp (ContinuousLinearMap.inl ℝ _ _) = ω.floerSobolevOperator p
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u)
    (hL₂ : ∀ k, L (0, k) =ᵐ[stripMeasure] fun z ↦
      -(J z (u z)).toLinearMap.toContinuousLinearMap (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C k (z, y)) (u z))) : Surjective L := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨hM, hD, -, -⟩ := memLp_and_isFredholm_and_index_eq_and_surjective_iff hω hcyl hH hHper hJ
    hJper hB hJc hLm hLp hxm hxp hndm hndp
    (hcyl.contDiff_endData_neg hJ (hH.of_le (hle (n := 3)))).2
    (hcyl.contDiff_endData_pos hJ (hH.of_le (hle (n := 3)))).2 hp hpt hu
  obtain ⟨⟨E, hu⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  have hz₀u := hz₀ _ (mem_of_mem_floerCylinderSet hu z₀)
  have htop := range_floerSobolevOperator_sup_span_hamiltonianTimeVariation_eq_top
    (T := range fun k : SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C ↦ L (0, k))
    (ENNReal.one_lt_two.trans_le hp) hpt (hJ.of_le (hle (n := 2))) (fun _ ↦ by ext v; simp)
    contDiff_const (hH.of_le (hle (n := 3))) (contDiff_of_mem_floerCylinderSet (n := 2) hu) hM
    hD.isClosed_range hD.finite_coker ⟨mem_univ _, (hC (interior_subset hz₀u)).1.2⟩ hz₀u
    fun k ↦ ⟨_, mem_range_self k, hL₂ k⟩
  refine LinearMap.range_eq_top.1 (top_le_iff.1 (htop.symm.le.trans (sup_le ?_ ?_)))
  · rw [← hL₁]
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨(0, k), rfl⟩

/-- **The Sard–Smale argument for the cylinders between two orbits.** Let `w` be a Floer cylinder
in `B` between the two orbits for the homotopy perturbed by `h₀`, and let `Φ` be a universal section
around `w` on `W^{1,p}`, `2 < p < ∞`, as in
`TauCeti.SymplecticForm.exists_universalSection_perturbHomotopy`. Then the regular values of the
projection of its zeros to the carrier are perturbations for which the cylinders between the two
orbits are regular. -/
private theorem mem_residual_of_universalSection {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ∞)
    {h₀ : SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C} {w : ℝ × ℝ → F}
    (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
      (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h₀)) B xm xp)
    {Φ : CylinderSobolev.W1p F p × SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C →
      MeasureTheory.Lp F p stripMeasure} (hΦs : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦ : ∀ x h, (fun z ↦ w z + continuousValue p x z) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
        (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) B xm xp →
      Φ (x, h) = 0 ∧
      HasFDerivAt (fun x' ↦ Φ (x', h))
        (ω.floerSobolevOperator p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h))
          fun z ↦ w z + continuousValue p x z) x ∧
      ∀ k, fderiv ℝ Φ (x, h) (0, k) =ᵐ[stripMeasure] fun z ↦
        -(J z (w z + continuousValue p x z)).toLinearMap.toContinuousLinearMap
          (ω.hamiltonianVectorField
            (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C k (z, y))
            (w z + continuousValue p x z))) :
    {h : SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C |
      ∀ u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
        (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) B xm xp,
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) u)} ∈
      residual (SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C) := by
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have : SecondCountableTopology (SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C) :=
    UniformSpace.secondCountable_of_separable _
  have hHm := (hcyl.contDiff_endData_neg hJ (hH.of_le (by simp : (3 : WithTop ℕ∞) ≤ _))).2
  have hHp := (hcyl.contDiff_endData_pos hJ (hH.of_le (by simp : (3 : WithTop ℕ∞) ≤ _))).2
  let ι := supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C
  -- The perturbed homotopies satisfy the hypotheses on `H`.
  have hs (h) : tsupport (ι h) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ :=
    (ι h).tsupport_subset.trans hC
  have hHs (h) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (perturbHomotopy H (ι h))) :=
    contDiff_uncurry_perturbHomotopy hH (ι h).contDiff (ι h).hasCompactSupport (hs h)
  have hcyls (h) := hcyl.perturbHomotopy (hH.of_le (by simp)) ((ι h).contDiff.of_le (by simp))
    (ι h).hasCompactSupport (hs h)
  have hpkg (h) (u) := memLp_and_isFredholm_and_index_eq_and_surjective_iff hω (hcyls h) (hHs h)
    (perturbHomotopy_add_one hHper) hJ hJper hB hJc hLm hLp hxm hxp hndm hndp hHm hHp hp.le hpt
    (u := u)
  set c := ω.orbitConleyZehnderIndex (hHp.of_le (by norm_num))
      (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
    ω.orbitConleyZehnderIndex (hHm.of_le (by norm_num))
      (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt)
  -- At the solutions the derivative of the universal section in the first variable is `D_u`.
  have hinl (r : CylinderSobolev.W1p F p × SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C)
      (hr : (fun z ↦ w z + continuousValue p r.1 z) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
        (perturbHomotopy H (ι r.2)) B xm xp) :
      (fderiv ℝ Φ r).comp (ContinuousLinearMap.inl ℝ _ _) = ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (perturbHomotopy H (ι r.2)) fun z ↦ w z + continuousValue p r.1 z :=
    (((hΦs 1).differentiable one_ne_zero r).hasFDerivAt.comp r.1
      (hasFDerivAt_prodMk_left r.1 r.2)).unique (hΦ r.1 r.2 hr).2.1
  refine mem_of_superset (mem_residual_setOf_isRegularParameterOn (f := Φ) (c := 0)
    (U := {r | (fun z ↦ w z + continuousValue p r.1 z) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
      (perturbHomotopy H (ι r.2)) B xm xp}) (n := (⌈c⌉.toNat + 1 : ℕ))
    (fun r _ _ ↦ (hΦs _).contDiffAt) (fun r hr _ ↦ hinl r hr ▸ (hpkg _ _ hr).2.1)
    (fun r hr _ ↦ ?_) fun r hr _ ↦ ?_) fun h hh u hu ↦ ?_
  · exact surjective_of_comp_inl_eq_floerSobolevOperator hω (hcyls _) (hHs _)
      (perturbHomotopy_add_one hHper) hJ hJper hB hJc hLm hLp hxm hxp hndm hndp hC hz₀ hp.le hpt hr
      (hinl r hr) (hΦ r.1 r.2 hr).2.2
  · rw [hinl r hr, ← (hpkg _ _ hr).2.2.1, Int.ceil_intCast]
  · -- A cylinder of the homotopy perturbed by `h` is `w + ξ` with `ξ ∈ W^{1,p}`.
    obtain ⟨ξ, rfl⟩ := exists_add_continuousValue_eq (hcyls h₀) (hHs h₀)
      (perturbHomotopy_add_one hHper) hJ hJper hB hJc hLm hLp hxm hxp hndm hndp hp hpt (hcyls h)
      (hHs h) (perturbHomotopy_add_one hHper) hw hu
    have hreg := isRegularParameterOn_iff.1 hh ξ hu (hΦ ξ h hu).1
    rw [hinl (ξ, h) hu] at hreg
    exact (hpkg h _ hu).2.2.2.1 hreg

/-- **For a generic perturbation of the homotopy, the continuation cylinders between two orbits are
regular.** Under the hypotheses of
`TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_floerSobolevOperator`, let `x₋` and
`x₊` be nondegenerate orbits of `H₋` and `H₊`. For all `h` in a residual subset of the separable
Banach carrier of smooth functions supported in `C`, the linearized operator on `W^{1,2}` is onto
along every Floer cylinder in `B` from `x₋` to `x₊` of the homotopy `H` perturbed by `h`. -/
theorem mem_residual_setOf_forall_connectingCylinderSet_surjective_floerSobolevOperator :
    {h : SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C |
      ∀ u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
        (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) B xm xp,
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) u)} ∈
      residual (SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C) := by
  -- If there is no such cylinder for any perturbation, there is nothing to prove. Otherwise one of
  -- them, `w`, is the reference map.
  by_cases hne : ∃ (h₀ : SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C) (w : ℝ × ℝ → F),
      w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
        (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h₀)) B xm xp
  swap
  · exact mem_of_superset univ_mem fun h _ u hu ↦ (hne ⟨h, u, hu⟩).elim
  obtain ⟨h₀, w, hw⟩ := hne
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_universalSection_perturbHomotopy (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top hcyl hH hHper hJ hB (fun z x _ ↦ (hJc z x).tames) hC hw
  exact mem_residual_of_universalSection hω hcyl hH hHper hJ hJper hB hJc hLm hLp hxm hxp hndm hndp
    hC hz₀ (by norm_num) ENNReal.ofNat_ne_top hw hΦs hΦ

end Orbits

variable (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
include hndm hndp

/-- **Generic homotopies have regular continuation cylinders.** Let `F` be a finite-dimensional
complex inner product space with symplectic form `ω = Im ⟪·, ·⟫`, let `H` be a smooth homotopy and
`J` a smooth family of `ω`-compatible almost complex structures, of period one in `t` and
cylindrical near the ends with radius `R`. Let the suspended vector fields of the ends `H₋` and `H₊`
be globally Lipschitz, and let their one-periodic orbits in the compact set `B` be nondegenerate.
Let `C` be a compact set over the open rectangle `(-R, R) × (0, 1)` whose interior contains
`{z₀} × B` for some point `z₀`. Then for all `h` in a residual subset of the separable Banach
carrier of smooth functions supported in `C`, the homotopy `H` perturbed by `h` has only regular
Floer cylinders in `B`: along each of them, of any finite energy and any index, the linearized
operator `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` is onto. -/
theorem mem_residual_setOf_forall_surjective_floerSobolevOperator
    {C : Compacts ((ℝ × ℝ) × F)}
    (hC : (C : Set ((ℝ × ℝ) × F)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ)
    {z₀ : ℝ × ℝ} (hz₀ : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F))) :
    {h : SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C |
      ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0)
        (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) B E,
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) u)} ∈
      residual (SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C) := by
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  -- There are finitely many pairs of orbits, so the perturbations that are generic for all of them
  -- form a residual set.
  have hall : ∀ᶠ h in residual (SupportedInCarrier ((ℝ × ℝ) × F) ℝ ⊤ C),
      ∀ x ∈ ω.periodicOrbitsIn Hm B, ∀ y ∈ ω.periodicOrbitsIn Hp B,
        ∀ u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
          (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) B x y,
          Surjective (ω.floerSobolevOperator 2
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h)) u) := by
    refine (ω.finite_periodicOrbitsIn hLm hB hndm).eventually_all.2 fun x hx ↦
      (ω.finite_periodicOrbitsIn hLp hB hndp).eventually_all.2 fun y hy ↦ ?_
    obtain ⟨hx₁, hx₂, hx₃⟩ := mem_periodicOrbitsIn.1 hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := mem_periodicOrbitsIn.1 hy
    exact mem_residual_setOf_forall_connectingCylinderSet_surjective_floerSobolevOperator hω hcyl hH
      hHper hJ hJper hB hJc hLm hLp hx₂ hy₂ (hndm x hx₁ hx₂ hx₃) (hndp y hy₁ hy₂ hy₃) hC hz₀
  refine mem_of_superset hall fun h hh E u hu ↦ ?_
  -- Every Floer cylinder in `B` runs between two of these orbits.
  let k := supportedInCarrierMap ((ℝ × ℝ) × F) ℝ ⊤ C h
  have hs : tsupport k ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ := k.tsupport_subset.trans hC
  have hcyl' := hcyl.perturbHomotopy (hH.of_le (by simp)) (k.contDiff.of_le (by simp))
    k.hasCompactSupport hs
  have hH' := contDiff_uncurry_perturbHomotopy hH k.contDiff k.hasCompactSupport hs
  obtain ⟨x, hx₁, hx₂, hx₃, hxu⟩ := exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
    hcyl' contDiff_const hH' hJ (fun _ _ ↦ rfl) (perturbHomotopy_add_one hHper) hJper hB hJt hLm
    hndm hu
  obtain ⟨y, hy₁, hy₂, hy₃, hyu⟩ := exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
    hcyl' contDiff_const hH' hJ (fun _ _ ↦ rfl) (perturbHomotopy_add_one hHper) hJper hB hJt hLp
    hndp hu
  exact hh x (mem_periodicOrbitsIn.2 ⟨hx₁, hx₂, hx₃⟩) y (mem_periodicOrbitsIn.2 ⟨hy₁, hy₂, hy₃⟩) u
    (mem_connectingCylinderSet.2 ⟨⟨E, hu⟩, hxu, hyu⟩)

end TauCeti.SymplecticForm
