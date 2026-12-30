/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Rigid

/-!
# Gluing continuation cylinders of two consecutive homotopies

Let `(V, ω)` be a finite-dimensional symplectic vector space. Let `(H₁, J₁)` be a homotopy of
Hamiltonians and almost complex structures from `(H₋, J₋)` to `(H, J)`, and `(H₂, J₂)` one from
`(H, J)` to `(H₊, J₊)`, both cylindrical near the ends, with concatenation `(H₁ #_R H₂, J₁ #_R J₂)`
(`TauCeti.Floer.concatHomotopy`). Let `u` be a continuation cylinder of the first homotopy from the
orbit `x₀` of `H₋` to the orbit `x` of `H`, and `v` one of the second from `x` to the orbit `x₁` of
`H₊`. Suppose that the orbits are nondegenerate and that `u` and `v` are *rigid*: their linearized
operators on `W^{1,q}(ℝ × S¹, V)`, for some `2 < q < ∞`, are bijective. This file shows that `u` and
`v` glue to a continuation cylinder of the concatenated homotopy, for large `R`:

* in a ball of `W^{1,q}` whose radius does not depend on `R`, there is exactly one `ξ_R` for which
  `w_R + ξ_R` is a continuation cylinder of the concatenated homotopy from `x₀` to `x₁`, where `w_R`
  is the pre-glued map (`TauCeti.Floer.preglue`), and `ξ_R → 0` as `R → ∞`
  (`TauCeti.SymplecticForm.`
  `exists_tendsto_zero_eventually_forall_mem_connectingCylinderSet_concatHomotopy_iff`);
* the glued cylinders, translated by `R` and by `-R`, converge to `u` and to `v`, locally uniformly
  (`TauCeti.SymplecticForm.`
  `exists_eventually_mem_connectingCylinderSet_concatHomotopy_and_tendstoLocallyUniformly`).

The gluing theorem for domain-dependent data
(`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Rigid`) asks for bounds on the data
that are global in the target. The two homotopies are therefore truncated outside a neighbourhood of
the values of `u` and `v`, by the same cutoff, so that the truncated data still agree on the neck.
Near the pre-glued map the truncated data and the original ones give the same equation.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on gluing.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {H₁ H₂ : ℝ × ℝ → V → ℝ}
  {Jm J Jp : ℝ → V → AlmostComplexStructure V} {Hm H Hp : ℝ → V → ℝ} {S : ℝ} {K K₀ : Set V}
  {w₁ w₂ u v : ℝ × ℝ → V} {x₀ x x₁ : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable (hcyl₁ : IsCylindricalNearEnds J₁ (fun _ _ ↦ 0) H₁ Jm J Hm H S w₁)
  (hcyl₂ : IsCylindricalNearEnds J₂ (fun _ _ ↦ 0) H₂ J Jp H Hp S w₂)
  (hH₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₁)) (hH₂ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₂))
  (hH₁per : ∀ s t, H₁ (s, t + 1) = H₁ (s, t)) (hH₂per : ∀ s t, H₂ (s, t + 1) = H₂ (s, t))
  (hJ₁ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJ₂ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJ₁per : ∀ s t, J₁ (s, t + 1) = J₁ (s, t)) (hJ₂per : ∀ s t, J₂ (s, t + 1) = J₂ (s, t))

section Truncation

/-- The almost complex structures `J` multiplied by the cutoff `χ`. -/
private noncomputable def cutJ (χ : V → ℝ) (j : V → AlmostComplexStructure V) (y : V) : V →L[ℝ] V :=
  χ y • (j y).toLinearMap.toContinuousLinearMap

/-- The Hamiltonian `h` multiplied by the cutoff `χ`. -/
private noncomputable def cutH (χ h : V → ℝ) (y : V) : ℝ := χ y * h y

/-- The bounds on Floer data `(J', 0, H')` asked by the gluing theorem. -/
private def IsBoundedData (ω : SymplecticForm V) (A : ℝ≥0) (J' : ℝ × ℝ → V → V →L[ℝ] V)
    (H' : ℝ × ℝ → V → ℝ) : Prop :=
  (∀ z y, ‖J' z y‖ ≤ A) ∧ (∀ z y, ‖fderiv ℝ (J' z) y‖ ≤ A) ∧
    (∀ z, LipschitzWith A (fderiv ℝ (J' z))) ∧
    (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z) y‖ ≤ A) ∧
    ∀ z, LipschitzWith A (fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z))

/-- Bounds on Floer data pass to data all of whose values are values of the first. -/
private theorem IsBoundedData.of_forall_exists {A : ℝ≥0} {J' J'' : ℝ × ℝ → V → V →L[ℝ] V}
    {H' H'' : ℝ × ℝ → V → ℝ} (h : IsBoundedData ω A J' H')
    (hz : ∀ z, ∃ z', J' z' = J'' z ∧ H' z' = H'' z) : IsBoundedData ω A J'' H'' := by
  have hG {z z' : ℝ × ℝ} (hJ : J' z' = J'' z) (hH : H' z' = H'' z) :
      ω.floerZerothOrder J'' (fun _ _ ↦ 0) H'' z = ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z' :=
    funext fun y ↦ by simp only [floerZerothOrder_def, hJ, hH]
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩ <;>
    obtain ⟨z', hJ, hH⟩ := hz z
  · exact hJ ▸ h₁ z'
  · exact hJ ▸ h₂ z'
  · exact hJ ▸ h₃ z'
  · exact hG hJ hH ▸ h₄ z'
  · exact hG hJ hH ▸ h₅ z'

include hcyl₁ hcyl₂ hH₁ hH₂ hH₁per hH₂per hJ₁ hJ₂ hJ₁per hJ₂per in
/-- One cutoff, equal to one near the compact set `K₀`, truncates both homotopies to bounded data.
The two are truncated together, as the values of a single concatenation, so that the truncated data
still agree on the neck. -/
private theorem exists_cutoff_isBoundedData (hK₀ : IsCompact K₀) :
    ∃ χ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ᶠ y in 𝓝ˢ K₀, χ y = 1) ∧ ∃ A : ℝ≥0,
      IsBoundedData ω A (fun z ↦ cutJ χ (J₁ z)) (fun z ↦ cutH χ (H₁ z)) ∧
      IsBoundedData ω A (fun z ↦ cutJ χ (J₂ z)) (fun z ↦ cutH χ (H₂ z)) := by
  set R := |S| + 1
  have hSR : |S| < R := lt_add_one _
  have hR : S < R := (le_abs_self S).trans_lt hSR
  have hcyl := hcyl₁.concat hcyl₂ (hJ₁.of_le (by simp)) contDiff_const (hH₁.of_le (by simp))
    (hJ₂.of_le (by simp)) contDiff_const (hH₂.of_le (by simp)) hSR w₁
  rw [concatHomotopy_const] at hcyl
  obtain ⟨χ, hχ, hχ1, A, hA⟩ := ω.exists_cutoff_eventually_nhdsSet_eq_one_and_floerData_bounds
    (J := fun z y ↦ (concatHomotopy J₁ J₂ R z y).toLinearMap.toContinuousLinearMap)
    (Ks := fun _ _ ↦ 0) (Kt := concatHomotopy H₁ H₂ R)
    ((hcyl₁.contDiff_concatHomotopy_almostComplex hcyl₂ hJ₁ hJ₂ hR).of_le (by simp)) contDiff_const
    ((hcyl₁.contDiff_concatHomotopy_hamiltonianT hcyl₂ hH₁ hH₂ hR).of_le (by simp))
    (isCompact_Icc.prod isCompact_Icc)
    (fun z ↦ (hcyl.exists_mem_Icc_prod_Icc_eq (concatHomotopy_add_one hJ₁per hJ₂per)
      (fun _ _ ↦ rfl) (concatHomotopy_add_one hH₁per hH₂per) z).imp
      fun z' h ↦ ⟨h.1, by simp only [h.2.1], h.2.2⟩) hK₀
  simp only [mul_zero] at hA
  have hA' : IsBoundedData ω A (fun z ↦ cutJ χ (concatHomotopy J₁ J₂ R z))
      (fun z ↦ cutH χ (concatHomotopy H₁ H₂ R z)) := hA
  -- The values of the pair `(J₁, H₁)` and those of `(J₂, H₂)` are values of the concatenation.
  have hrange := range_concatHomotopy (D₁ := fun z ↦ (J₁ z, H₁ z)) (D₂ := fun z ↦ (J₂ z, H₂ z))
    (D := fun t ↦ (J t, H t)) (fun z hz ↦ Prod.ext (hcyl₁.almostComplex_eq_of_le z hz)
      (hcyl₁.hamiltonianT_eq_of_le z hz)) (fun z hz ↦ Prod.ext
      (hcyl₂.almostComplex_eq_of_le_neg z hz) (hcyl₂.hamiltonianT_eq_of_le_neg z hz)) hR
  have hval {j : V → AlmostComplexStructure V} {h : V → ℝ}
      (hm : (j, h) ∈ range (fun z ↦ (J₁ z, H₁ z)) ∪ range fun z ↦ (J₂ z, H₂ z)) :
      ∃ z, cutJ χ (concatHomotopy J₁ J₂ R z) = cutJ χ j ∧
        cutH χ (concatHomotopy H₁ H₂ R z) = cutH χ h := by
    obtain ⟨z, hz⟩ := hrange ▸ hm
    have h₁ := (apply_concatHomotopy Prod.fst _ _ R z).symm.trans (congrArg Prod.fst hz)
    have h₂ := (apply_concatHomotopy Prod.snd _ _ R z).symm.trans (congrArg Prod.snd hz)
    exact ⟨z, congrArg (cutJ χ) h₁, congrArg (cutH χ) h₂⟩
  exact ⟨χ, hχ, hχ1, A, hA'.of_forall_exists fun z ↦ hval (.inl (mem_range_self z)),
    hA'.of_forall_exists fun z ↦ hval (.inr (mem_range_self z))⟩

section Cut

variable {χ : V → ℝ} {y : V} (hχ : ∀ᶠ y' in 𝓝 y, χ y' = 1)
include hχ

private theorem cutJ_eventuallyEq (j : V → AlmostComplexStructure V) :
    cutJ χ j =ᶠ[𝓝 y] fun y ↦ (j y).toLinearMap.toContinuousLinearMap :=
  hχ.mono fun y' h ↦ by simp [cutJ, h]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem cutH_eventuallyEq (h : V → ℝ) : cutH χ h =ᶠ[𝓝 y] h :=
  hχ.mono fun y' hy ↦ by simp [cutH, hy]

end Cut

/-- Truncated smooth data are smooth. -/
private theorem contDiff_cut {χ : V → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℝ × ℝ → V → ℝ}
    (hJ' : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH' : ContDiff ℝ (⊤ : ℕ∞) (uncurry H')) :
    ContDiff ℝ 1 (uncurry fun z ↦ cutJ χ (J' z)) ∧
      ContDiff ℝ 2 (uncurry fun z ↦ cutH χ (H' z)) :=
  have hχ' : ContDiff ℝ (⊤ : ℕ∞) fun p : (ℝ × ℝ) × V ↦ χ p.2 := hχ.comp contDiff_snd
  ⟨(hχ'.smul hJ').of_le (by simp), (hχ'.mul hH').of_le (by simp)⟩

/-- Along a Floer cylinder with values where the cutoff is one near each point, the truncated data
give the same Floer equation and the same linearized operator. -/
private theorem floerOperator_cut_eq_zero_and_coeff {χ : V → ℝ} (hχ : ∀ᶠ y in 𝓝ˢ K₀, χ y = 1)
    {J' : ℝ × ℝ → V → AlmostComplexStructure V} {H' : ℝ × ℝ → V → ℝ} {E : ℝ}
    (hu : u ∈ ω.floerCylinderSet J' (fun _ _ ↦ 0) H' K₀ E) :
    (∀ z, ω.floerOperator (fun z ↦ cutJ χ (J' z)) (fun _ _ ↦ 0) (fun z ↦ cutH χ (H' z)) u z = 0) ∧
      ω.floerJetCoeff (fun z ↦ cutJ χ (J' z)) (fun _ _ ↦ 0) (fun z ↦ cutH χ (H' z)) u =
        ω.floerJetCoeff (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H'
          u := by
  have hy (z : ℝ × ℝ) := eventually_nhdsSet_iff_forall.1 hχ _ (mem_of_mem_floerCylinderSet hu z)
  refine ⟨fun z ↦ ?_, funext fun z ↦ ω.floerJetCoeff_congr_data_of_eventuallyEq u
    (cutJ_eventuallyEq (hy z) _) .rfl (cutH_eventuallyEq (hy z) _)⟩
  refine (ω.floerOperator_congr_data_of_eventuallyEq
    (J' := fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) u
    (cutJ_eventuallyEq (hy z) _).eq_of_nhds .rfl (cutH_eventuallyEq (hy z) _)).trans ?_
  exact (ω.floerOperator_eq_zero_iff J' _ H' u z).2
    (isComplexLinearMap_of_mem_floerCylinderSet hu z)

end Truncation

/-- **A continuation cylinder for truncated data.** Truncating the data of a continuation cylinder
`u` between orbits, by a cutoff `χ` equal to one near a compact set containing the values of `u`,
changes neither the Floer equation nor the linearized operator along `u`. So `u` solves the Floer
equation of the truncated data, its linearized operator has bounded coefficients, and it is
bijective if that of the original data is. Moreover `∂_t u` is bounded. -/
private theorem cut_properties_of_mem_connectingCylinderSet
    (hcyl₁ : IsCylindricalNearEnds J₁ (fun _ _ ↦ 0) H₁ Jm Jp Hm Hp S w₁)
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₁)) (hH₁per : ∀ s t, H₁ (s, t + 1) = H₁ (s, t))
    (hJ₁ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hK₀ : IsCompact K₀) (hJ₁t : ∀ z, ∀ y ∈ K₀, ω.Tames (J₁ z y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
    (hu : u ∈ ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ K₀ x₀ x₁)
    (hbu : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₁ u))
    {χ : V → ℝ} (hχ : ∀ᶠ y in 𝓝ˢ K₀, χ y = 1) :
    (∀ z, ω.floerOperator (fun z ↦ cutJ χ (J₁ z)) (fun _ _ ↦ 0) (fun z ↦ cutH χ (H₁ z)) u z = 0) ∧
      MemLp (ω.floerJetCoeff (fun z ↦ cutJ χ (J₁ z)) (fun _ _ ↦ 0) (fun z ↦ cutH χ (H₁ z)) u) ∞
        stripMeasure ∧
      Bijective (ω.floerSobolevOperator q (fun z ↦ cutJ χ (J₁ z)) (fun _ _ ↦ 0)
        (fun z ↦ cutH χ (H₁ z)) u) ∧
      ∃ B, ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B := by
  obtain ⟨⟨E, huE⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨huF, hc⟩ := floerOperator_cut_eq_zero_and_coeff hχ huE
  obtain ⟨hJm, hHm⟩ := hcyl₁.contDiff_endData_neg hJ₁ hH₁
  obtain ⟨hJp, hHp⟩ := hcyl₁.contDiff_endData_pos hJ₁ hH₁
  obtain ⟨B, hB⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl₁ contDiff_const
    (hH₁.of_le (by simp)) (hJ₁.of_le (by simp)) (fun _ _ ↦ rfl) hH₁per hK₀ hJ₁t E
  refine ⟨huF, hc ▸ ω.memLp_floerJetCoeff_of_cylindrical
    (isCylindricalNearEnds_of_contDiff hcyl₁ (hJ₁.of_le (by simp)) contDiff_const
      (hH₁.of_le (by simp)) u) (contDiff_of_mem_floerCylinderSet huE) (hHm.of_le (by simp))
    (hJm.of_le (by simp)) hum.tendstoUniformlyOn
    (tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl₁ contDiff_const hH₁ hJ₁
      (fun _ _ ↦ rfl) hH₁per hK₀ hJ₁t huE hx₀ hum) (hHp.of_le (by simp)) (hJp.of_le (by simp))
    hup.tendstoUniformlyOn
    (tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl₁ contDiff_const hH₁ hJ₁
      (fun _ _ ↦ rfl) hH₁per hK₀ hJ₁t huE hx₁ hup), ?_,
    B, fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hB u huE z)⟩
  rwa [floerSobolevOperator_def, hc, ← floerSobolevOperator_def]

section Glue

variable {L₀ L L₁ : ℝ≥0}
  (hLm : LipschitzWith L₀ (ω.timeDependentHamiltonianSuspension Hm))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hLp : LipschitzWith L₁ (ω.timeDependentHamiltonianSuspension Hp))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x₀ 0))
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
  (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (x₁ 0))
  (hK₀ : IsCompact K₀) (hJ₁t : ∀ z, ∀ y ∈ K₀, ω.Tames (J₁ z y))
  (hJ₂t : ∀ z, ∀ y ∈ K₀, ω.Tames (J₂ z y))
  (hu : u ∈ ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ K₀ x₀ x)
  (hv : v ∈ ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ K₀ x x₁)
include hcyl₁ hcyl₂ hH₁ hH₂ hH₁per hH₂per hJ₁ hJ₂ hJ₁per hJ₂per hx₀ hnd₀ hx hnd hx₁ hnd₁ hK₀ hJ₁t
  hJ₂t hu hv

omit [Fact (1 ≤ q)] in
/-- The two cylinders converge to the orbit between them exponentially, at a common rate. -/
private theorem exists_pos_eventually_norm_sub_le_exp :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (κ * s) := by
  obtain ⟨κ₁, hκ₁, C₁, T₁, h₁⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl₁ hH₁ hH₁per
      hJ₁ hJ₁per hK₀ hJ₁t hLm hL hx₀ hnd₀ hx hnd hu
  obtain ⟨κ₂, hκ₂, C₂, T₂, h₂⟩ :=
    exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_connectingCylinderSet hcyl₂ hH₂ hH₂per
      hJ₂ hJ₂per hK₀ hJ₂t hL hLp hx hnd hx₁ hnd₁ hv
  -- Weaken both estimates to the smaller rate and the larger constant.
  have hC : 0 ≤ max |C₁| |C₂| := (abs_nonneg _).trans (le_max_left _ _)
  have hue := (eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs h₁
    ((le_abs_self _).trans (le_max_left _ _)) hC (min_le_left κ₁ κ₂)).2
  have hve := (eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs h₂
    ((le_abs_self _).trans (le_max_right _ _)) hC (min_le_right κ₁ κ₂)).1
  exact ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|,
    hue.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _),
    hue.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _),
    hve.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _),
    hve.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _)⟩

/-- The truncated data of the two cylinders, with everything the gluing theorem asks of them: for
large `R` there is exactly one weak solution of the truncated concatenated data near the pre-glued
map. -/
private theorem exists_cutoff_exists_forall_ae_floer_preglue_add_iff
    (hq : 2 < q) (hqt : q ≠ ∞)
    (hbu : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₁ u))
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J₂ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₂ v)) :
    ∃ χ : V → ℝ, (∀ᶠ y in 𝓝ˢ K₀, χ y = 1) ∧ ∃ C r κ : ℝ, 0 < r ∧ 0 < κ ∧
      ∀ᶠ R in atTop, ∃ ξ : CylinderSobolev.W1p V q, ‖ξ‖ ≤ C * Real.exp (-(κ * R)) ∧
        ∀ η : CylinderSobolev.W1p V q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (fun _ ↦ 0) (preglue x u v R z + continuousValue q η z) +
            cutJ χ (concatHomotopy J₁ J₂ R z) (preglue x u v R z + continuousValue q η z)
              (fderiv ℝ (preglue x u v R) z (0, 1) + ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (cutH χ (concatHomotopy H₁ H₂ R z))
                  (preglue x u v R z + continuousValue q η z)) = 0) ↔ η = ξ) := by
  obtain ⟨⟨E, huE⟩, -, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨χ, hχ, hχ1, A, ⟨hA₁, hA₂, hA₃, hA₄, hA₅⟩, hB₁, hB₂, hB₃, hB₄, hB₅⟩ :=
    exists_cutoff_isBoundedData (ω := ω) hcyl₁ hcyl₂ hH₁ hH₂ hH₁per hH₂per hJ₁ hJ₂ hJ₁per hJ₂per hK₀
  obtain ⟨κ, hκ, C, hue, hdue, hve, hdve⟩ := exists_pos_eventually_norm_sub_le_exp hcyl₁ hcyl₂ hH₁
    hH₂ hH₁per hH₂per hJ₁ hJ₂ hJ₁per hJ₂per hLm hL hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hK₀ hJ₁t hJ₂t hu hv
  have hxK := mem_of_tendsto_of_mem_floerCylinderSet hK₀.isClosed huE hup.tendsto_at
  have hxper := periodic_of_tendsto_of_mem_floerCylinderSet huE hup.tendsto_at
  -- Along the orbit `x` the truncated Hamiltonian has the same vector field.
  have hxX (t : ℝ) : ω.hamiltonianVectorField (cutH χ (H t)) (x t) =
      ω.hamiltonianVectorField (H t) (x t) := ω.hamiltonianVectorField_congr_of_eventuallyEq
    (cutH_eventuallyEq (eventually_nhdsSet_iff_forall.1 hχ1 _ (hxK t)) _)
  simp only [← hxX] at hdue hdve
  obtain ⟨huF, hMu, hDu, Bu, hBu⟩ := cut_properties_of_mem_connectingCylinderSet hcyl₁ hH₁ hH₁per
    hJ₁ hK₀ hJ₁t hx₀ hx hu hbu hχ1
  obtain ⟨hvF, hMv, hDv, Bv, hBv⟩ := cut_properties_of_mem_connectingCylinderSet hcyl₂ hH₂ hH₂per
    hJ₂ hK₀ hJ₂t hx hx₁ hv hbv hχ1
  obtain ⟨hJ₁χ, hH₁χ⟩ := contDiff_cut hχ hJ₁ hH₁
  obtain ⟨hJ₂χ, hH₂χ⟩ := contDiff_cut hχ hJ₂ hH₂
  obtain ⟨C', r, hr, hξ⟩ :=
    ω.exists_pos_eventually_exists_forall_ae_floer_preglue_add_iff_of_eventually_eq hq hqt
      (J := fun t ↦ cutJ χ (J t)) (H := fun t ↦ cutH χ (H t)) (Ju := fun z ↦ cutJ χ (J₁ z))
      (Ksu := fun _ _ ↦ 0) (Ktu := fun z ↦ cutH χ (H₁ z)) (Jv := fun z ↦ cutJ χ (J₂ z))
      (Ksv := fun _ _ ↦ 0) (Ktv := fun z ↦ cutH χ (H₂ z))
      (Jg := fun R z ↦ cutJ χ (concatHomotopy J₁ J₂ R z)) (Ksg := fun _ _ _ ↦ 0)
      (Ktg := fun R z ↦ cutH χ (concatHomotopy H₁ H₂ R z))
      (fun t ↦ by simp only [hcyl₁.periodic_almostComplex_pos hJ₁per t])
      (fun t ↦ by simp only [hcyl₁.periodic_hamiltonian_pos hH₁per t])
      (fun t ↦ (hxX t).symm ▸ hx t) hxper (contDiff_of_mem_floerCylinderSet huE)
      (contDiff_of_mem_floerCylinderSet hvE) (periodic_of_mem_floerCylinderSet huE)
      (periodic_of_mem_floerCylinderSet hvE) hκ hue hdue hve hdve
      hJ₁χ contDiff_const hH₁χ hJ₂χ contDiff_const hH₂χ
      ((eventually_ge_atTop S).mono fun s hs t ↦ ⟨by
        rw [hcyl₁.almostComplex_eq_of_le (s, t) hs], rfl, by
        rw [hcyl₁.hamiltonianT_eq_of_le (s, t) hs]⟩)
      ((eventually_le_atBot (-S)).mono fun s hs t ↦ ⟨by
        rw [hcyl₂.almostComplex_eq_of_le_neg (s, t) hs], rfl, by
        rw [hcyl₂.hamiltonianT_eq_of_le_neg (s, t) hs]⟩)
      (.of_forall fun R z hz ↦ ⟨by rw [concatHomotopy_of_neg hz], rfl, by
        rw [concatHomotopy_of_neg hz]⟩)
      (.of_forall fun R z hz ↦ ⟨by rw [concatHomotopy_of_nonneg hz], rfl, by
        rw [concatHomotopy_of_nonneg hz]⟩)
      (fun z _ ↦ huF z) (fun z _ ↦ hvF z) hMu hMv hDu hDv
      (fun z ↦ (hBu z).trans (le_max_left Bu Bv)) (fun z ↦ (hBv z).trans (le_max_right Bu Bv))
      hA₁ hB₁ hA₂ hB₂ hA₃ hB₃ hA₄ hB₄ hA₅ hB₅
  exact ⟨χ, hχ1, C', r, κ, hr, hκ, hξ⟩

omit hJ₁per hJ₂per hx₀ hnd₀ hnd hx₁ hnd₁ hLm hL hLp [Fact (1 ≤ q)] in
/-- The pre-glued map is a smooth map with the ends `x₀` and `x₁` to which elements of `W^{1,q}` can
be added. -/
private theorem preglue_properties (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (preglue x u v R) ∧
      (∀ s t, preglue x u v R (s, t + 1) = preglue x u v R (s, t)) ∧
      (∃ B, ∀ z, ‖fderiv ℝ (preglue x u v R) z (1, 0)‖ ≤ B) ∧
      TendstoUniformly (fun s t ↦ preglue x u v R (s, t)) x₀ atBot ∧
      TendstoUniformly (fun s t ↦ preglue x u v R (s, t)) x₁ atTop := by
  obtain ⟨⟨E, huE⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hvE⟩, -, hvp⟩ := mem_connectingCylinderSet.1 hv
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤)
      (by simpa using (hcyl₁.contDiff_endData_pos hJ₁ hH₁).2) hx).of_le (by simp)
  have hw : ContDiff ℝ (⊤ : ℕ∞) (preglue x u v R) := contDiff_preglue hxs
    (contDiff_of_mem_floerCylinderSet huE) (contDiff_of_mem_floerCylinderSet hvE)
  have hwper := periodic_preglue (R := R)
    (periodic_of_tendsto_of_mem_floerCylinderSet huE hup.tendsto_at)
    (periodic_of_mem_floerCylinderSet huE) (periodic_of_mem_floerCylinderSet hvE)
  obtain ⟨Bu, hBu⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl₁ contDiff_const
    (hH₁.of_le (by simp)) (hJ₁.of_le (by simp)) (fun _ _ ↦ rfl) hH₁per hK₀ hJ₁t E
  obtain ⟨Bv, hBv⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl₂ contDiff_const
    (hH₂.of_le (by simp)) (hJ₂.of_le (by simp)) (fun _ _ ↦ rfl) hH₂per hK₀ hJ₂t E'
  obtain ⟨B, hB⟩ := exists_forall_norm_fderiv_preglue_le (hw.of_le (by simp)) hwper (hBu u huE)
    (hBv v hvE)
  exact ⟨hw, hwper, ⟨B, fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (1, 0) (by simp)).trans
    (hB z)⟩, tendstoUniformly_preglue_atBot hum, tendstoUniformly_preglue_atTop hvp⟩

omit hJ₁t hJ₂t in
/-- **The continuation cylinders glued from two rigid continuation cylinders.** Let `H₁` and `H₂` be
smooth homotopies of Hamiltonians, from `H₋` to `H` and from `H` to `H₊`, and `J₁` and `J₂` smooth
families of almost complex structures, from `J₋` to `J` and from `J` to `J₊`, all of period one in
`t` and cylindrical near the ends, and let the suspended vector fields of `H₋`, `H` and `H₊` be
globally Lipschitz. Let `u` be a continuation cylinder of `(H₁, J₁)` from `x₀` to `x`, and `v`
one of `(H₂, J₂)` from `x` to `x₁`, between nondegenerate orbits, with values in a compact set `K₀`.
Let `K` be a compact neighbourhood of `K₀` on which `J₁` and `J₂` are tamed by `ω`. For some
`2 < q < ∞` let the linearized operators `D_u` and `D_v` on `W^{1,q}(ℝ × S¹, V)` be bijective.

Then there are `r > 0` and `ξ_R ∈ W^{1,q}(ℝ × S¹, V)`, tending to zero as `R → ∞`, such that for
large `R` the correction `ξ_R` is the only `η` with `‖η‖ ≤ r` for which the corrected pre-glued map
`w_R + η` is a continuation cylinder in `K` from `x₀` to `x₁` for the concatenated data
`(H₁ #_R H₂, J₁ #_R J₂)`. -/
theorem exists_tendsto_zero_eventually_forall_mem_connectingCylinderSet_concatHomotopy_iff
    (hq : 2 < q) (hqt : q ≠ ∞) (hK : IsCompact K) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hJ₁K : ∀ z, ∀ y ∈ K, ω.Tames (J₁ z y)) (hJ₂K : ∀ z, ∀ y ∈ K, ω.Tames (J₂ z y))
    (hbu : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₁ u))
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J₂ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₂ v)) :
    ∃ r > 0, ∃ ξ : ℝ → CylinderSobolev.W1p V q, Tendsto ξ atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, ‖ξ R‖ ≤ r ∧ ∀ η : CylinderSobolev.W1p V q, ‖η‖ ≤ r →
        ((fun z ↦ preglue x u v R z + continuousValue q η z) ∈
          ω.connectingCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R) K
            x₀ x₁ ↔ η = ξ R) := by
  have hJ₁t (z : ℝ × ℝ) (y : V) (hy : y ∈ K₀) := hJ₁K z y (subset_of_mem_nhdsSet hK₀K hy)
  have hJ₂t (z : ℝ × ℝ) (y : V) (hy : y ∈ K₀) := hJ₂K z y (subset_of_mem_nhdsSet hK₀K hy)
  obtain ⟨⟨E, huE⟩, -, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hvE⟩, hvm, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨χ, hχ, C, r₁, κ, hr₁, hκ, hξ⟩ := exists_cutoff_exists_forall_ae_floer_preglue_add_iff
    hcyl₁ hcyl₂ hH₁ hH₂ hH₁per hH₂per hJ₁ hJ₂ hJ₁per hJ₂per hLm hL hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hK₀
    hJ₁t hJ₂t hu hv hq hqt hbu hbv
  -- Small corrections of `w_R` stay in `K` and where the truncated data are the original ones.
  obtain ⟨r₂, hr₂, hU⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK₀
    (mem_of_mem_floerCylinderSet huE) (mem_of_mem_floerCylinderSet hvE) hup hvm
    (inter_mem hK₀K hχ.eventually_nhdsSet) q
  have hC := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  obtain ⟨ξ, hξ⟩ := Filter.skolem.1 hξ
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ξ, squeeze_zero_norm' (hξ.mono fun R hR ↦ hR.1) hC, ?_⟩
  filter_upwards [hξ, hU, hC.eventually (ge_mem_nhds (lt_min hr₁ hr₂)), eventually_gt_atTop |S|]
    with R ⟨hξe, h⟩ hRU hRC hRS
  refine ⟨hξe.trans hRC, fun η hη ↦ ?_⟩
  have hSR := (abs_lt.1 hRS).2
  obtain ⟨hw, hwper, ⟨B, hB⟩, hwm, hwp⟩ := preglue_properties hcyl₁ hcyl₂ hH₁ hH₂ hH₁per hH₂per hJ₁
    hJ₂ hx hK₀ hJ₁t hJ₂t hu hv R
  have hcyl := hcyl₁.concat hcyl₂ (hJ₁.of_le (by simp)) contDiff_const (hH₁.of_le (by simp))
    (hJ₂.of_le (by simp)) contDiff_const (hH₂.of_le (by simp)) hRS u
  rw [concatHomotopy_const] at hcyl
  have hηU := hRU η (hη.trans (min_le_right _ _))
  rw [add_continuousValue_mem_connectingCylinderSet_iff_ae_floer_of_tendstoUniformly hcyl
    (hcyl₁.contDiff_concatHomotopy_hamiltonianT hcyl₂ hH₁ hH₂ hSR)
    (hcyl₁.contDiff_concatHomotopy_almostComplex hcyl₂ hJ₁ hJ₂ hSR)
    (concatHomotopy_add_one hJ₁per hJ₂per) hK
    (concatHomotopy_induction (P := fun j : V → AlmostComplexStructure V ↦ ∀ y ∈ K, ω.Tames (j y))
      hJ₁K hJ₂K R)
    (concatHomotopy_add_one hH₁per hH₂per) hx₀ hx₁ hq hqt hw hwper hB hwm hwp fun z ↦ (hηU z).1]
  refine (eventually_congr (.of_forall fun z ↦ ?_)).trans (h η (hη.trans (min_le_left _ _)))
  rw [(cutJ_eventuallyEq (hηU z).2 _).eq_of_nhds,
    ω.hamiltonianVectorField_congr_of_eventuallyEq (cutH_eventuallyEq (hηU z).2 _),
    hamiltonianVectorField_const, Pi.zero_apply, sub_zero]

omit hJ₁t hJ₂t in
/-- **Two rigid continuation cylinders are the limit of continuation cylinders of the concatenated
homotopies.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_tendsto_zero_eventually_forall_mem_connectingCylinderSet_concatHomotopy_iff`, for large `R`
there are continuation cylinders `G_R` in `K` from `x₀` to `x₁` for the concatenated data
`(H₁ #_R H₂, J₁ #_R J₂)` such that, as `R → ∞`, the maps `(s, t) ↦ G_R(s - R, t)` converge to `u`
and `(s, t) ↦ G_R(s + R, t)` to `v`, locally uniformly. -/
theorem exists_eventually_mem_connectingCylinderSet_concatHomotopy_and_tendstoLocallyUniformly
    (hq : 2 < q) (hqt : q ≠ ∞) (hK : IsCompact K) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hJ₁K : ∀ z, ∀ y ∈ K, ω.Tames (J₁ z y)) (hJ₂K : ∀ z, ∀ y ∈ K, ω.Tames (J₂ z y))
    (hbu : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₁ u))
    (hbv : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J₂ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₂ v)) :
    ∃ G : ℝ → ℝ × ℝ → V,
      (∀ᶠ R in atTop, G R ∈ ω.connectingCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0)
        (concatHomotopy H₁ H₂ R) K x₀ x₁) ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z - (R, 0))) u atTop ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z + (R, 0))) v atTop := by
  obtain ⟨r, -, ξ, hξ0, hξ⟩ :=
    exists_tendsto_zero_eventually_forall_mem_connectingCylinderSet_concatHomotopy_iff hcyl₁ hcyl₂
      hH₁ hH₂ hH₁per hH₂per hJ₁ hJ₂ hJ₁per hJ₂per hLm hL hLp hx₀ hnd₀ hx hnd hx₁ hnd₁ hK₀
      hu hv hq hqt hK hK₀K hJ₁K hJ₂K hbu hbv
  exact ⟨fun R z ↦ preglue x u v R z + continuousValue q (ξ R) z,
    hξ.mono fun R hR ↦ (hR.2 _ hR.1).2 rfl,
    tendstoLocallyUniformly_preglue_add_continuousValue_sub hξ0,
    tendstoLocallyUniformly_preglue_add_continuousValue_add hξ0⟩

end Glue

end TauCeti.SymplecticForm
