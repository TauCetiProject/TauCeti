/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.MatrixFunction.HolomorphicCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.Block.Spectrum

/-!
# The Fréchet derivative of a holomorphic matrix function

For a complex matrix `A` and a function `f` holomorphic near its spectrum, the derivative of
`A ↦ f(A)` in direction `H` is the upper right block of `f` on the block matrix with diagonal
blocks `A`, upper right block `H` and lower left block zero.

A single contour cycle works for all nearby matrices. On its compact trace the resolvent
is the inverse of the continuous function `z ↦ z I - A`. Differentiate inversion in the
Banach algebra of continuous functions, then apply the bounded linear operation of integration
against `f`. This gives the integral of `f(z) R(z) H R(z)`, where `R(z) = (z I - A)⁻¹`.
The same product occurs in the resolvent of the block matrix.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 3.8.
-/

public section

open Complex Filter Set TauCeti TauCeti.Contour
open scoped Real Topology Matrix.Norms.L2Operator

namespace Matrix

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Γ : Cycle}

/-- Integration against a continuous weight is bounded for the uniform norm on the trace. -/
private theorem exists_weightedIntegral [CompactSpace (Cycle.trace Γ)] {f : ℂ → ℂ}
    (hf : ContinuousOn f (Cycle.trace Γ)) :
    ∃ T : C(Cycle.trace Γ, E) →L[ℂ] E, ∀ (g : ℂ → E) (G : C(Cycle.trace Γ, E)),
      (∀ z : Cycle.trace Γ, G z = g z) → T G = Cycle.integral (fun z => f z • g z) Γ := by
  classical
  let ext (G : C(Cycle.trace Γ, E)) (z : ℂ) :=
    if hz : z ∈ Cycle.trace Γ then G ⟨z, hz⟩ else 0
  have he (G : C(Cycle.trace Γ, E)) (z : ℂ) (hz : z ∈ Cycle.trace Γ) :
      ext G z = G ⟨z, hz⟩ := dite_eq_left hz
  have hc (G : C(Cycle.trace Γ, E)) : ContinuousOn (fun z => f z • ext G z) (Cycle.trace Γ) := by
    apply hf.smul
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr (fun z => (he G z z.property).symm)
  let T : C(Cycle.trace Γ, E) →ₗ[ℂ] E :=
    { toFun := fun G => Cycle.integral (fun z => f z • ext G z) Γ
      map_add' := by
        intro G H
        rw [← Cycle.integral_add (hc G) (hc H)]
        exact Cycle.integral_congr fun z hz => by simp only [he _ z hz, _root_.add_apply,
          smul_add]
      map_smul' := by
        intro c G
        rw [RingHom.id_apply, ← Cycle.integral_smul]
        exact Cycle.integral_congr fun z hz => by
          simp only [he _ z hz, _root_.smul_apply, smul_comm (f z) c] }
  obtain ⟨K, hK⟩ := (Cycle.isCompact_trace Γ).exists_bound_of_continuousOn hf
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ (g : ℂ → E) (M : ℝ), (∀ z ∈ Cycle.trace Γ, ‖g z‖ ≤ M) →
      ‖Cycle.integral g Γ‖ ≤ B * M :=
    ⟨_, fun _ _ h => Cycle.norm_integral_le_of_norm_le_const h⟩
  have hb (G : C(Cycle.trace Γ, E)) : ‖T G‖ ≤ B * K * ‖G‖ := by
    rw [mul_assoc]
    refine hB (fun z => f z • ext G z) _ fun z hz => ?_
    rw [he G z hz, norm_smul]
    exact mul_le_mul (hK z hz) (G.norm_coe_le_norm _) (norm_nonneg _)
      ((norm_nonneg _).trans (hK z hz))
  refine ⟨T.mkContinuous _ hb, fun g G hg => ?_⟩
  exact Cycle.integral_congr (f := fun z => f z • ext G z) fun z hz =>
    congrArg (f z • ·) ((he G z hz).trans (hg ⟨z, hz⟩))

end Integration

/-- Differentiate the whole resolvent on a compact trace at once. -/
private theorem exists_hasFDerivAt_integral_smul_resolvent {E : Type*} [NormedRing E]
    [NormedAlgebra ℂ E] [CompleteSpace E] {a : E} {Γ : Cycle} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Cycle.trace Γ)) (ha : Γ.IsIn (resolventSet ℂ a)) :
    ∃ L : E →L[ℂ] E,
      HasFDerivAt (fun b => Cycle.integral (fun z => f z • resolvent b z) Γ) L a ∧
      ∀ x, L x = Cycle.integral (fun z => f z • (resolvent a z * x * resolvent a z)) Γ := by
  let := isCompact_iff_compactSpace.mp (Cycle.isCompact_trace Γ)
  obtain ⟨T, hT⟩ := exists_weightedIntegral (E := E) hf
  let P : C(Cycle.trace Γ, E) := ⟨fun z => algebraMap ℂ E z, by fun_prop⟩
  let K : E →L[ℂ] C(Cycle.trace Γ, E) := ContinuousLinearMap.const ℂ _
  let Q (b : E) := P - K b
  have hu (b : E) (h : Cycle.trace Γ ⊆ resolventSet ℂ b) : IsUnit (Q b) :=
    (Q b).isUnit_iff_forall_isUnit.mpr fun z => h z.property
  have he (b : E) (h : IsUnit (Q b)) (z : Cycle.trace Γ) :
      Ring.inverse (Q b) z = resolvent b (z : ℂ) :=
    h.map_ringInverse (show C(Cycle.trace Γ, E) →* E from
      { toFun := fun g => g z, map_one' := rfl, map_mul' := fun _ _ => rfl })
  have h := hu a (Cycle.isIn_iff.mp ha)
  have hi := hasFDerivAt_ringInverse (𝕜 := ℂ) h.unit
  have hq : HasFDerivAt Q (-K) a := K.hasFDerivAt.const_sub P
  have hd := T.hasFDerivAt.comp a (hi.comp a hq)
  refine ⟨_, hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(Cycle.isCompact_trace Γ).eventually_subset_resolventSet
      (Cycle.isIn_iff.mp ha)] with b hb
    exact (hT (resolvent b) _ (he b (hu b hb))).symm
  · intro x
    apply hT (fun z => resolvent a z * x * resolvent a z)
    intro z
    change (-((↑h.unit⁻¹ : C(Cycle.trace Γ, E)) * (-K x) * ↑h.unit⁻¹)) z = _
    rw [mul_neg, neg_mul, neg_neg, ← Ring.inverse_unit, IsUnit.unit_spec, _root_.mul_apply,
      _root_.mul_apply, he a h]
    rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The upper right corner of the block resolvent inserts the direction between the two
copies of the resolvent. -/
private theorem resolvent_block (A H : Matrix n n ℂ) {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    resolvent (fromBlocks A H 0 A) z =
      fromBlocks (resolvent A z) (resolvent A z * H * resolvent A z) 0 (resolvent A z) := by
  have h : z ∈ resolventSet ℂ (fromBlocks A H 0 A) := by
    apply spectrum.notMem_iff.mp
    rw [spectrum_fromBlocks_zero₂₁, union_self]
    exact spectrum.notMem_iff.mpr hz
  have he : algebraMap ℂ _ z - fromBlocks A H 0 A =
      fromBlocks (algebraMap ℂ _ z - A) (-H) 0 (algebraMap ℂ _ z - A) := by
    simp only [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, smul_zero,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, zero_add, add_zero]
  have hr := (spectrum.resolvent_eq_iff_mul_left_eq_one hz).mp (rfl : resolvent A z = _)
  rw [spectrum.resolvent_eq_iff_mul_left_eq_one h, he, fromBlocks_multiply]
  simp only [← Matrix.mul_assoc, hr, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, add_neg_cancel, fromBlocks_one]

/-- A single cycle in the holomorphy domain surrounds the spectra of all nearby matrices. -/
private theorem exists_cycle_eventually_surrounding_spectrum (A : Matrix n n ℂ) {D : Set ℂ}
    (hD : IsOpen D) (hA : spectrum ℂ A ⊆ D) :
    ∃ Γ : Cycle, Γ.IsNullHomologous D ∧ ∀ᶠ B in 𝓝 A, Γ.IsIn (D \ spectrum ℂ B) ∧
      ∀ z ∈ spectrum ℂ B, Cycle.windingNumber z Γ = 1 := by
  obtain ⟨V, _, Γ, hv, hav, -, hsd, hd, hΓ, hn, hw, -⟩ :=
    (spectrum.isCompact (𝕜 := ℂ) A).exists_open_segments_cycle_windingNumber_eq_one.{0} hD hA
  refine ⟨Γ, hn, ?_⟩
  have hdis : Disjoint Vᶜ (spectrum ℂ A) :=
    Set.disjoint_left.mpr fun _ hx hy => hx (hav hy)
  filter_upwards [spectrum.eventually_disjoint_of_isClosed hv.isClosed_compl hdis] with B hB
  have hb : spectrum ℂ B ⊆ V := fun _ hz => by_contra fun h => Set.disjoint_left.mp hB h hz
  exact ⟨hΓ.mono fun _ hz => ⟨hsd hz, fun h => Set.disjoint_left.mp hd hz (hb h)⟩,
    fun z hz => hw z (hb hz)⟩

/-- On the cycle surrounding all nearby spectra, the derivative is given by the integral
of the resolvent with the direction inserted. -/
theorem exists_hasFDerivAt_matrixFunction_integral (A : Matrix n n ℂ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hA : spectrum ℂ A ⊆ D) :
    ∃ (Γ : Cycle) (L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ), Γ.IsIn (D \ spectrum ℂ A) ∧
      Γ.IsNullHomologous D ∧ (∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = 1) ∧
      HasFDerivAt (matrixFunction f) L A ∧ ∀ H,
        L H = (2 * π * I)⁻¹ •
          Cycle.integral (fun z => f z • (resolvent A z * H * resolvent A z)) Γ := by
  obtain ⟨Γ, hn, hΓ⟩ := exists_cycle_eventually_surrounding_spectrum A hD hA
  obtain ⟨hi, hw⟩ := hΓ.self_of_nhds
  have hc := hf.continuousOn.mono ((Cycle.isIn_iff.mp hi).trans sdiff_subset)
  obtain ⟨L, hd, he⟩ := exists_hasFDerivAt_integral_smul_resolvent hc
    (a := A) (hi.mono fun _ hz => spectrum.notMem_iff.mp hz.2)
  refine ⟨Γ, _, hi, hn, hw, (hd.const_smul ((2 * π * I)⁻¹)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hΓ] with B hb
    exact matrixFunction_eq_integral B hD hf Γ hb.1 hn hb.2
  · intro H
    rw [_root_.smul_apply, he]

/-- Evaluation commutes with integration along a contour cycle. -/
private theorem integral_entry {Γ : Cycle} {g : ℂ → Matrix n n ℂ}
    (hg : ContinuousOn g (Cycle.trace Γ)) (i j : n) :
    Cycle.integral g Γ i j = Cycle.integral (fun z => g z i j) Γ :=
  (Cycle.integral_comp_comm (fun _ h => Cycle.intervalIntegrable_of_mem_support hg h)
    (entryLinearMap ℂ ℂ i j).toContinuousLinearMap).symm

/-- Integrating an upper triangular block matrix amounts to integrating its blocks. -/
private theorem integral_block {Γ : Cycle} {g h : ℂ → Matrix n n ℂ}
    (hg : ContinuousOn g (Cycle.trace Γ)) (hh : ContinuousOn h (Cycle.trace Γ)) :
    Cycle.integral (fun z => fromBlocks (g z) (h z) 0 (g z)) Γ =
      fromBlocks (Cycle.integral g Γ) (Cycle.integral h Γ) 0 (Cycle.integral g Γ) := by
  have hb : ContinuousOn (fun z => fromBlocks (g z) (h z) 0 (g z)) (Cycle.trace Γ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hg' := continuousOn_iff_continuous_domRestrict.mp hg
    have hh' := continuousOn_iff_continuous_domRestrict.mp hh
    apply continuous_matrix
    rintro (i | i) (j | j)
    · exact hg'.matrix_elem i j
    · exact hh'.matrix_elem i j
    · exact continuous_const
    · exact hg'.matrix_elem i j
  have hzero : Cycle.integral (fun _ => (0 : ℂ)) Γ = 0 := by
    simpa using Cycle.integral_smul (0 : ℂ) (fun _ : ℂ => (1 : ℂ)) Γ
  ext (i | i) (j | j) <;>
    simp only [integral_entry hb, integral_entry hg, integral_entry hh, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, hzero]

/-- **Fréchet derivative of a holomorphic matrix function.** No diagonalizability
assumption is needed. The upper right block gives the derivative in direction `H`. -/
theorem exists_hasFDerivAt_matrixFunction (A : Matrix n n ℂ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hA : spectrum ℂ A ⊆ D) :
    ∃ L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ, HasFDerivAt (matrixFunction f) L A ∧
      ∀ H, matrixFunction f (fromBlocks A H 0 A) =
        fromBlocks (matrixFunction f A) (L H) 0 (matrixFunction f A) := by
  obtain ⟨Γ, L, hi, hn, hw, hd, he⟩ := exists_hasFDerivAt_matrixFunction_integral A hD hf hA
  refine ⟨L, hd, fun H => ?_⟩
  have hs : spectrum ℂ (fromBlocks A H 0 A) = spectrum ℂ A := by
    rw [spectrum_fromBlocks_zero₂₁, union_self]
  have ha : Γ.IsIn (resolventSet ℂ A) := hi.mono fun _ hz => spectrum.notMem_iff.mp hz.2
  have hR := Cycle.continuousOn_resolvent ha
  have hc := hf.continuousOn.mono ((Cycle.isIn_iff.mp hi).trans sdiff_subset)
  have hH : ContinuousOn (fun _ => H) (Cycle.trace Γ) := continuousOn_const
  have hg : ContinuousOn (fun z => f z • resolvent A z) (Cycle.trace Γ) := hc.smul hR
  have hh : ContinuousOn (fun z => f z • (resolvent A z * H * resolvent A z)) (Cycle.trace Γ) :=
    hc.smul ((hR.mul hH).mul hR)
  rw [matrixFunction_eq_integral (fromBlocks A H 0 A) hD hf Γ (by rwa [hs]) hn (by rwa [hs]),
    matrixFunction_eq_integral A hD hf Γ hi hn hw, he H]
  have heq : Cycle.integral (fun z => f z • resolvent (fromBlocks A H 0 A) z) Γ =
      fromBlocks (Cycle.integral (fun z => f z • resolvent A z) Γ)
        (Cycle.integral (fun z => f z • (resolvent A z * H * resolvent A z)) Γ) 0
        (Cycle.integral (fun z => f z • resolvent A z) Γ) := by
    rw [← integral_block hg hh]
    apply Cycle.integral_congr
    intro z hz
    simp only [resolvent_block A H (Cycle.isIn_iff.mp ha hz), fromBlocks_smul, smul_zero]
  rw [heq, fromBlocks_smul, smul_zero]

end Matrix
