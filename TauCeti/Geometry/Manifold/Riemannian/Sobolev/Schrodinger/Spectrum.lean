/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
import TauCeti.Geometry.Manifold.Infinite
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger.Rayleigh
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.InfiniteDimensional

/-!
# The compact form pair of a Schrödinger operator on a closed manifold

Let `M` be a closed manifold with a `C¹` Riemannian metric and `V ∈ L^∞(M)` a real potential. The
inclusion `H¹(M) → L²(M)` and the form `D(w, v) + ∫ V w v dV`, where `D` is the Dirichlet form,
are a compact form pair (`TauCeti.Manifold.SobolevH1.schrodingerFormPair`): the inclusion is
injective, compact and of dense range, and the form plus `c ⟪·, ·⟫_{L²}` is coercive for
`c > ‖V‖_∞`. So the variational spectral theory of compact form pairs applies to the Schrödinger
operator `Δ⁺ + V`, `Δ⁺ = -div grad`. In particular, since `L²(M)` is infinite dimensional when `M`
is nonempty of positive dimension (`TauCeti.Manifold.not_finiteDimensional_Lp_riemannianVolume`), it
has a Hilbert basis of weak eigenfunctions ordered by their eigenvalues
(`TauCeti.CompactFormPair.exists_ordered_eigenbasis`), and these are given by the min–max formula
(`TauCeti.CompactFormPair.eigenvalue_eq_rayleighMinMax`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The `Lᵖ` spaces of the Riemannian volume of a nonempty compact manifold of positive dimension
are infinite dimensional. -/
theorem not_finiteDimensional_Lp_riemannianVolume [IsManifold I 1 M] [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [Nonempty M] [Nontrivial E]
    (p : ℝ≥0∞) : ¬ FiniteDimensional ℝ (Lp ℝ p (riemannianVolume I M)) :=
  have := I.infinite_of_nontrivial (M := M)
  not_finiteDimensional_Lp_of_infinite ℝ _ p

namespace SobolevH1

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **compact form pair of the Schrödinger operator** `Δ⁺ + V` on a closed manifold with a `C¹`
metric, for a potential `V ∈ L^∞(M)`: the inclusion `H¹(M) → L²(M)` and the form
`D(w, v) + ∫ V w v dV`. -/
def schrodingerFormPair (V : Lp ℝ ∞ (riemannianVolume I M)) :
    CompactFormPair ℝ (SobolevH1 I M) (Lp ℝ 2 (riemannianVolume I M)) where
  inclusion := toLp
  injective := toLp_injective
  denseRange := denseRange_toLp
  isCompactOperator := isCompactOperator_toLp
  form := dirichletForm + potentialForm V
  hermitian w v := by
    simp only [add_apply, dirichletForm_comm w v, potentialForm_comm V w v, star_trivial]
  exists_shifted_coercive := by
    obtain ⟨c, hc, h⟩ :=
      isCoercive_shiftedForm_dirichletForm_add_potentialForm V (lt_add_one ‖V‖)
    refine ⟨c, hc, ‖V‖ + 1, fun w ↦ ?_⟩
    have := h w
    rw [ContinuousLinearMap.shiftedForm_apply, real_inner_self_eq_norm_sq] at this
    simpa [sq, mul_assoc] using this

@[simp]
theorem schrodingerFormPair_inclusion (V : Lp ℝ ∞ (riemannianVolume I M)) :
    (schrodingerFormPair V).inclusion = toLp :=
  (rfl)

@[simp]
theorem schrodingerFormPair_form_apply (V : Lp ℝ ∞ (riemannianVolume I M))
    (w v : SobolevH1 I M) :
    (schrodingerFormPair V).form w v = dirichletForm w v + potentialForm V w v :=
  (rfl)

@[simp]
theorem schrodingerFormPair_energy (V : Lp ℝ ∞ (riemannianVolume I M)) (w : SobolevH1 I M) :
    (schrodingerFormPair V).energy w = dirichletForm w w + potentialForm V w w := by
  simp [CompactFormPair.energy_def]

/-- The variational eigenspace of the Schrödinger form pair consists of the weak solutions
`w ∈ H¹(M)` of `Δ⁺ w + V w = μ w`. -/
theorem mem_formEigenspace_schrodingerFormPair_iff {V : Lp ℝ ∞ (riemannianVolume I M)} {μ : ℝ}
    {w : SobolevH1 I M} :
    w ∈ (schrodingerFormPair V).formEigenspace μ ↔
      ∀ v, dirichletForm w v + potentialForm V w v = μ * ⟪toLp w, toLp v⟫_ℝ := by
  simp [CompactFormPair.mem_formEigenspace]

end SobolevH1

end TauCeti.Manifold
