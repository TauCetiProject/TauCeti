/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
public import TauCeti.LinearAlgebra.BilinearForm.NegativeIndex
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Index
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger.Rayleigh

/-!
# The compact form pair of a Schrödinger operator on a closed manifold

Let `M` be a closed manifold with a `C¹` Riemannian metric and `V ∈ L^∞(M)` a real potential. The
inclusion `H¹(M) → L²(M)` and the form `D(w, v) + ∫ V w v dV`, where `D` is the Dirichlet form,
are a compact form pair (`TauCeti.Manifold.SobolevH1.schrodingerFormPair`): the inclusion is
injective, compact and of dense range, and the form plus `c ⟪·, ·⟫_{L²}` is coercive for
`c > ‖V‖_∞`. So the variational spectral theory of compact form pairs applies to the Schrödinger
operator `Δ⁺ + V`, `Δ⁺ = -div grad`. In particular, since `L²(M)` is infinite dimensional when `M`
is nonempty of positive dimension (`TauCeti.not_finiteDimensional_Lp_riemannianVolume`), it
has a Hilbert basis of weak eigenfunctions ordered by their eigenvalues
(`TauCeti.CompactFormPair.exists_ordered_eigenbasis`).

In a Hilbert basis of `L²(M)` formed by weak eigenfunctions, the eigenvalues are given by the
min–max formula over subspaces of `H¹(M)`, with attainment
(`TauCeti.Manifold.SobolevH1.isLeast_isGreatest_rayleigh_dirichletForm_add_potentialForm`), and the
largest dimension of a subspace of `H¹(M)` on which the form is negative definite is the number of
negative eigenvalues
(`TauCeti.Manifold.SobolevH1.negativeIndex_dirichletForm_add_potentialForm_eq_encard`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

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

/-- **The min–max formula on `H¹(M)`.** Let `w k ∈ H¹(M)`, `k : ℕ`, be weak eigenfunctions of
`Δ⁺ + V`, `V ∈ L^∞(M)`, with nondecreasing eigenvalues `μ k`, whose images form a Hilbert basis of
`L²(M)`. Then `μ n` is the least, over the `(n + 1)`-dimensional subspaces `W` of `H¹(M)`, of the
maximum over nonzero `v ∈ W` of the Rayleigh quotient `(D(v, v) + ∫ V v²) / ‖v‖²_{L²}`. -/
theorem isLeast_isGreatest_rayleigh_dirichletForm_add_potentialForm
    {V : Lp ℝ ∞ (riemannianVolume I M)} (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M)))
    {w : ℕ → SobolevH1 I M} {μ : ℕ → ℝ} (hb : ∀ k, toLp (w k) = b k)
    (hw : ∀ k, w k ∈ (schrodingerFormPair V).formEigenspace (μ k)) (hmono : Monotone μ) (n : ℕ) :
    IsLeast {C | ∃ W : Submodule ℝ (SobolevH1 I M), finrank ℝ W = n + 1 ∧
      IsGreatest ((fun v ↦ (dirichletForm v v + potentialForm V v v) / ‖toLp v‖ ^ 2) ''
        {v | v ∈ W ∧ v ≠ 0}) C} (μ n) := by
  simpa only [schrodingerFormPair_energy, schrodingerFormPair_inclusion, LinearMap.id_apply] using
    CompactFormPair.isLeast_isGreatest_rayleigh (P := schrodingerFormPair V) LinearMap.id
      Function.injective_id b
      (fun k ↦ by rw [LinearMap.id_apply, schrodingerFormPair_inclusion, hb]) hmono hw n

/-- **The index theorem on `H¹(M)`.** If the images in `L²(M)` of weak eigenfunctions
`w i ∈ H¹(M)` of `Δ⁺ + V`, `V ∈ L^∞(M)`, form a Hilbert basis, then the largest dimension of a
subspace of `H¹(M)` on which `D(v, v) + ∫ V v²` is negative definite is the number of negative
eigenvalues `μ i`. -/
theorem negativeIndex_dirichletForm_add_potentialForm_eq_encard {ι : Type*}
    {V : Lp ℝ ∞ (riemannianVolume I M)} (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M)))
    {w : ι → SobolevH1 I M} {μ : ι → ℝ} (hb : ∀ i, toLp (w i) = b i)
    (hw : ∀ i, w i ∈ (schrodingerFormPair V).formEigenspace (μ i)) :
    LinearMap.BilinForm.negativeIndex
      (dirichletForm + potentialForm V : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ).toLinearMap₁₂ =
        {i | μ i < 0}.encard :=
  (schrodingerFormPair V).negativeIndex_eq_encard LinearMap.id
    (fun _ _ ↦ (schrodingerFormPair_form_apply _ _ _).symm) b
    (fun i ↦ by rw [LinearMap.id_apply, schrodingerFormPair_inclusion, hb]) hw

end SobolevH1

end TauCeti.Manifold
