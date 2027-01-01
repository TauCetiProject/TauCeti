/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Amenable.Diagonal
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.Analysis.Normed.Module.RademacherSum.Signs

/-!
# Amenability of `c₀(S)`

Let `S` be an arbitrary index set, given the discrete topology, and let `𝕜` be `ℝ` or `ℂ` (more
generally, a proper nontrivially normed field whose norm is multiplicative under integer scalar
multiplication, `‖n • x‖ = |n| * ‖x‖`). The Banach algebra `c₀(S) = C₀(S, 𝕜)` of families tending
to zero along the cofinite filter, with the supremum norm and the pointwise product, is amenable:
it has an approximate diagonal bounded by `1`.

The proof exhibits a bounded approximate diagonal. For a finite set `F ⊆ S` let `δₛ` be the unit
vector `single s 1` and

`m_F = ∑ s ∈ F, δₛ ⊗ δₛ ∈ c₀(S) ⊗̂π c₀(S)`.

* Since `a * δₛ = a s • δₛ = δₛ * a`, every `a` commutes exactly with `m_F` for the outer
  actions: `a · m_F = m_F · a`.
* The product `Δ m_F = ∑ s ∈ F, δₛ` is the indicator of `F`, so `a * Δ m_F` is the coordinate
  projection of `a` onto `F`, which tends to `a` as `F` increases because `a` vanishes at
  infinity.
* Over `ℝ` or `ℂ`, or any normed field with `NormSMulClass ℤ 𝕜`, the projective norm of `m_F` is
  at most `1`. This is the only estimate, and it is where the projective norm enters. Averaging
  over all sign vectors `ε : F → {±1}`, orthogonality of the signs gives `m_F = 𝔼_ε x_ε ⊗ x_ε` with
  `x_ε = ∑ s ∈ F, ε s • δₛ`, and each `x_ε` has supremum norm at most `1`, so each `x_ε ⊗ x_ε` has
  projective norm at most `1`. When `F` is nonempty the norm is exactly `1`, since the
  multiplication map is a contraction for the projective norm and sends `m_F` to the indicator
  of `F`, of norm `1`.

Hence the tensors `m_F`, along the directed set of finite subsets of `S`, form an approximate
diagonal bounded by `1`, and Johnson's criterion makes `c₀(S)` amenable. No countability of `S` is
needed. The first two points hold over any complete nontrivially normed field, so the approximate
diagonal is stated in that generality; only the norm bound uses `‖n • x‖ = |n| * ‖x‖` for integers
`n`, and only Johnson's criterion uses that `𝕜` is proper.

## Main results

* `ZeroAtInftyContinuousMap.norm_sum_single_tmul_single_le_one` and
  `ZeroAtInftyContinuousMap.norm_sum_single_tmul_single_eq_one`: `‖m_F‖ ≤ 1`, with equality for
  nonempty `F`.
* `ZeroAtInftyContinuousMap.isApproximateDiagonal_sum_single_tmul_single`: the tensors `m_F` form
  an approximate diagonal of `c₀(S)` along the finite subsets of `S`.
* `ZeroAtInftyContinuousMap.isAmenable`: `c₀(S)` is amenable.

## References

* B. E. Johnson, *Cohomology in Banach algebras*, Mem. Amer. Math. Soc. 127 (1972).
* V. Runde, *Lectures on Amenability*, Lecture Notes in Math. 1774, Springer, 2002, Chapter 2.
-/

public section

open Filter Topology
open scoped TensorProduct ZeroAtInfty

namespace ZeroAtInftyContinuousMap

open TauCeti CompletedProjectiveTensor

section ApproximateDiagonal

variable (𝕜 : Type*) {S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [TopologicalSpace S] [DiscreteTopology S] [DecidableEq S]

/-- **The approximate diagonal of `c₀(S)`.** Along the directed set of finite subsets `F` of `S`,
the diagonal tensors `m_F = ∑ s ∈ F, δₛ ⊗ δₛ` form an approximate diagonal of `c₀(S)`: for every
`a`, the commutator `a · m_F - m_F · a` tends to `0` and `a * Δ m_F` tends to `a`. The uniform
bound `‖m_F‖ ≤ 1` is the separate theorem
`ZeroAtInftyContinuousMap.norm_sum_single_tmul_single_le_one`. -/
theorem isApproximateDiagonal_sum_single_tmul_single :
    IsApproximateDiagonal 𝕜 (atTop.map fun F : Finset S ↦ ∑ s ∈ F,
      ((⟨single s (1 : 𝕜) ⊗ₜ single s (1 : 𝕜)⟩ : ProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜)) :
        CompletedProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜))) where
  tendsto_mulLeft_sub_mulRight a := by
    -- `a * δₛ = a s • δₛ = δₛ * a`, so the commutator vanishes identically.
    refine tendsto_map'_iff.2 (tendsto_const_nhds.congr fun F ↦ ?_)
    simp only [Function.comp_apply, map_sum, mulLeft_apply_coe_tmul, mulRight_apply_coe_tmul,
      ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
    rw [← single_mul_right, ← single_mul_left, mul_one, one_mul, ← smul_single_one s (a s),
      TensorProduct.smul_tmul, sub_self]
  tendsto_mul_mul' a := by
    -- `a * Δ m_F` is the coordinate projection of `a` onto `F`.
    refine tendsto_map'_iff.2 (Tendsto.congr (fun F ↦ ?_) (hasSum_single a))
    simp only [Function.comp_apply, map_sum, mul'_coe_tmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← single_mul, ← single_mul_right, mul_one, mul_one]

end ApproximateDiagonal

section NormBound

variable (𝕜 : Type*) {S : Type*} [NontriviallyNormedField 𝕜] [NormSMulClass ℤ 𝕜]
  [TopologicalSpace S] [DiscreteTopology S] [DecidableEq S]

/-- The diagonal tensor `m_F = ∑ s ∈ F, δₛ ⊗ δₛ` of `c₀(S) ⊗̂π c₀(S)`, built from the unit vectors
`δₛ = single s 1`, has projective norm at most `1`. -/
theorem norm_sum_single_tmul_single_le_one (F : Finset S) :
    ‖∑ s ∈ F, ((⟨single s (1 : 𝕜) ⊗ₜ single s (1 : 𝕜)⟩ :
      ProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜)) : CompletedProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜))‖ ≤
      1 := by
  have := charZero_of_normSMulClass_int 𝕜
  let B : C₀(S, 𝕜) →ₗ[𝕜] C₀(S, 𝕜) →ₗ[𝕜] CompletedProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜) :=
    ContinuousLinearMap.toLinearMap₁₂ tmulL
  let x : F → C₀(S, 𝕜) := fun s ↦ single (s : S) 1
  -- Orthogonality of the signs: `m_F` is the average of `x_ε ⊗ x_ε` over the sign vectors `ε`.
  have hm : ∑ s ∈ F, ((⟨single s (1 : 𝕜) ⊗ₜ single s (1 : 𝕜)⟩ :
      ProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜)) : CompletedProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜)) =
      (Fintype.card (F → ℤˣ) : 𝕜)⁻¹ •
        ∑ ε : F → ℤˣ, B (∑ j, ε j • x j) (∑ k, ε k • x k) := by
    rw [← sum_bilinear_rademacherCoeff, rademacherCoeff_sum_units_smul,
      ← Finset.sum_coe_sort F]
    simp [B, x]
  have hcard : (0 : ℝ) < Fintype.card (F → ℤˣ) := by exact_mod_cast Fintype.card_pos
  rw [hm, norm_smul, norm_inv, norm_natCast, inv_mul_le_iff₀ hcard, mul_one]
  refine (norm_sum_le _ _).trans ?_
  -- Each signed sum `x_ε` has norm at most `1`, hence so does `x_ε ⊗ x_ε`.
  refine (Finset.sum_le_card_nsmul _ _ 1 fun ε _ ↦ ?_).trans_eq (by simp)
  have hx := norm_sum_units_smul_single_le_one (R := 𝕜) F ε
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, tmulL_apply, B, x]
  exact (norm_coe_tmul_le _ _).trans ((mul_le_mul hx hx (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1))

/-- For a nonempty finite set `F`, the diagonal tensor `m_F = ∑ s ∈ F, δₛ ⊗ δₛ` of
`c₀(S) ⊗̂π c₀(S)` has projective norm exactly `1`: the multiplication map, a contraction for the
projective norm, sends it to the indicator of `F`, which has norm `1`. -/
theorem norm_sum_single_tmul_single_eq_one {F : Finset S} (hF : F.Nonempty) :
    ‖∑ s ∈ F, ((⟨single s (1 : 𝕜) ⊗ₜ single s (1 : 𝕜)⟩ :
      ProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜)) : CompletedProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜))‖ =
      1 := by
  refine le_antisymm (norm_sum_single_tmul_single_le_one 𝕜 F) ?_
  obtain ⟨s, hs⟩ := hF
  -- Work in the uncompleted projective tensor product, where the product map is available
  -- without assuming `𝕜` complete.
  have hsum := map_sum (UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜)
    (E := ProjectiveTensor 𝕜 C₀(S, 𝕜) C₀(S, 𝕜)))
    (fun s ↦ ⟨single s (1 : 𝕜) ⊗ₜ single s (1 : 𝕜)⟩) F
  rw [UniformSpace.Completion.coe_toComplₗᵢ] at hsum
  rw [← hsum, UniformSpace.Completion.norm_coe]
  let L := ProjectiveTensor.liftIsometry 𝕜 C₀(S, 𝕜) C₀(S, 𝕜) C₀(S, 𝕜)
    (ContinuousLinearMap.mul 𝕜 C₀(S, 𝕜))
  have hL : ‖L‖ ≤ 1 := by
    simpa only [L, LinearIsometryEquiv.norm_map] using ContinuousLinearMap.opNorm_mul_le 𝕜 _
  refine le_of_eq_of_le ?_ ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL))
  simp only [L, map_sum, ProjectiveTensor.liftIsometry_apply_tmul, ContinuousLinearMap.mul_apply',
    ← single_mul, mul_one]
  rw [← coe_nnNorm, nnnorm_sum_single]
  simp only [nnNorm_one]
  exact_mod_cast (Finset.sup_const ⟨s, hs⟩ (1 : NNReal)).symm

omit [DecidableEq S] in
/-- **`c₀(S)` is amenable.** For every index set `S` with the discrete topology, the Banach algebra
`C₀(S, 𝕜)` over `ℝ` or `ℂ` (more generally, over a proper nontrivially normed field with
`‖n • x‖ = |n| * ‖x‖` for integers `n`) is amenable. -/
theorem isAmenable [ProperSpace 𝕜] : IsAmenable 𝕜 C₀(S, 𝕜) := by
  classical
  exact (isApproximateDiagonal_sum_single_tmul_single 𝕜).isAmenable (C := 1) <|
      eventually_map.2 <| Eventually.of_forall (norm_sum_single_tmul_single_le_one 𝕜)

end NormBound

end ZeroAtInftyContinuousMap
