/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Manifold
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Topology
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# The proper action of `Sp_{2g}(ℝ)` on the Siegel upper half space

The real symplectic group `Sp_{2g}(ℝ)` acts properly on the Siegel upper half space `H_g`, and
hence every discrete subgroup of `Sp_{2g}(ℝ)` acts properly discontinuously on `H_g`. This is the
genus-`g` analogue of Mathlib's `UpperHalfPlane.instProperSMul` and
`UpperHalfPlane.instProperlyDiscontinuousSL2RSubgroup`.

The proof follows Mathlib's genus-one argument. Since the action is transitive, it suffices that
the orbit map `γ ↦ γ · i·1` is proper (`MulAction.properSMul_of_proper_orbitMap`). For
`γ = [[A, B], [C, D]]` the imaginary part of `γ · i·1` is `((C i + D)(C i + D)ᴴ)⁻¹`, and the
symplectic relation `C Dᵀ = D Cᵀ` makes this

```text
Im(γ · i·1)⁻¹ = C Cᵀ + D Dᵀ
```

(`TauCeti.SiegelUpperHalfSpace.inv_map_im_smul_basePoint`). The diagonal of the right-hand side
bounds every entry of `C` and `D`, and on a compact set of `H_g` the trace of `Im(Ω)⁻¹` is
bounded; so the `γ` with `γ · i·1` in a compact set have bounded `C` and `D`. Applying this to
`J γ = [[-C, -D], [A, B]]`, which carries `i·1` into the image of the compact set under
`Ω ↦ -Ω⁻¹`, bounds `A` and `B`. Since `Sp_{2g}(ℝ)` is closed in the matrices, a closed set of
symplectic matrices with bounded entries is compact.

## Main results

* `TauCeti.SiegelUpperHalfSpace.inv_map_im_smul_basePoint`: `Im(γ · i·1)⁻¹ = C Cᵀ + D Dᵀ`.
* `TauCeti.SiegelUpperHalfSpace.isProperMap_smul_basePoint`: the orbit map `γ ↦ γ · i·1` of
  `Sp_{2g}(ℝ)` is proper.
* The instance `ProperSMul (TauCeti.GLSymplectic (Fin g) ℝ) (TauCeti.SiegelUpperHalfSpace g)`.
* The instance `ProperlyDiscontinuousSMul Γ (TauCeti.SiegelUpperHalfSpace g)` for every discrete
  subgroup `Γ` of `Sp_{2g}(ℝ)`. Conversely a subgroup acting properly discontinuously is discrete
  (`Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`).

The action of `GSp⁺_{2g}(ℝ)` is not proper: the positive scalars act trivially
(`TauCeti.SiegelUpperHalfSpace.smul_eq_self_of_coe_eq_smul_one`), so every stabilizer is
noncompact.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular
  Forms* (2008), §2.
* H. Klingen, *Introductory lectures on Siegel modular forms* (1990), Chapter I, §2.
* The genus-one argument is Mathlib's `UpperHalfPlane.isProperMap_smul_I`, in
  `Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction` (David Loeffler).
-/

public section

open Matrix Complex

namespace TauCeti

namespace SiegelUpperHalfSpace

variable {g : ℕ}

/-! ### The imaginary part of `γ · i·1` -/

/-- For complex matrices with `C Dᵀ = D Cᵀ`, `(C i + D)(-Cᵀ i + Dᵀ) = C Cᵀ + D Dᵀ`. -/
private theorem I_smul_add_mul_neg_I_smul_add {n : Type*} [Fintype n] {C D : Matrix n n ℂ}
    (h : C * Dᵀ = D * Cᵀ) : (I • C + D) * (-I • Cᵀ + Dᵀ) = C * Cᵀ + D * Dᵀ := by
  calc (I • C + D) * (-I • Cᵀ + Dᵀ) =
        (I * -I) • (C * Cᵀ) + I • (C * Dᵀ) + (-I) • (D * Cᵀ) + D * Dᵀ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          smul_smul]
        module
    _ = C * Cᵀ + D * Dᵀ := by
        rw [h, mul_neg, I_mul_I, neg_neg, one_smul, neg_smul]
        abel

/-- **The imaginary part of `γ · i·1`.** For `γ = [[A, B], [C, D]]` in `Sp_{2g}(ℝ)`,
`Im(γ · i·1)⁻¹ = C Cᵀ + D Dᵀ`. -/
theorem inv_map_im_smul_basePoint (γ : GLSymplectic (Fin g) ℝ) :
    (((γ • basePoint : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ).map Complex.im)⁻¹ =
      ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₁ *
          ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₁ᵀ +
        ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₂ *
          ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₂ᵀ := by
  set M := ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  have hM : Mᵀ * J (Fin g) ℝ * M = (1 : ℝ) • J (Fin g) ℝ := by
    rw [one_smul]
    exact GLSymplectic.mem_iff'.1 γ.property
  -- `C Dᵀ = D Cᵀ`, the second block relation of `M J Mᵀ = J`.
  have hCD : C * Dᵀ = D * Cᵀ := by
    have h : (Mᵀ)ᵀ * J (Fin g) ℝ * Mᵀ = (1 : ℝ) • J (Fin g) ℝ := by
      rw [one_smul, transpose_transpose]
      exact GLSymplectic.mem_iff.1 γ.property
    exact (transpose_mul_J_mul_eq_smul_iff_toBlocks.1 h).2.1
  have hmul (X Y : Matrix (Fin g) (Fin g) ℝ) :
      (X * Y).map ((↑) : ℝ → ℂ) = X.map (↑) * Y.map (↑) := by
    simp
  set Q := siegelFactor M (I • 1) with hQdef
  have hQ : IsUnit Q.det := isUnit_det_siegelFactor hM one_ne_zero I_smul_one_mem
  -- `Im(γ · i·1) = Q⁻ᴴ Q⁻¹` as complex matrices.
  have hY : (((γ • basePoint : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ).map
      Complex.im).map ((↑) : ℝ → ℂ) = Q⁻¹ᴴ * Q⁻¹ := by
    have him : ((I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im).map ((↑) : ℝ → ℂ) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [coe_GLSymplectic_smul, coe_basePoint,
      siegelAction_map_im_map_ofReal hM one_ne_zero I_smul_one_mem, him, Complex.ofReal_one,
      one_smul, Matrix.mul_one]
  -- `Q Qᴴ = C Cᵀ + D Dᵀ`, by `Q = C i + D` and `C Dᵀ = D Cᵀ`.
  have hQQ : Q * Qᴴ = (C * Cᵀ + D * Dᵀ).map ((↑) : ℝ → ℂ) := by
    rw [hQdef, siegelFactor_I_smul_one, conjTranspose_add, conjTranspose_smul,
      conjTranspose_map_ofReal, conjTranspose_map_ofReal, Complex.star_def, Complex.conj_I,
      I_smul_add_mul_neg_I_smul_add, Matrix.map_add _ Complex.ofReal_add, hmul, hmul,
      transpose_map, transpose_map]
    -- The side condition of `I_smul_add_mul_neg_I_smul_add` is the image of `C Dᵀ = D Cᵀ`.
    rw [← transpose_map, ← transpose_map, ← hmul, ← hmul, hCD]
  refine Matrix.inv_eq_right_inv (Matrix.map_injective Complex.ofReal_injective ?_)
  beta_reduce
  rw [hmul, hY, ← hQQ, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,
    Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hQ, ← conjTranspose_mul,
    mul_nonsing_inv _ hQ, conjTranspose_one]

/-! ### The orbit map of `i·1` is proper -/

/-- On a compact set of `H_g`, the trace of `Im(Ω)⁻¹` is bounded above. -/
private theorem exists_trace_inv_map_im_le {K : Set (SiegelUpperHalfSpace g)} (hK : IsCompact K) :
    ∃ c, ∀ Ω ∈ K, ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im)⁻¹.trace ≤ c := by
  have hcont : Continuous fun Ω : SiegelUpperHalfSpace g ↦
      ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im)⁻¹.trace := by
    refine Continuous.matrix_trace (continuous_iff_continuousAt.2 fun Ω ↦ ?_)
    refine (continuousAt_matrix_inv _ ?_).comp
      (continuous_subtypeVal.matrix_map Complex.continuous_im).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_im_ne_zero Ω.property)
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨c, fun Ω hΩ ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc Ω hΩ)⟩

/-- The elements `γ = [[A, B], [C, D]]` of `Sp_{2g}(ℝ)` carrying `i·1` into a compact set have
bounded `C` and `D`: their squared entries are bounded by `tr(Im(γ · i·1)⁻¹) = ‖C‖² + ‖D‖²`. -/
private theorem exists_abs_apply_inr_le {K : Set (SiegelUpperHalfSpace g)} (hK : IsCompact K) :
    ∃ c, ∀ γ : GLSymplectic (Fin g) ℝ, γ • basePoint ∈ K → ∀ i j,
      |((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (.inr i) j| ≤ c := by
  obtain ⟨c, hc⟩ := exists_trace_inv_map_im_le hK
  refine ⟨√c, fun γ hγ i j ↦ Real.abs_le_sqrt ?_⟩
  have h := hc _ hγ
  set M := ((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
  rw [inv_map_im_smul_basePoint, trace_add, trace_mul_comm M.toBlocks₂₁,
    trace_mul_comm M.toBlocks₂₂] at h
  have hC := trace_transpose_mul_self_nonneg M.toBlocks₂₁
  have hD := trace_transpose_mul_self_nonneg M.toBlocks₂₂
  rw [sq]
  -- The entries of `M` in the rows `inr i` are by definition those of the blocks
  -- `C = M.toBlocks₂₁` and `D = M.toBlocks₂₂`.
  rcases j with j | j
  · exact (mul_self_le_trace_transpose_mul_self M.toBlocks₂₁ i j).trans (by linarith)
  · exact (mul_self_le_trace_transpose_mul_self M.toBlocks₂₂ i j).trans (by linarith)

/-- The elements of `Sp_{2g}(ℝ)` carrying `i·1` into a compact set have bounded entries. The
bottom rows are bounded by `exists_abs_apply_inr_le`; the top rows of `γ` are the bottom rows of
`J γ`, which carries `i·1` into the compact image of the set under `J`. -/
private theorem exists_abs_apply_le {K : Set (SiegelUpperHalfSpace g)} (hK : IsCompact K) :
    ∃ c, ∀ γ : GLSymplectic (Fin g) ℝ, γ • basePoint ∈ K → ∀ i j,
      |((γ : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) i j| ≤ c := by
  obtain ⟨c₁, hc₁⟩ := exists_abs_apply_inr_le hK
  obtain ⟨c₂, hc₂⟩ := exists_abs_apply_inr_le (hK.smul (GLSymplectic.symJ (Fin g) ℝ))
  refine ⟨max c₁ c₂, fun γ hγ i j ↦ ?_⟩
  rcases i with i | i
  · have h := hc₂ (GLSymplectic.symJ (Fin g) ℝ * γ)
      (by rw [mul_smul]; exact Set.smul_mem_smul_set hγ) i j
    refine le_max_of_le_right (le_of_eq_of_le ?_ h)
    simp [GLSymplectic.coe_symJ, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · exact le_max_of_le_left (hc₁ γ hγ i j)

/-- **The orbit map of `i·1` is proper.** The map `Sp_{2g}(ℝ) → H_g`, `γ ↦ γ · i·1`, is proper:
the `γ` carrying `i·1` into a compact set form a closed set of symplectic matrices with bounded
entries. This is the genus-`g` analogue of Mathlib's `UpperHalfPlane.isProperMap_smul_I`. -/
theorem isProperMap_smul_basePoint :
    IsProperMap fun γ : GLSymplectic (Fin g) ℝ ↦ γ • (basePoint : SiegelUpperHalfSpace g) := by
  have hcont : Continuous fun γ : GLSymplectic (Fin g) ℝ ↦
      γ • (basePoint : SiegelUpperHalfSpace g) :=
    continuous_id.smul continuous_const
  refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_abs_apply_le hK
  -- The matrices with entries in `[-c, c]` form a compact box.
  have hbox : IsCompact {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ | ∀ i j, |M i j| ≤ c} := by
    have h : (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-c) c :
        Set (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℝ)) = {M | ∀ i j, |M i j| ≤ c} := by
      ext M
      simp only [Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]
    exact h ▸ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact ((GLSymplectic.isClosedEmbedding_coe (Fin g) ℝ).isCompact_preimage hbox).of_isClosed_subset
    (hK.isClosed.preimage hcont) fun γ hγ ↦ hc γ hγ

/-- **`Sp_{2g}(ℝ)` acts properly on the Siegel upper half space.** -/
instance : ProperSMul (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_smul_basePoint

/-! ### Discrete subgroups act properly discontinuously -/

/-- **Discrete subgroups of `Sp_{2g}(ℝ)` act properly discontinuously** on the Siegel upper half
space. Conversely, by `Subgroup.properlyDiscontinuousSMul_iff_discreteTopology`, a subgroup acting
properly discontinuously is discrete. This is the genus-`g` analogue of Mathlib's
`UpperHalfPlane.instProperlyDiscontinuousSL2RSubgroup`. -/
instance (Γ : Subgroup (GLSymplectic (Fin g) ℝ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (SiegelUpperHalfSpace g) :=
  Γ.properlyDiscontinuousSMul_iff_discreteTopology.2 ‹_›

end SiegelUpperHalfSpace

end TauCeti
