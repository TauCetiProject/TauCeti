/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Operator.SpectralPower
import TauCeti.Order.SupIndep

/-!
# Convergence of power iteration

Let `T` be an endomorphism of a finite-dimensional complex normed space and let `λ ≠ 0` be a
semisimple eigenvalue of `T`, that is one whose generalized eigenspace is its eigenspace, such
that every other eigenvalue `μ` satisfies `‖μ‖ < r ‖λ‖`. Power iteration forms the vectors
`Tᵏ v`; scaled by `λ⁻ᵏ` they differ by `O(rᵏ)` from a vector `u` of the eigenspace of `λ`, so
they converge to `u` when `r < 1`, and `u` is nonzero exactly when `v` has a nonzero component
along that eigenspace in the decomposition of the space into generalized eigenspaces.

Write `v = u + w` with `u` in the eigenspace of `λ` and `w` in the sum `V` of the other
generalized eigenspaces. Then `λ⁻ᵏ Tᵏ u = u`, while `Tᵏ w` is the `k`-th power of the restriction
of `T` to `V` applied to `w`. The eigenvalues of that restriction have modulus less than `r ‖λ‖`,
so its powers are `O((r ‖λ‖)ᵏ)` by Gelfand's formula
(`LinearMap.exists_norm_pow_apply_le_of_hasEigenvalue`).

The hypotheses cannot be dropped. For the Jordan block `[[1, 1], [0, 1]]`, `λ = 1` and `v = e₂`,
the iterates `Tᵏ v = (k, 1)` are unbounded, as `λ` is not semisimple; for the rotation by a quarter
turn, with eigenvalues `±i` of equal modulus, the iterates `Tᵏ e₁` cycle through four vectors; and
for `T = 0` on `ℂ` and `λ = 0`, the iterates of `v = 1` vanish from `k = 1` on, although `v` has a
nonzero component along the eigenspace of `0`.

## Main results

* `Module.End.exists_norm_inv_pow_smul_pow_apply_sub_le`: `‖λ⁻ᵏ Tᵏ v - u‖ ≤ C rᵏ` for a vector
  `u` of the eigenspace of `λ`, nonzero exactly when `v` does not lie in the sum of the other
  generalized eigenspaces.
* `Module.End.exists_tendsto_inv_pow_smul_pow_apply`: when every other eigenvalue has modulus
  less than `‖λ‖`, the scaled iterates `λ⁻ᵏ Tᵏ v` converge to such a vector `u`.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Theorem 4.1 and its proof, pp. 86–87.
-/

public section

open Filter Topology

namespace Module.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Power iteration.** Let `λ ≠ 0` be a semisimple eigenvalue of `T` (its generalized
eigenspace is its eigenspace) and let every other eigenvalue `μ` of `T` satisfy `‖μ‖ < r ‖λ‖`.
For every starting vector `v` there is a vector `u` of the eigenspace of `λ` with
`‖λ⁻ᵏ Tᵏ v - u‖ ≤ C rᵏ` for some constant `C` and every `k`, and `u ≠ 0` exactly when `v` does
not lie in the sum of the generalized eigenspaces of the eigenvalues other than `λ` (Saad,
Theorem 4.1). -/
theorem exists_norm_inv_pow_smul_pow_apply_sub_le (T : End ℂ E) {lam : ℂ} {r : ℝ}
    (hlam : lam ≠ 0) (hss : T.maxGenEigenspace lam = T.eigenspace lam)
    (hr : ∀ μ, T.HasEigenvalue μ → μ ≠ lam → ‖μ‖ < r * ‖lam‖) (v : E) :
    ∃ u ∈ T.eigenspace lam,
      (u ≠ 0 ↔ v ∉ ⨆ (μ : ℂ) (_ : μ ≠ lam), T.maxGenEigenspace μ) ∧
      ∃ C : ℝ, ∀ k : ℕ, ‖lam⁻¹ ^ k • (T ^ k) v - u‖ ≤ C * r ^ k := by
  set V := ⨆ (μ : ℂ) (_ : μ ≠ lam), T.maxGenEigenspace μ
  have hc : IsCompl (T.maxGenEigenspace lam) V :=
    T.independent_maxGenEigenspace.isCompl_biSup_ne T.iSup_maxGenEigenspace_eq_top lam
  -- Split `v = u + w` along the eigenspace of `lam` and the other generalized eigenspaces.
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
  have huV : u ∈ T.eigenspace lam := hss ▸ hu
  refine ⟨u, huV, ⟨fun hu0 huw ↦ hu0 ?_, fun huw hu0 ↦ huw ?_⟩, ?_⟩
  · exact Submodule.disjoint_def.1 hc.disjoint u hu (by simpa using V.sub_mem huw hw)
  · simpa [hu0] using hw
  -- The restriction `S` of `T` to `V` has all its eigenvalues of modulus less than `r ‖lam‖`.
  have hTV : V ≤ V.comap T := iSup₂_le fun μ hμ _ hx ↦
    (le_iSup₂ (f := fun μ (_ : μ ≠ lam) ↦ T.maxGenEigenspace μ) μ hμ)
      (mapsTo_maxGenEigenspace_of_comm (Commute.refl T) μ hx)
  have hV : ∀ x ∈ V, T x ∈ V := fun _ hx ↦ hTV hx
  set S : End ℂ V := T.restrict hV
  have hS : ∀ ν, S.HasEigenvalue ν → ‖ν‖ < r * ‖lam‖ := by
    intro ν hν
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    have hxT : (x : E) ∈ T.eigenspace ν := T.eigenspace_restrict_le_eigenspace hV ν ⟨x, hx.1, rfl⟩
    have hxE : (x : E) ≠ 0 := by simpa using hx.2
    refine hr ν (hasEigenvalue_of_hasEigenvector ⟨hxT, hxE⟩) fun h ↦ hxE ?_
    exact Submodule.disjoint_def.1 hc.disjoint x (hss ▸ h ▸ hxT) x.property
  obtain ⟨C, -, hC⟩ := LinearMap.exists_norm_pow_apply_le_of_hasEigenvalue S hS
  refine ⟨C * ‖w‖, fun k ↦ ?_⟩
  have hu' : lam⁻¹ ^ k • (T ^ k) u = u := by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    rw [HasEigenvector.pow_apply ⟨huV, hu0⟩, smul_smul, ← mul_pow, inv_mul_cancel₀ hlam,
      one_pow, one_smul]
  have hw' : (T ^ k) w = ((S ^ k) ⟨w, hw⟩ : E) := by
    rw [pow_restrict, LinearMap.coe_restrict_apply]
  calc ‖lam⁻¹ ^ k • (T ^ k) (u + w) - u‖ = ‖lam‖⁻¹ ^ k * ‖(S ^ k) ⟨w, hw⟩‖ := by
        rw [map_add, smul_add, hu', add_sub_cancel_left, hw', norm_smul, norm_pow, norm_inv,
          Submodule.norm_coe]
    _ ≤ ‖lam‖⁻¹ ^ k * (C * (r * ‖lam‖) ^ k * ‖w‖) := by gcongr; exact hC k _
    _ = C * ‖w‖ * r ^ k := by
        have := norm_ne_zero_iff.2 hlam
        rw [mul_pow, inv_pow]
        field_simp

/-- **Convergence of power iteration.** Let `λ ≠ 0` be a semisimple eigenvalue of `T` and let
every other eigenvalue `μ` of `T` satisfy `‖μ‖ < ‖λ‖`. For every starting vector `v` the scaled
iterates `λ⁻ᵏ Tᵏ v` converge to a vector `u` of the eigenspace of `λ`, and `u ≠ 0` exactly when
`v` does not lie in the sum of the generalized eigenspaces of the eigenvalues other than `λ`. -/
theorem exists_tendsto_inv_pow_smul_pow_apply (T : End ℂ E) {lam : ℂ} (hlam : lam ≠ 0)
    (hss : T.maxGenEigenspace lam = T.eigenspace lam)
    (hr : ∀ μ, T.HasEigenvalue μ → μ ≠ lam → ‖μ‖ < ‖lam‖) (v : E) :
    ∃ u ∈ T.eigenspace lam,
      (u ≠ 0 ↔ v ∉ ⨆ (μ : ℂ) (_ : μ ≠ lam), T.maxGenEigenspace μ) ∧
      Tendsto (fun k : ℕ ↦ lam⁻¹ ^ k • (T ^ k) v) atTop (𝓝 u) := by
  -- The finitely many other eigenvalues leave room for a ratio `r < 1`.
  have hlam' : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  obtain ⟨r, hrs, hr1⟩ := Set.Finite.exists_between'
    (((T.finite_hasEigenvalue.inter_of_left {μ | μ ≠ lam}).image (‖·‖ / ‖lam‖)).insert 0)
    (Set.finite_singleton 1) <| by
      simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, zero_lt_one, true_and,
        div_lt_one hlam']
      exact fun μ hμ ↦ hr μ hμ.1 hμ.2
  simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
    div_lt_iff₀ hlam', Set.mem_singleton_iff, forall_eq] at hrs hr1
  obtain ⟨u, hu, hiff, C, hC⟩ :=
    T.exists_norm_inv_pow_smul_pow_apply_sub_le hlam hss (fun μ hμ hne ↦ hrs.2 ⟨hμ, hne⟩) v
  refine ⟨u, hu, hiff, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    hC ?_)⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrs.1.le hr1).const_mul C

end Module.End
