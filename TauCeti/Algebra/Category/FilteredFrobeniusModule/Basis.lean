/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Generators
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Basis.Filtration
import TauCeti.LinearAlgebra.Basis.ToMatrix

/-!
# Adapted bases and divided Frobenius matrices

For a filtered Frobenius module over `W` whose scalar action factors through a field quotient
`k`, choose a basis over `k` adapted to the filtration. The weights record the last step
containing each basis vector. On a generating module the divided Frobenius images taken at
these weights have invertible coordinate matrix, with one column per basis vector.

For Fontaine–Laffaille modules killed by `p`, use the residue map from the Witt ring. The
matrix supplies the coefficients of the integral period equations in J.-M. Fontaine,
*Schémas propres et lisses sur Z*, §3.4, Lemma 2.
-/

public section

namespace TauCeti.FilteredFrobeniusModule

open Module Submodule

variable {W : Type*} [CommRing W] {σ : W →+* W} {ϖ : W}
  {M : FilteredFrobeniusModule σ ϖ}

section

variable {k : Type*} [Field k] [Algebra W k]
  [Module k M] [IsScalarTower W k M]

/-- A module supported in `[0,r]` over a field quotient admits a basis with weights in
`[0,r]` spanning each filtration step over the original coefficient ring. -/
theorem IsSupportedIn.exists_basis_fil_eq_span [FiniteDimensional k M] {r : ℕ}
    (h : M.IsSupportedIn 0 r) (hk : Function.Surjective (algebraMap W k)) :
    ∃ (b : Basis (Fin (finrank k M)) k M) (w : Fin (finrank k M) → ℕ),
      (∀ t, w t ≤ r) ∧ ∀ i, M.fil i = span W (b '' {t | i ≤ (w t : ℤ)}) := by
  let F (i : ℕ) := span k (M.fil i : Set M)
  have hF (i : ℕ) : (F i).restrictScalars W = M.fil i := by
    unfold F
    rw [restrictScalars_span W k hk, span_eq]
  have hanti : Antitone F := fun _ _ hij =>
    span_mono (M.fil_antitone (Nat.cast_le.mpr hij))
  have hzero : F 0 = ⊤ := by simp [F, h.fil_eq_top le_rfl]
  have hend : F (r + 1) = ⊥ := by
    simp [F, h.fil_eq_bot (i := (r : ℤ) + 1) (by omega)]
  obtain ⟨b, d, hd, hmem⟩ := exists_basis_weight_of_antitone F hanti hzero (r + 1) hend
  refine ⟨b, fun t => d t - 1, fun t => Nat.sub_le_iff_le_add.mpr (hd t).2, fun i => ?_⟩
  have hi : M.fil i = M.fil i.toNat := by
    by_cases hi : 0 ≤ i
    · rw [Int.toNat_of_nonneg hi]
    · rw [h.fil_eq_top (by omega), h.fil_eq_top (by omega)]
  rw [hi, ← hF, ← restrictScalars_span W k hk]
  congr 1
  ext x
  rw [hmem, b.mem_span_image, Finsupp.support_subset_iff]
  apply forall_congr'
  intro t
  have := hd t
  simp only [Set.mem_ofPred_eq, not_le]
  exact imp_congr_left (by omega)

end

variable {k : Type*} [CommRing k] [Algebra W k] [Module k M] [IsScalarTower W k M]

/-- On a generating module the column matrix of the divided Frobenius images at the
basis weights is invertible. This direction needs no surjectivity of `W → k`. -/
theorem IsGenerating.isUnit_toMatrix_phi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : M.IsGenerating) (b : Basis ι k M) {w : ι → ℤ}
    (hfil : ∀ i, M.fil i = span W (b '' {t | i ≤ w t})) :
    IsUnit (b.toMatrix fun t => M.phi (w t) ⟨b t, mem_fil_of_fil_eq_span hfil t⟩) := by
  have htop := span_eq_top_of_span_eq_top W k _ ((isGenerating_iff_of_fil_eq_span hfil).mp h)
  rw [← Matrix.mulVec_surjective_iff_isUnit, ← Matrix.coe_mulVecLin,
    ← LinearMap.range_eq_top, b.range_mulVecLin_toMatrix, htop, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr b.equivFun.surjective

end TauCeti.FilteredFrobeniusModule
