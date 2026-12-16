/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Lattice.FZToLattice
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Examples of adapted-basis lattice mutation, normalization, and FZ transport

Cross-file sanity checks exercising `TauCeti.Geometry.ScatteringDiagram.SkewLattice.AdaptedBasis`,
`TauCeti.Algebra.Cluster.Lattice.AdaptedMutation`,
`TauCeti.Algebra.Cluster.Lattice.Normalization`,
`TauCeti.Algebra.Cluster.Lattice.MatrixTransport`, and
`TauCeti.Algebra.Cluster.Lattice.FZToLattice`:

* Signed mutation on `Fin 2 → ℤ` with the unit-determinant alternating form and unit weights:
  positive mutation at `0` fixes `e₁`, and mutating twice sends `e₁` to `e₁ - e₀`.
* Rank-2 nonsymmetric FZ transport (`!![0, 1; -2, 0]` with symmetrizer `![2, 1]`): `fzToLattice`
  gives weights `![1, 2]` and transposed exchange entries, and `latticeToFZ` recovers the matrix.
* Weight-gcd normalization on `Fin 1 → ℤ` with `N° = 2ℤe` and `d = 2`: `g = 2` reduces the
  weight to `1`, normalizes `N°_2 = ⊤`, and sends `e*/2` to `e*`.
* Rank-zero (`K = Empty`) transport has `symmetrizerLcm = 1` and `latticeToFZ ∘ fzToLattice = id`.
* Frozen–frozen form and frozen weights are not recovered by `latticeToFZ`.
-/

public section

noncomputable section

open Matrix TauCeti

namespace TauCeti.Examples.Cluster.Lattice

private theorem fin2AltForm_skew (c : ℚ) (x y : Fin 2 → ℤ) :
    Matrix.toLinearMap₂' ℤ !![(0 : ℚ), c; -c, 0] x y =
      -Matrix.toLinearMap₂' ℤ !![(0 : ℚ), c; -c, 0] y x := by
  rw [Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂'_apply]
  simp [Fin.sum_univ_two, zsmul_eq_mul]
  ring

private theorem fin2UnitDetForm_den_eq_one (x y : Fin 2 → ℤ) :
    (Matrix.toLinearMap₂' ℤ !![(0 : ℚ), 1; -1, 0] x y).den = 1 := by
  have heq : Matrix.toLinearMap₂' ℤ !![(0 : ℚ), 1; -1, 0] x y =
      ((x 0 * y 1 - x 1 * y 0 : ℤ) : ℚ) := by
    rw [Matrix.toLinearMap₂'_apply]
    simp [Fin.sum_univ_two, zsmul_eq_mul]
    ring
  rw [heq, Rat.den_intCast]

private def fin2UnitDetDatum : SkewLatticeDatum (Fin 2 → ℤ) where
  unfrozen := ⊤
  unfrozen_saturated := by simp [Submodule.isClosed_saturation_iff]
  dualSublattice := ⊤
  dualSublattice_finiteIndex := by
    rw [Submodule.top_toAddSubgroup]
    infer_instance
  form := Matrix.toLinearMap₂' ℤ !![(0 : ℚ), 1; -1, 0]
  form_skew := fin2AltForm_skew 1
  form_unfrozen_dualSublattice_den_eq_one {x y} _ _ := fin2UnitDetForm_den_eq_one x y
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} _ := fin2UnitDetForm_den_eq_one x y

-- Signed mutation check on `Fin 2 → ℤ` with the determinant form and unit weights: positive
-- mutation at `0` fixes `e₁`, and a second positive mutation at `0` sends `e₁` to `e₁ - e₀`.
example :
    let B : fin2UnitDetDatum.AdaptedBasis (Fin 2) :=
      { basis := Pi.basisFun ℤ (Fin 2)
        unfrozenIndex := Set.univ
        span_unfrozen := by rw [Set.image_univ, (Pi.basisFun ℤ (Fin 2)).span_eq]; rfl
        weight := fun _ ↦ 1
        weight_pos _ := zero_lt_one
        span_dualSublattice := by
          rw [show fin2UnitDetDatum.dualSublattice = ⊤ from rfl]
          simpa only [one_smul] using (Pi.basisFun ℤ (Fin 2)).span_eq }
    (B.mutate 0 (Set.mem_univ 0) 1).basis 1 = Pi.basisFun ℤ (Fin 2) 1 ∧
      ((B.mutate 0 (Set.mem_univ 0) 1).mutate 0 (by simp [B]) 1).basis 1 =
        Pi.basisFun ℤ (Fin 2) 1 - Pi.basisFun ℤ (Fin 2) 0 := by
  intro B
  have h10 : B.exchangeEntryInt 1 0 (Or.inr (Set.mem_univ 0)) = -1 := by
    apply Int.cast_injective (α := ℚ)
    simp only [SkewLatticeDatum.AdaptedBasis.intCast_exchangeEntryInt,
      SkewLatticeDatum.AdaptedBasis.exchangeEntry_def, B, fin2UnitDetDatum, Pi.basisFun_apply,
      Matrix.toLinearMap₂'_single']
    norm_num
  refine ⟨?_, ?_⟩
  · rw [B.mutate_basis_of_ne 0 (Set.mem_univ 0) 1 (by decide : (1 : Fin 2) ≠ 0), h10]
    simp [B]
  · rw [(B.mutate 0 (Set.mem_univ 0) 1).mutate_basis_of_ne 0 (by simp [B]) 1
        (by decide : (1 : Fin 2) ≠ 0),
      B.mutate_basis_of_ne 0 (Set.mem_univ 0) 1 (by decide : (1 : Fin 2) ≠ 0),
      B.exchangeEntryInt_mutate_self_right 0 (Set.mem_univ 0) 1 1 _,
      B.mutate_basis_self, h10]
    simp [B, sub_eq_add_neg]

-- Rank-2 nonsymmetric transport check: `B = !![0, 1; -2, 0]` with symmetrizer `![2, 1]` yields
-- weights `![1, 2]`, exchange entries `Bᵀ`, and `latticeToFZ` recovers `B`.
example :
    let B : ExchangeMatrix (Function.Embedding.refl (Fin 2)) :=
      { matrix := !![0, 1; -2, 0]
        symmetrizer := ![2, 1]
        isSkewSymmetrizer := ⟨by decide, by decide⟩ }
    B.fzToLattice.weight 0 = 1 ∧ B.fzToLattice.weight 1 = 2 ∧
      B.fzToLattice.exchangeEntry 0 1 = -2 ∧ B.fzToLattice.exchangeEntry 1 0 = 1 ∧
      ExchangeMatrix.reindex (row' := Function.Embedding.refl (Fin 2)) (_root_.Equiv.refl (Fin 2))
        B.fzToLatticeUnfrozenEquiv.symm B.fzToLatticeUnfrozenEquiv_symm_compat
        B.fzToLattice.latticeToFZ = B := by
  intro B
  have hlcm : B.symmetrizerLcm = 2 := by
    rw [B.symmetrizerLcm_eq_lcm]
    decide
  have hgcd : Finset.univ.gcd (fun k : Fin 2 ↦ (B.symmetrizer k).natAbs) = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, B.reindex_latticeToFZ_fzToLattice (Or.inr hgcd)⟩
  · rw [ExchangeMatrix.fzToLattice_weight,
      show (0 : Fin 2) = Function.Embedding.refl (Fin 2) 0 from rfl,
      B.fzToLatticeWeight_row, hlcm]
    simp [B]
  · rw [ExchangeMatrix.fzToLattice_weight,
      show (1 : Fin 2) = Function.Embedding.refl (Fin 2) 1 from rfl,
      B.fzToLatticeWeight_row, hlcm]
    simp [B]
  · simpa [B] using B.exchangeEntry_fzToLattice_row 0 1
  · simpa [B] using B.exchangeEntry_fzToLattice_row 1 0

-- Weight-gcd normalization check: on `Fin 1 → ℤ`, `N° = 2ℤe`, `d = 2`, zero form, `g = 2`
-- sends `d' = 1`, `N°_2 = ⊤`, and maps `e*/2` to `e*`.
example :
    let d : SkewLatticeDatum (Fin 1 → ℤ) :=
      { unfrozen := ⊤
        unfrozen_saturated := by simp [Submodule.isClosed_saturation_iff]
        dualSublattice := Submodule.span ℤ (Set.range fun i : Fin 1 ↦ 2 • Pi.basisFun ℤ (Fin 1) i)
        dualSublattice_finiteIndex :=
          (Pi.basisFun ℤ (Fin 1)).finiteIndex_span_range_nsmul (fun _ ↦ 2) fun _ ↦ two_ne_zero
        form := 0
        form_skew _ _ := by simp
        form_unfrozen_dualSublattice_den_eq_one _ _ := by simp
        form_unfrozen_inf_dualSublattice_den_eq_one _ _ := by simp }
    let B : d.AdaptedBasis (Fin 1) :=
      { basis := Pi.basisFun ℤ (Fin 1)
        unfrozenIndex := Set.univ
        span_unfrozen := by rw [Set.image_univ, (Pi.basisFun ℤ (Fin 1)).span_eq]
        weight := fun _ ↦ 2
        weight_pos _ := by decide
        span_dualSublattice := rfl }
    have hdvd : ∀ i : Fin 1, 2 ∣ B.weight i := fun _ ↦ dvd_refl 2
    (B.divDualSublattice 2 (by decide) hdvd).weight 0 = 1 ∧
      (d.divDualSublattice 2).dualSublattice = ⊤ ∧
      (d.divDualSublatticeEquiv 2 (by decide) (B.exists_nsmul_eq_of_dvd_weight hdvd)).dualMap
        (B.dualSublatticeBasis.dualBasis 0) =
        (B.divDualSublattice 2 (by decide) hdvd).dualSublatticeBasis.dualBasis 0 := by
  intro d B hdvd
  refine ⟨?_, ?_, B.dualMap_divDualSublatticeEquiv_dualBasis 2 (by decide) hdvd 0⟩
  · rw [SkewLatticeDatum.AdaptedBasis.divDualSublattice_weight]; simp [B]
  rw [eq_top_iff]
  intro x _
  rw [SkewLatticeDatum.mem_divDualSublattice_dualSublattice_iff]
  dsimp only [d]
  rw [← (Pi.basisFun ℤ (Fin 1)).sum_repr x, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, Pi.basisFun_repr, smul_comm]
  exact Submodule.smul_mem _ (x 0) (Submodule.subset_span ⟨0, rfl⟩)

-- Rank zero (`K = Empty`) has `lcm ∅ = 1` and `latticeToFZ ∘ fzToLattice = id`.
example (row : Empty ↪ Fin 1) (M : ExchangeMatrix row) :
    M.symmetrizerLcm = 1 ∧
      ExchangeMatrix.reindex (row' := row) (_root_.Equiv.refl (Fin 1))
        M.fzToLatticeUnfrozenEquiv.symm M.fzToLatticeUnfrozenEquiv_symm_compat
        M.fzToLattice.latticeToFZ = M :=
  ⟨M.symmetrizerLcm_of_isEmpty, M.reindex_latticeToFZ_fzToLattice (Or.inl inferInstance)⟩

/-- Frozen–frozen form and frozen weights are lost under `latticeToFZ`: two adapted bases on
`Fin 2 → ℤ` with no mutable indices can have the same `unfrozenIndex = ∅` while differing
in frozen weights and frozen–frozen form. -/
theorem exists_adaptedBasis_ne_frozen_weight_form :
    ∃ (d₁ d₂ : SkewLatticeDatum (Fin 2 → ℤ))
      (B₁ : d₁.AdaptedBasis (Fin 2)) (B₂ : d₂.AdaptedBasis (Fin 2)),
      B₁.unfrozenIndex = ∅ ∧ B₂.unfrozenIndex = ∅ ∧
        B₁.weight 0 ≠ B₂.weight 0 ∧
        d₁.form (B₁.basis 0) (B₁.basis 1) ≠ d₂.form (B₂.basis 0) (B₂.basis 1) := by
  let M₀ : ExchangeMatrix (⟨isEmptyElim, fun x ↦ isEmptyElim x⟩ : Empty ↪ Fin 2) :=
    { matrix := Matrix.of fun _ (k : Empty) ↦ isEmptyElim k
      symmetrizer := isEmptyElim
      isSkewSymmetrizer := ⟨isEmptyElim, isEmptyElim⟩ }
  let d₂ : SkewLatticeDatum (Fin 2 → ℤ) :=
    { unfrozen := ⊥
      unfrozen_saturated := by
        rw [Submodule.isClosed_saturation_iff]
        intro r hr x hrx
        ext i
        exact (mul_eq_zero.mp (congrFun hrx i)).resolve_left (nonZeroDivisors.ne_zero hr)
      dualSublattice := Submodule.span ℤ (Set.range fun i : Fin 2 ↦ 2 • Pi.basisFun ℤ (Fin 2) i)
      dualSublattice_finiteIndex :=
        (Pi.basisFun ℤ (Fin 2)).finiteIndex_span_range_nsmul (fun _ ↦ 2) fun _ ↦ two_ne_zero
      form := Matrix.toLinearMap₂' ℤ !![(0 : ℚ), 1 / 2; -(1 / 2), 0]
      form_skew := fin2AltForm_skew (1 / 2)
      form_unfrozen_dualSublattice_den_eq_one {x _} hx _ := by
        rw [Submodule.mem_bot] at hx
        simp [hx]
      form_unfrozen_inf_dualSublattice_den_eq_one _ {y} hy := by
        have hy1 : y ∈ (⊥ : Submodule ℤ (Fin 2 → ℤ)) := hy.1
        rw [Submodule.mem_bot] at hy1
        simp [hy1] }
  let B₂ : d₂.AdaptedBasis (Fin 2) :=
    { basis := Pi.basisFun ℤ (Fin 2)
      unfrozenIndex := ∅
      span_unfrozen := by simp [d₂]
      weight := fun _ ↦ 2
      weight_pos _ := by decide
      span_dualSublattice := rfl }
  have h0 : M₀.fzToLatticeDatum.form (M₀.fzToLattice.basis 0) (M₀.fzToLattice.basis 1) = 0 := by
    rw [ExchangeMatrix.fzToLattice_basis]
    exact M₀.fzToLatticeDatum_form_basis_frozen (by simp) (by simp)
  refine ⟨_, d₂, M₀.fzToLattice, B₂, by ext i; simp, rfl, by simp [B₂], ?_⟩
  rw [h0]
  simp only [d₂, B₂, Pi.basisFun_apply, Matrix.toLinearMap₂'_single']
  norm_num

end TauCeti.Examples.Cluster.Lattice
