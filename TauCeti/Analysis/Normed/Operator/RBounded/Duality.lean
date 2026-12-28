/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Probability.RandomSums.Norm.Dual
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Topology.Instances.ENNReal

/-!
# Family bounds of biadjoints

For a family `S` of bounded operators `X → Y`, let `TauCeti.RBounded.adjoints S` be the family of
the adjoints `Y⋆ → X⋆`, `y ↦ y ∘ T`, of the operators `T ∈ S`.

* `TauCeti.RBounded.familyBound_adjoints_adjoints`: a family and its family of biadjoints have the
  same bound `TauCeti.RBounded.familyBound ν p q`, for every coefficient law `ν` and all moments
  `p` and `q`.

No completeness is assumed. The family of adjoints itself behaves differently: the functionals in
the unit ball of the dual of `ℓ¹` are an R-bounded family, since `ℓ¹` has cotype two, but their
adjoints `𝕜 → ℓ∞` are not, since `ℓ∞` does not have type two.

## Implementation notes

Finitely many functionals on `Y` almost norm the outputs of a finite test of the biadjoints
(`MeasureTheory.Measure.exists_finset_lawNorm_le_ofReal_mul`), and the principle of local
reflexivity replaces the inputs in `X⋆⋆` by vectors of `X` with the same pairings and almost the
same random norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 8.4.1–8.4.3, pp. 211–213.
-/

public section

open ContinuousLinearMap (precompLinearIsometry precompLinearIsometry_apply)
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-! ### Families of adjoints -/

section Adjoints

variable {T : X →L[𝕜] Y} {S S' : Set (X →L[𝕜] Y)}

/-- The family of adjoints `y ↦ y ∘ T` of the operators `T` in `S`, as operators between the
strong duals over the scalar field. -/
def adjoints (S : Set (X →L[𝕜] Y)) : Set (StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X) :=
  precompLinearIsometry '' S

/-- The members of the family of adjoints are the adjoints of the members of the family. -/
theorem mem_adjoints_iff {G : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X} :
    G ∈ adjoints S ↔ ∃ T ∈ S, ContinuousLinearMap.precomp 𝕜 T = G := by
  simp [adjoints]

/-- The adjoints of an indexed family of operators. -/
@[simp]
theorem adjoints_range {ι : Type*} (F : ι → X →L[𝕜] Y) :
    adjoints (range F) = range fun i ↦ ContinuousLinearMap.precomp 𝕜 (F i) := by
  ext G
  simp [mem_adjoints_iff]

/-- An operator belongs to a family exactly when its adjoint belongs to the family of
adjoints. -/
@[simp]
theorem precomp_mem_adjoints : ContinuousLinearMap.precomp 𝕜 T ∈ adjoints S ↔ T ∈ S := by
  rw [← precompLinearIsometry_apply]
  exact (LinearIsometry.isometry precompLinearIsometry).injective.mem_set_image

/-- Taking adjoints of families is monotone. -/
@[gcongr]
theorem adjoints_mono (h : S ⊆ S') : adjoints S ⊆ adjoints S' := image_mono h

end Adjoints

/-! ### Biadjoints -/

section Biadjoint

variable [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {ν : Measure 𝕜}

/-- The canonical embedding into the bidual preserves random norms. -/
private theorem lawNorm_inclusionInDoubleDual {ι : Type*} [Fintype ι] (x : ι → X) (q : ℝ≥0∞) :
    lawNorm ν q (fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 X (x i)) = lawNorm ν q x := by
  have hLi : ⇑(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)) =
      NormedSpace.inclusionInDoubleDual 𝕜 X := rfl
  rw [← hLi]
  exact LinearIsometry.lawNorm_comp (𝕜 := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 X))
    (NormedSpace.inclusionInDoubleDualLi 𝕜) x

/-- A finite test of the biadjoints `w i` of operators `T i` is controlled, up to a factor
arbitrarily close to one, by a test of the operators `T i` themselves. -/
private theorem exists_lawNorm_biadjoint_le {k : ℕ} (T : Fin k → X →L[𝕜] Y)
    (z : Fin k → StrongDual 𝕜 (StrongDual 𝕜 X)) {w : Fin k → StrongDual 𝕜 (StrongDual 𝕜 Y)}
    (hw : ∀ i e, w i e = z i (e.comp (T i))) {ε : ℝ} (hε : 0 < ε) (ν : Measure 𝕜) (p q : ℝ≥0∞) :
    ∃ x : Fin k → X, lawNorm ν q x ≤ ENNReal.ofReal (1 + ε) * lawNorm ν q z ∧
      lawNorm ν p w ≤ ENNReal.ofReal (1 + ε) * lawNorm ν p (fun i ↦ T i (x i)) := by
  -- Norm the outputs by finitely many functionals on `Y`, and pull the inputs back to `X`
  -- without changing their pairings with the adjoints applied to these functionals.
  obtain ⟨t, ht, htA⟩ := exists_finset_lawNorm_le_ofReal_mul w (lt_add_of_pos_right 1 hε)
  let G : Submodule 𝕜 (StrongDual 𝕜 X) :=
    Submodule.span 𝕜 (range fun e : Fin k × t ↦ (e.2 : StrongDual 𝕜 Y).comp (T e.1))
  have : FiniteDimensional 𝕜 G := .span_of_finite 𝕜 (finite_range _)
  obtain ⟨x, hxG, hx⟩ := exists_forall_mem_apply_eq_and_norm_sum_smul_le z G hε
  refine ⟨x, ?_, (htA ν p).trans ?_⟩
  · refine lawNorm_le_ofReal_mul_of_forall_norm_sum_le (fun c ↦ ?_) ν q
    exact (hx c).2
  gcongr
  have hval (i : Fin k) (e : t) :
      w i e = NormedSpace.inclusionInDoubleDual 𝕜 Y (T i (x i)) (e : StrongDual 𝕜 Y) :=
    (hw i e).trans (hxG i _ (Submodule.subset_span ⟨(i, e), rfl⟩)).symm
  simp only [hval]
  exact (lawNorm_apply_finset_le ν p _ ht).trans_eq (lawNorm_inclusionInDoubleDual _ p)

/-- A family of operators and the family of their biadjoints `X⋆⋆ → Y⋆⋆` have the same bound, for
every coefficient law and all input and output moments. -/
theorem familyBound_adjoints_adjoints (p q : ℝ≥0∞) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (adjoints (adjoints S)) = familyBound ν p q S := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (familyBound ν p q S) ∞ with hS | hS
    · exact hS ▸ le_top
    refine familyBound_le_of_forall_of_ne_top fun k U hU z hz ↦ ?_
    choose _ hV hVU using hU
    choose T hT hTV using hV
    obtain rfl := funext hTV
    obtain rfl := funext hVU
    refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 2 fun A hA ↦ ?_
    obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 + ε = A := ⟨A - 1, by linarith, by ring⟩
    obtain ⟨x, hxz, hTx⟩ := exists_lawNorm_biadjoint_le T z
      (w := fun i ↦ precompLinearIsometry (precompLinearIsometry (T i)) (z i))
      (fun i e ↦ by simp) hε ν p q
    have hx : lawNorm ν q x ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz) hxz
    calc _ ≤ ENNReal.ofReal (1 + ε) * lawNorm ν p (fun i ↦ T i (x i)) := hTx
      _ ≤ ENNReal.ofReal (1 + ε) *
            (familyBound ν p q S * (ENNReal.ofReal (1 + ε) * lawNorm ν q z)) := by
          gcongr
          exact (lawNorm_le_familyBound_mul hS hT hx).trans (by gcongr)
      _ = _ := by ring
  · rw [familyBound_def (S := S)]
    refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
    rw [← lawNorm_inclusionInDoubleDual x, ← lawNorm_inclusionInDoubleDual fun i ↦ T i (x i)]
    have hJ (i : Fin k) : NormedSpace.inclusionInDoubleDual 𝕜 Y (T i (x i)) =
        precompLinearIsometry (precompLinearIsometry (T i))
          (NormedSpace.inclusionInDoubleDual 𝕜 X (x i)) := by
      ext e
      simp
    simp only [hJ]
    exact div_le_familyBound (S := adjoints (adjoints S))
      (fun i ↦ mem_image_of_mem _ (mem_image_of_mem _ (hT i))) _

end Biadjoint

end TauCeti.RBounded
