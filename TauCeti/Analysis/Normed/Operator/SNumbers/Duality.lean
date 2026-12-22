/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.LinearAlgebra.SesquilinearForm.Rank

/-!
# Duality between Gelfand and Kolmogorov numbers

The dual operator `T' = ContinuousLinearMap.precomp 𝕜 T : F* → E*` of `T : E →L[𝕜] F`
exchanges the Gelfand and Kolmogorov numbers. Restricting to a subspace of finite codimension
on one side corresponds to passing to the quotient by a finite-dimensional subspace on the
other, through annihilators and preannihilators.

* Over any nontrivially normed field, `cₙ(T') ≤ dₙ(T)`: a subspace `V ≤ F` of dimension at
  most `n` has an annihilator `Vᗮ ≤ F*` of codimension at most `n`, and every functional
  vanishing on `V` factors through `F ⧸ V` with the same norm.
* Over `ℝ` or `ℂ`, `dₙ(T') = cₙ(T)`. A subspace `M ≤ E` of codimension at most `n` has an
  annihilator `Mᗮ ≤ E*` of dimension at most `n`, and `E* ⧸ Mᗮ` is isometric to `M*`, which
  gives `dₙ(T') ≤ cₙ(T)`. Conversely a subspace `V ≤ E*` of dimension at most `n` has a
  preannihilator `V_⊥ ≤ E` of codimension at most `n`, and on `V_⊥` the Hahn–Banach theorem
  bounds `‖T x‖` by `‖π_V ∘ T'‖ ‖x‖`.

No completeness of `E` or `F` is assumed. For compact `T` the first inequality is an equality,
`cₙ(T') = dₙ(T)` (Pietsch 1974, Theorem 6.3), whose proof goes through `dₙ(T'')` and the
principle of local reflexivity.

## Main statements

* `ContinuousLinearMap.gelfandNumber_precomp_le`: `cₙ(T') ≤ dₙ(T)`.
* `ContinuousLinearMap.kolmogorovNumber_precomp`: `dₙ(T') = cₙ(T)`.

## References

* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. 51 (1974), Theorems 6.2
  and 6.3.
* A. Pietsch, *Operator Ideals*, North-Holland, 1980, Chapter 11.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Gelfand numbers of the dual operator.** The Gelfand numbers of the dual operator
`T' : F* → E*` are at most the Kolmogorov numbers of `T`: `cₙ(T') ≤ dₙ(T)`. -/
theorem gelfandNumber_precomp_le (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n ≤
      T.kolmogorovNumber n := by
  refine le_kolmogorovNumber_iff.mpr fun V hV ↦ ?_
  -- The annihilator of `V` has codimension at most `n` and bounds the Gelfand number.
  refine ((precomp 𝕜 T).gelfandNumber_le
    (V.rank_quotient_orthogonalBilin_le_of_le (topDualPairing 𝕜 F).flip hV)).trans ?_
  refine opNNNorm_le_bound _ _ fun ψ ↦ ?_
  -- A functional vanishing on `V` factors through `F ⧸ V` with the same norm.
  obtain ⟨φ, rfl⟩ := V.quotientDualEquivAnnihilator.surjective ψ
  have hφ : precomp 𝕜 T (V.quotientDualEquivAnnihilator φ : StrongDual 𝕜 F) =
      φ ∘L (V.mkQL ∘L T) := by
    ext x
    simp
  calc ‖(precomp 𝕜 T ∘L (V.orthogonalBilin (topDualPairing 𝕜 F).flip).subtypeL)
          (V.quotientDualEquivAnnihilator φ)‖₊ = ‖φ ∘L (V.mkQL ∘L T)‖₊ := by
        rw [comp_apply, Submodule.subtypeL_apply, hφ]
    _ ≤ ‖φ‖₊ * ‖V.mkQL ∘L T‖₊ := opNNNorm_comp_le _ _
    _ = ‖V.mkQL ∘L T‖₊ * ‖V.quotientDualEquivAnnihilator φ‖₊ := by
      rw [LinearIsometryEquiv.nnNorm_map, mul_comm]

variable [IsRCLikeNormedField 𝕜]

/-- `dₙ(T') ≤ cₙ(T)`: the annihilator of a subspace `M` of codimension at most `n` has dimension
at most `n`, and the quotient norm of `φ ∘ T` modulo it is the norm of `φ ∘ T` restricted to
`M`. -/
private theorem kolmogorovNumber_precomp_le (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n ≤
      T.gelfandNumber n := by
  refine le_gelfandNumber_iff.mpr fun M _ hM ↦ ?_
  have hsep : (topDualPairing 𝕜 E).flip.SeparatingRight :=
    LinearMap.flip_separatingRight.mpr (StrongDual.dualPairing_separatingLeft 𝕜 E)
  refine ((precomp 𝕜 T).kolmogorovNumber_le
    (M.rank_orthogonalBilin_le_of_le hsep hM)).trans ?_
  refine opNNNorm_le_bound _ _ fun f ↦ ?_
  calc ‖((M.orthogonalBilin (topDualPairing 𝕜 E).flip).mkQL ∘L precomp 𝕜 T) f‖₊
        = ‖f ∘L (T ∘L M.subtypeL)‖₊ := by
          rw [← M.quotientAnnihilatorEquivDual.nnNorm_map]
          simp [comp_assoc]
    _ ≤ ‖f‖₊ * ‖T ∘L M.subtypeL‖₊ := opNNNorm_comp_le _ _
    _ = ‖T ∘L M.subtypeL‖₊ * ‖f‖₊ := mul_comm _ _

/-- `cₙ(T) ≤ dₙ(T')`: the preannihilator of a subspace `V ≤ E*` of dimension at most `n` has
codimension at most `n`, and on it `‖T x‖ ≤ ‖π_V ∘ T'‖ ‖x‖` by the Hahn–Banach theorem. -/
private theorem gelfandNumber_le_kolmogorovNumber_precomp (T : E →L[𝕜] F) (n : ℕ) :
    T.gelfandNumber n ≤
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  refine le_kolmogorovNumber_iff.mpr fun V hV ↦ ?_
  refine (T.gelfandNumber_le
    (V.rank_quotient_orthogonalBilin_le_of_le (topDualPairing 𝕜 E) hV)).trans ?_
  refine opNNNorm_le_bound _ _ fun x ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, coe_nnNorm]
  refine NormedSpace.norm_le_dual_bound 𝕜 _ (by positivity) fun f ↦ ?_
  -- Evaluation at `x ∈ V_⊥` vanishes on `V`, so it is bounded by the quotient norm modulo `V`.
  have hev : V ≤ (NormedSpace.inclusionInDoubleDual 𝕜 E x).ker := fun v hv ↦ by
    rw [LinearMap.mem_ker, coe_coe, NormedSpace.dual_def, ← topDualPairing_apply]
    exact Submodule.mem_orthogonalBilin.mp x.property v hv
  rw [comp_apply, Submodule.subtypeL_apply]
  calc ‖f (T x)‖ = ‖NormedSpace.inclusionInDoubleDual 𝕜 E x (precomp 𝕜 T f)‖ := by
        rw [NormedSpace.dual_def, precomp_apply, comp_apply]
    _ ≤ ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ *
          ‖(V.mkQL ∘L precomp 𝕜 T) f‖ :=
        V.norm_apply_le_norm_mul_norm_quotientMk _ hev _
    _ ≤ ‖x‖ * (‖V.mkQL ∘L precomp 𝕜 T‖ * ‖f‖) := by
        gcongr
        · exact NormedSpace.double_dual_bound 𝕜 E x
        · exact le_opNorm _ _
    _ = ‖V.mkQL ∘L precomp 𝕜 T‖ * ‖x‖ * ‖f‖ := by ring

/-- **Kolmogorov numbers of the dual operator.** Over `ℝ` or `ℂ`, the Kolmogorov numbers of the
dual operator `T' : F* → E*` are the Gelfand numbers of `T`: `dₙ(T') = cₙ(T)`. -/
theorem kolmogorovNumber_precomp (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n =
      T.gelfandNumber n :=
  le_antisymm (kolmogorovNumber_precomp_le T n) (gelfandNumber_le_kolmogorovNumber_precomp T n)

end ContinuousLinearMap
