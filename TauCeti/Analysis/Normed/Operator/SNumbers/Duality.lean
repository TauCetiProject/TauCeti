/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.Transpose
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.Compact.Basic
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
* Over `ℝ` or `ℂ`, `cₙ(T') = dₙ(T)` when `T` maps the closed unit ball to a totally bounded set,
  in particular when `T` is compact (Pietsch 1974, Theorem 6.3). By the previous item applied to
  `T'`, `cₙ(T') = dₙ(T'')`, so it suffices that `dₙ(T) ≤ dₙ(T'')`. A subspace `W` of the bidual
  `F**` of dimension at most `n` that nearly realises `dₙ(T'')` is pulled back into `F` by the
  principle of local reflexivity, applied to `W` together with the canonical images of a finite
  net of `T(B_E)`. Local reflexivity is stated for normed spaces, so here `F` is a normed space
  rather than a seminormed one.

No completeness of `E` or `F` is assumed.

For a matrix `A` acting between finite scalar `Lᵖ` products over `ℝ` or `ℂ`, the dual operator is
`Aᵀ` acting between the conjugate exponents. The second item then reads
`dₙ(A : ℓ_p → ℓ_q) = cₙ(Aᵀ : ℓ_{q'} → ℓ_{p'})` (Pinkus 1985, Chapter VI, Proposition 1.1 (c)).

## Main statements

* `ContinuousLinearMap.gelfandNumber_precomp_le`: `cₙ(T') ≤ dₙ(T)`.
* `ContinuousLinearMap.kolmogorovNumber_precomp`: `dₙ(T') = cₙ(T)`.
* `ContinuousLinearMap.gelfandNumber_precomp_of_totallyBounded`,
  `ContinuousLinearMap.gelfandNumber_precomp_of_isCompactOperator`: `cₙ(T') = dₙ(T)` when `T(B_E)`
  is totally bounded, in particular when `T` is compact.
* `TauCeti.kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose`,
  `TauCeti.gelfandNumber_matrixCLM_eq_kolmogorovNumber_transpose`: transposing a matrix and passing
  to the conjugate exponents exchanges its Kolmogorov and Gelfand numbers.

## References

* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. 51 (1974), Theorems 6.2
  and 6.3.
* A. Pietsch, *Operator Ideals*, North-Holland, 1980, Chapter 11.
* A. Pinkus, *n-Widths in Approximation Theory*, Springer, 1985, Chapter VI, Proposition 1.1.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorem 10.14.
-/

public section

open Metric Filter
open scoped NNReal Topology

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

section TotallyBounded

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The estimate behind `dₙ(T) ≤ dₙ(T'')` for `T(B_E)` totally bounded: if `dₙ(T'') < c` and
`δ > 0`, then `dₙ(T) ≤ δ + (1 + δ) c`. A subspace `W ≤ G**` of dimension at most `n` with
`‖π_W ∘ T''‖ < c` is pulled back into `G` by the principle of local reflexivity, applied to `W`
together with the canonical images of a finite `δ`-net of `T(B_E)`: the image `V ≤ G` of `W` has
dimension at most `n`, and every `T x` with `‖x‖ ≤ 1` lies within `δ + (1 + δ) c` of `V`. -/
private theorem kolmogorovNumber_le_add_mul_of_kolmogorovNumber_precomp_precomp_lt
    (T : E →L[𝕜] G) (hT : TotallyBounded ((T : E → G) '' closedBall 0 1)) {n : ℕ} {c : ℝ≥0}
    (hc : kolmogorovNumber (𝕜 := 𝕜) (E := StrongDual 𝕜 (StrongDual 𝕜 E))
      (F := StrongDual 𝕜 (StrongDual 𝕜 G)) (precomp 𝕜 (precomp 𝕜 T)) n < c)
    {δ : ℝ} (hδ : 0 < δ) : (T.kolmogorovNumber n : ℝ) ≤ δ + (1 + δ) * c := by
  let J := NormedSpace.inclusionInDoubleDual 𝕜 G
  -- A subspace `W` of the bidual nearly realising `dₙ(T'')`.
  obtain ⟨W, hW, hWT⟩ := exists_forall_exists_mem_norm_sub_lt_of_kolmogorovNumber_lt hc
  have : FiniteDimensional 𝕜 W :=
    Module.rank_lt_aleph0_iff.mp (hW.trans_lt Cardinal.natCast_lt_aleph0)
  -- A finite `δ`-net `t` of `T(B_E)`, and for each `y ∈ t` a vector of `W` within `c` of `J y`.
  obtain ⟨t, hts, htfin, hcover⟩ := finite_approx_of_totallyBounded hT δ hδ
  have hw : ∀ y ∈ t, ∃ w ∈ W, ‖J y - w‖ < c := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hts hy
    obtain ⟨w, hwW, hw⟩ := hWT (NormedSpace.inclusionInDoubleDual 𝕜 E x)
      ((NormedSpace.double_dual_bound 𝕜 E x).trans (mem_closedBall_zero_iff.mp hx))
    refine ⟨w, hwW, ?_⟩
    rwa [precomp_apply, precomp_precomp_inclusionInDoubleDual] at hw
  -- Local reflexivity on `U = W ⊔ span (J t)` gives `R : U → G` with `‖R u‖ ≤ (1 + δ) ‖u‖`
  -- inverting `J`. The ambient type of `U` is taken from `W`: a fresh type ascription of the
  -- bidual elaborates instances under which the subtype `U` finds no `AddCommGroup`.
  let U := W ⊔ Submodule.span 𝕜 (J '' t)
  have : FiniteDimensional 𝕜 U := by
    have := FiniteDimensional.span_of_finite 𝕜 (htfin.image J)
    exact Submodule.finiteDimensional_sup _ _
  obtain ⟨R, hR, -, hRJ⟩ :=
    U.subtypeₗᵢ.exists_continuousLinearMap_of_doubleDual_norm_le_mul ⊥ hδ
  -- The image `V` of `W` under `R` has dimension at most `n`.
  let V : Submodule 𝕜 G := (W.comap U.subtype).map (R : U →ₗ[𝕜] G)
  have hV : Module.rank 𝕜 V ≤ n := by
    have h := lift_rank_map_le (R : U →ₗ[𝕜] G) (W.comap U.subtype)
    rw [(Submodule.comapSubtypeEquivOfLe (le_sup_left : W ≤ U)).rank_eq] at h
    exact Cardinal.lift_le.mp (h.trans (by simpa using hW))
  refine (NNReal.coe_le_coe.mpr (T.kolmogorovNumber_le hV)).trans ?_
  rw [coe_nnNorm]
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  refine opNorm_le_of_unit_norm (by positivity) fun x hx ↦ ?_
  -- Each `T x` with `‖x‖ = 1` is within `δ` of some `y ∈ t`, which is within `(1 + δ) c` of `V`.
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp
    (hcover (Set.mem_image_of_mem T (mem_closedBall_zero_iff.mpr hx.le)))
  obtain ⟨w, hwW, hw⟩ := hw y hy
  let u₁ : U := ⟨J y, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_image_of_mem J hy))⟩
  let u₂ : U := ⟨w, Submodule.mem_sup_left hwW⟩
  have hRu₁ : R u₁ = y := hRJ u₁ y rfl
  have hRu₂ : R u₂ ∈ V := Submodule.mem_map_of_mem (p := W.comap U.subtype) hwW
  calc ‖(V.mkQL ∘L T) x‖ = infDist (T x) V := Submodule.norm_mkQL_apply V (T x)
    _ ≤ dist (T x) (R u₂) := infDist_le_dist_of_mem hRu₂
    _ ≤ dist (T x) y + dist y (R u₂) := dist_triangle _ _ _
    _ ≤ δ + (1 + δ) * c := by
      gcongr
      · exact (mem_ball.mp hxy).le
      · rw [dist_eq_norm, ← hRu₁, ← map_sub]
        refine (hR _).1.trans ?_
        gcongr
        exact hw.le

/-- `dₙ(T) ≤ dₙ(T'')` when `T` maps the closed unit ball to a totally bounded set. -/
private theorem kolmogorovNumber_le_kolmogorovNumber_precomp_precomp (T : E →L[𝕜] G)
    (hT : TotallyBounded ((T : E → G) '' closedBall 0 1)) (n : ℕ) :
    T.kolmogorovNumber n ≤ kolmogorovNumber (𝕜 := 𝕜) (E := StrongDual 𝕜 (StrongDual 𝕜 E))
      (F := StrongDual 𝕜 (StrongDual 𝕜 G)) (precomp 𝕜 (precomp 𝕜 T)) n := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  -- Let `δ → 0` in `dₙ(T) ≤ δ + (1 + δ) c`.
  have hlim : Tendsto (fun δ : ℝ ↦ δ + (1 + δ) * c) (𝓝[>] 0) (𝓝 (c : ℝ)) := by
    have hcont : Continuous fun δ : ℝ ↦ δ + (1 + δ) * c := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact_mod_cast ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun _ hδ ↦
    kolmogorovNumber_le_add_mul_of_kolmogorovNumber_precomp_precomp_lt T hT hc hδ)

/-- **Gelfand numbers of the dual of an operator with totally bounded image.** Over `ℝ` or `ℂ`, if
`T` maps the closed unit ball to a totally bounded set, the Gelfand numbers of the dual operator
`T' : G* → E*` are the Kolmogorov numbers of `T`: `cₙ(T') = dₙ(T)`. -/
theorem gelfandNumber_precomp_of_totallyBounded (T : E →L[𝕜] G)
    (hT : TotallyBounded ((T : E → G) '' closedBall 0 1)) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 E).gelfandNumber n =
      T.kolmogorovNumber n :=
  le_antisymm (gelfandNumber_precomp_le T n)
    ((kolmogorovNumber_le_kolmogorovNumber_precomp_precomp T hT n).trans_eq
      (kolmogorovNumber_precomp _ n))

/-- **Gelfand numbers of the dual of a compact operator.** Over `ℝ` or `ℂ`, the Gelfand numbers of
the dual `T' : G* → E*` of a compact operator `T` are its Kolmogorov numbers: `cₙ(T') = dₙ(T)`. -/
theorem gelfandNumber_precomp_of_isCompactOperator {T : E →L[𝕜] G} (hT : IsCompactOperator T)
    (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 G →L[𝕜] StrongDual 𝕜 E).gelfandNumber n =
      T.kolmogorovNumber n :=
  gelfandNumber_precomp_of_totallyBounded T (hT.totallyBounded_image_closedBall 1) n

end TotallyBounded

end ContinuousLinearMap

namespace TauCeti

open scoped ENNReal Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {p q p' q' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
  [p.HolderConjugate p'] [q.HolderConjugate q']

/-- **Transpose duality for widths.** For Hölder conjugate pairs `p, p'` and `q, q'`, the
Kolmogorov numbers of a matrix `A` acting from `PiLp p` to `PiLp q` are the Gelfand numbers of `Aᵀ`
acting from `PiLp q'` to `PiLp p'`. The endpoint exponents `1` and `∞` are included. -/
theorem kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose (A : Matrix m n 𝕜) (k : ℕ) :
    (matrixCLM p q A).kolmogorovNumber k = (matrixCLM q' p' Aᵀ).gelfandNumber k := by
  rw [← ContinuousLinearMap.kolmogorovNumber_precomp,
    ← ContinuousLinearMap.kolmogorovNumber_comp_linearIsometryEquiv _
      (PiLp.dualEquiv 𝕜 n p p') (PiLp.dualEquiv 𝕜 m q q').symm]
  congr 1
  ext1 x
  have h := PiLp.dualEquiv_comp_matrixCLM (p := q') (q := p') (p' := q) (q' := p) x Aᵀ
  rw [Matrix.transpose_transpose] at h
  simp [h]

/-- **Transpose duality for widths**, read from the Gelfand numbers: for Hölder conjugate pairs
`p, p'` and `q, q'`, the Gelfand numbers of a matrix `A` acting from `PiLp p` to `PiLp q` are the
Kolmogorov numbers of `Aᵀ` acting from `PiLp q'` to `PiLp p'`. -/
theorem gelfandNumber_matrixCLM_eq_kolmogorovNumber_transpose (A : Matrix m n 𝕜) (k : ℕ) :
    (matrixCLM p q A).gelfandNumber k = (matrixCLM q' p' Aᵀ).kolmogorovNumber k := by
  have : p'.HolderConjugate p := .symm
  have : q'.HolderConjugate q := .symm
  rw [kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose (p' := q) (q' := p),
    Matrix.transpose_transpose]

end TauCeti
