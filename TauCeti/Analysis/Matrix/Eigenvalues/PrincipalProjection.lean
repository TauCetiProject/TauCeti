/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Algebra.Order.BigOperators.Sum.UnitWeights
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The spectral projection of a Hermitian matrix above a threshold

Let `S` be a Hermitian matrix over `𝕜 = ℝ` or `ℂ` (any `RCLike` field), with eigenvalues `λᵢ`
and Mathlib's orthonormal eigenvector basis `vᵢ`. For a threshold `c`, the principal projection
`S.principalProjection c = cfc ((Set.Ici c).indicator 1) S` is the fixed-threshold spectral
projector `P_[c,∞)(S)` of the Hermitian functional calculus: the orthogonal projection
`∑_{c ≤ λᵢ} vᵢ vᵢᴴ` onto the sum of the eigenspaces of `S` for the eigenvalues at least `c`
(`Matrix.IsHermitian.toEuclideanLin_cfc_indicator`). It fixes every eigenvector of `S` whose
eigenvalue is at least `c` and annihilates every eigenvector whose eigenvalue is below `c`.

For positive semidefinite `S`, Ky Fan's trace inequality compares it with every star projection
`Q` of rank at most the number of eigenvalues at least `c`: `Re tr (Q S) ≤ Re tr (P S)` for
`P = S.principalProjection c`, and equality puts the range of `Q` inside that of `P`, `Q P = Q`.
Ky Fan's maximum principle for orthonormal families is
`LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`; the projection form here comes
with its equality case. In the eigenvector coordinates `Q` becomes a star projection `W` whose
diagonal entries have real parts `wᵢ ∈ [0, 1]` summing to `rank Q`, and `Re tr (Q S) = ∑ wᵢ λᵢ`,
so the inequality reduces to `Finset.sum_mul_add_sum_compl_le`. Equality forces `wᵢ = 0` whenever
`λᵢ < c`, and a star projection with a zero diagonal entry has a zero column there.

## Main definitions

* `Matrix.principalProjection S c`: the spectral projector `cfc ((Set.Ici c).indicator 1) S`,
  the orthogonal projection onto the sum of the eigenspaces of a Hermitian `S` for the eigenvalues
  at least `c`.

## Main statements

* `Matrix.IsHermitian.principalProjection_eq_conjStarAlgAut`: the principal projection is the
  diagonal `0`/`1` matrix of the eigenvalues at least `c`, conjugated by the eigenvector unitary.
* `Matrix.IsHermitian.principalProjection_mulVec_of_mulVec_eq_smul`: it fixes the eigenvectors of
  `S` with eigenvalue at least `c` and annihilates the others.
* `Matrix.isStarProjection_principalProjection`, `Matrix.principalProjection_mul_comm`,
  `Matrix.IsHermitian.rank_principalProjection`,
  `Matrix.IsHermitian.trace_principalProjection_mul`: it is an orthogonal projection commuting
  with `S`, its rank is the number of eigenvalues at least `c`, and `tr (P S)` is their sum.
* `Matrix.IsHermitian.principalProjection_eq_vecMulVec`,
  `Matrix.IsHermitian.card_filter_le_eigenvalues_eq_one`: if the eigenvectors for the eigenvalues
  at least `c` are the multiples of one unit eigenvector `θ`, the principal projection is `θ θᴴ`
  and exactly one eigenvalue is at least `c`.
* `IsStarProjection.re_trace_mul_le_re_trace_principalProjection_mul`,
  `IsStarProjection.mul_principalProjection_eq_of_re_trace_mul_le`: Ky Fan's inequality
  `Re tr (Q S) ≤ Re tr (P S)` for positive semidefinite `S` and star projections `Q` of rank at
  most the number of eigenvalues at least `c`, and its equality case `Q P = Q`.
-/

public section

open Finset Unitary
open scoped ComplexOrder

namespace Matrix

variable {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜] {S : Matrix κ κ 𝕜}

/-- The **principal projection** of a matrix `S` at the threshold `c`: the spectral projector
`cfc ((Set.Ici c).indicator 1) S` of the functional calculus. For Hermitian `S` it is the
orthogonal projection onto the sum of the eigenspaces of `S` for the eigenvalues at least `c`. -/
noncomputable def principalProjection (S : Matrix κ κ 𝕜) (c : ℝ) : Matrix κ κ 𝕜 :=
  cfc ((Set.Ici c).indicator 1) S

/-- Unfolds `principalProjection` to the functional calculus. -/
theorem principalProjection_def (S : Matrix κ κ 𝕜) (c : ℝ) :
    S.principalProjection c = cfc ((Set.Ici c).indicator 1) S := (rfl)

/-- The principal projection is an orthogonal projection. -/
theorem isStarProjection_principalProjection (S : Matrix κ κ 𝕜) (c : ℝ) :
    IsStarProjection (S.principalProjection c) :=
  TauCeti.isStarProjection_cfc_indicator S _

/-- The principal projection is self-adjoint. -/
@[simp]
theorem conjTranspose_principalProjection (S : Matrix κ κ 𝕜) (c : ℝ) :
    (S.principalProjection c)ᴴ = S.principalProjection c :=
  (S.isStarProjection_principalProjection c).isSelfAdjoint

/-- A real principal projection is symmetric. This is its self-adjointness in the simp-normal
form `ᵀ` of the conjugate transpose over `ℝ`. -/
@[simp]
theorem transpose_principalProjection (S : Matrix κ κ ℝ) (c : ℝ) :
    (S.principalProjection c)ᵀ = S.principalProjection c := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact S.conjTranspose_principalProjection c

/-- The principal projection is idempotent. -/
@[simp]
theorem principalProjection_mul_self (S : Matrix κ κ 𝕜) (c : ℝ) :
    S.principalProjection c * S.principalProjection c = S.principalProjection c :=
  (S.isStarProjection_principalProjection c).isIdempotentElem.eq

/-- The principal projection commutes with `S`. -/
theorem principalProjection_mul_comm (S : Matrix κ κ 𝕜) (c : ℝ) :
    S.principalProjection c * S = S * S.principalProjection c :=
  (Commute.cfc_real (Commute.refl S) _).eq

namespace IsHermitian

/-- The principal projection is the diagonal matrix with entry `1` at the eigenvalues at least
`c` and `0` elsewhere, conjugated by the unitary matrix of eigenvectors. -/
theorem principalProjection_eq_conjStarAlgAut (hS : S.IsHermitian) (c : ℝ) :
    S.principalProjection c =
      conjStarAlgAut 𝕜 _ hS.eigenvectorUnitary
        (diagonal fun i ↦ if c ≤ hS.eigenvalues i then 1 else 0) := by
  rw [principalProjection_def, hS.cfc_eq, IsHermitian.cfc]
  congr 2
  ext i
  simp only [Function.comp_apply, Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
  split_ifs <;> simp

/-- The principal projection at the threshold `c` fixes every eigenvector of `S` with eigenvalue
at least `c` and annihilates every eigenvector with eigenvalue below `c`. -/
theorem principalProjection_mulVec_of_mulVec_eq_smul (hS : S.IsHermitian) (c : ℝ) {μ : ℝ}
    {v : κ → 𝕜} (hv : S *ᵥ v = (μ : 𝕜) • v) :
    S.principalProjection c *ᵥ v = if c ≤ μ then v else 0 := by
  have h := congrArg WithLp.ofLp <| hS.toEuclideanLin_cfc_apply_of_apply_eq_smul
    ((Set.Ici c).indicator 1) (μ := μ) (x := WithLp.toLp 2 v) (by simp [hv])
  simp only [toLpLin_toLp, algebraMap_smul, WithLp.ofLp_smul] at h
  rw [principalProjection_def, h]
  by_cases hμ : c ≤ μ <;> simp [hμ]

/-- The trace of `P S`, for the principal projection `P` at the threshold `c`, is the sum of the
eigenvalues of `S` that are at least `c`, counted with multiplicity. -/
theorem trace_principalProjection_mul (hS : S.IsHermitian) (c : ℝ) :
    (S.principalProjection c * S).trace =
      ∑ i with c ≤ hS.eigenvalues i, (hS.eigenvalues i : 𝕜) := by
  rw [principalProjection_def, hS.cfc_mul, hS.trace_cfc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
  split_ifs <;> simp

/-- The rank of the principal projection at the threshold `c` is the number of eigenvalues of `S`
that are at least `c`, counted with multiplicity. -/
theorem rank_principalProjection (hS : S.IsHermitian) (c : ℝ) :
    (S.principalProjection c).rank = #{i | c ≤ hS.eigenvalues i} := by
  have h := Matrix.IsIdempotentElem.trace_eq_rank
    (S.isStarProjection_principalProjection c).isIdempotentElem
  rw [principalProjection_def, hS.trace_cfc, ← principalProjection_def] at h
  have h' : ∑ i, (((Set.Ici c).indicator 1 (hS.eigenvalues i) : ℝ) : 𝕜) =
      (#{i | c ≤ hS.eigenvalues i} : 𝕜) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
    split_ifs <;> simp
  exact_mod_cast h.symm.trans h'

/-- **A rank-one principal projection.** Let `θ` be a unit eigenvector of `S` for an eigenvalue
`γ ≥ c`, and suppose that every eigenvector of `S` for an eigenvalue at least `c` is a multiple
of `θ`. Then the principal projection of `S` at the threshold `c` is the orthogonal projection
`θ θᴴ` onto the line through `θ`. -/
theorem principalProjection_eq_vecMulVec (hS : S.IsHermitian) {c γ : ℝ}
    {θ : EuclideanSpace 𝕜 κ} (hθ : ‖θ‖ = 1) (hγ : toEuclideanLin S θ = (γ : 𝕜) • θ)
    (hcγ : c ≤ γ)
    (h : ∀ μ : ℝ, c ≤ μ → ∀ v, toEuclideanLin S v = (μ : 𝕜) • v → v ∈ 𝕜 ∙ θ) :
    S.principalProjection c = vecMulVec ⇑θ (star ⇑θ) := by
  have hsub : Module.End.pointSpectralSubspace (toEuclideanLin S) (Set.Ici c) = 𝕜 ∙ θ := by
    rw [Module.End.pointSpectralSubspace_eq_iSup]
    refine le_antisymm (iSup₂_le fun μ hμ v hv ↦ h μ hμ v (Module.End.mem_eigenspace_iff.1 hv))
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem (Set.mem_Ici.2 hcγ)
      (Module.End.mem_eigenspace_iff.2 hγ))
  have hproj : ∀ (K : Submodule 𝕜 (EuclideanSpace 𝕜 κ)) [K.HasOrthogonalProjection],
      K = 𝕜 ∙ θ → (K.starProjection : EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ) =
        (InnerProductSpace.rankOne 𝕜 θ θ : EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ) := by
    rintro K _ rfl
    ext1 w
    simp [Submodule.starProjection_unit_singleton 𝕜 hθ]
  apply toEuclideanLin.injective
  rw [← InnerProductSpace.symm_toEuclideanLin_rankOne, LinearEquiv.apply_symm_apply,
    principalProjection_def, hS.toEuclideanLin_cfc_indicator, hproj _ hsub]

/-- If `θ` is a nonzero eigenvector of `S` for an eigenvalue `γ ≥ c`, and every eigenvector of
`S` for an eigenvalue at least `c` is a multiple of `θ`, then exactly one eigenvalue of `S`,
counted with multiplicity, is at least `c`. -/
theorem card_filter_le_eigenvalues_eq_one (hS : S.IsHermitian) {c γ : ℝ}
    {θ : EuclideanSpace 𝕜 κ} (hθ : θ ≠ 0) (hγ : toEuclideanLin S θ = (γ : 𝕜) • θ)
    (hcγ : c ≤ γ)
    (h : ∀ μ : ℝ, c ≤ μ → ∀ v, toEuclideanLin S v = (μ : 𝕜) • v → v ∈ 𝕜 ∙ θ) :
    #{i | c ≤ hS.eigenvalues i} = 1 := by
  -- Normalize `θ`, which changes neither the eigenvalue equation nor the line it spans.
  have hr : ((‖θ‖⁻¹ : ℝ) : 𝕜) ≠ 0 := by simpa using hθ
  set θ₁ := ((‖θ‖⁻¹ : ℝ) : 𝕜) • θ
  have hθ₁ : ‖θ₁‖ = 1 := by simp [θ₁, norm_smul, hθ]
  have hγ₁ : toEuclideanLin S θ₁ = (γ : 𝕜) • θ₁ := by rw [map_smul, hγ, smul_comm]
  have hspan : 𝕜 ∙ θ₁ = 𝕜 ∙ θ := Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hr) θ
  have htr := Matrix.IsIdempotentElem.trace_eq_rank
    (S.isStarProjection_principalProjection c).isIdempotentElem
  rw [hS.rank_principalProjection,
    hS.principalProjection_eq_vecMulVec hθ₁ hγ₁ hcγ (hspan ▸ h), trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hθ₁,
    RCLike.ofReal_one, one_pow] at htr
  exact_mod_cast htr.symm

end IsHermitian

/-- Ky Fan's inequality for the principal projection, with the room to spare: in the eigenvector
coordinates `W` of a star projection `Q` of rank at most the number of eigenvalues at least `c`,
`Re tr (Q S) + ∑_{λᵢ < c} (c' - λᵢ) Re Wᵢᵢ ≤ Re tr (P S)` with `c' = max c 0`. -/
private theorem PosSemidef.exists_re_trace_mul_add_le (hS : S.PosSemidef) (c : ℝ)
    {Q : Matrix κ κ 𝕜} (hQ : IsStarProjection Q)
    (hrank : Q.rank ≤ #{i | c ≤ hS.isHermitian.eigenvalues i}) :
    ∃ W : Matrix κ κ 𝕜, IsStarProjection W ∧
      Q = conjStarAlgAut 𝕜 _ hS.isHermitian.eigenvectorUnitary W ∧
      RCLike.re (Q * S).trace + ∑ i with ¬c ≤ hS.isHermitian.eigenvalues i,
        (max c 0 - hS.isHermitian.eigenvalues i) * RCLike.re (W i i) ≤
        RCLike.re (S.principalProjection c * S).trace := by
  set hS' := hS.isHermitian
  have hX := hS'.spectral_theorem
  obtain ⟨W, rfl⟩ : ∃ W, Q = conjStarAlgAut 𝕜 _ hS'.eigenvectorUnitary W :=
    ⟨_, ((conjStarAlgAut 𝕜 _ hS'.eigenvectorUnitary).apply_symm_apply Q).symm⟩
  have hW : IsStarProjection W := by
    simpa only [StarAlgEquiv.symm_apply_apply] using
      hQ.map (conjStarAlgAut 𝕜 _ hS'.eigenvectorUnitary).symm
  refine ⟨W, hW, rfl, ?_⟩
  have htr : RCLike.re (conjStarAlgAut 𝕜 _ hS'.eigenvectorUnitary W * S).trace =
      ∑ i, RCLike.re (W i i) * hS'.eigenvalues i := by
    conv_lhs => arg 2; arg 1; arg 2; rw [hX]
    rw [← map_mul, trace_map', trace_mul_diagonal, map_sum]
    simp only [Function.comp_apply, RCLike.re_mul_ofReal]
  have hsum : ∑ i, RCLike.re (W i i) ≤ #{i | c ≤ hS'.eigenvalues i} := by
    have h := congrArg RCLike.re (Matrix.IsIdempotentElem.trace_eq_rank hQ.isIdempotentElem)
    rw [trace_map', RCLike.natCast_re] at h
    simp only [Matrix.trace, Matrix.diag_apply, map_sum] at h
    rw [h]
    exact_mod_cast hrank
  rw [htr, hS'.trace_principalProjection_mul, map_sum, ← Finset.compl_filter]
  simp only [RCLike.ofReal_re]
  refine Finset.sum_mul_add_sum_compl_le (le_max_right c 0)
    (fun i hi ↦ max_le (Finset.mem_filter.1 hi).2 (hS.eigenvalues_nonneg i))
    (fun i _ ↦ ?_) hsum
  have h := (RCLike.nonneg_iff.1 (hW.one_sub.diag_nonneg i)).1
  rw [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, RCLike.one_re] at h
  linarith

/-- **Ky Fan's inequality** for the principal projection `P` of a positive semidefinite `S` at the
threshold `c`: a star projection `Q` of rank at most the number of eigenvalues of `S` that are at
least `c` has `Re tr (Q S) ≤ Re tr (P S)`. -/
theorem _root_.IsStarProjection.re_trace_mul_le_re_trace_principalProjection_mul
    {Q : Matrix κ κ 𝕜} (hQ : IsStarProjection Q) (hS : S.PosSemidef) {c : ℝ}
    (hrank : Q.rank ≤ #{i | c ≤ hS.isHermitian.eigenvalues i}) :
    RCLike.re (Q * S).trace ≤ RCLike.re (S.principalProjection c * S).trace := by
  obtain ⟨W, hW, -, h⟩ := hS.exists_re_trace_mul_add_le c hQ hrank
  refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)) h
  have hi := Finset.mem_filter.1 hi
  exact mul_nonneg (sub_nonneg.2 ((not_le.1 hi.2).le.trans (le_max_left c 0)))
    (RCLike.nonneg_iff.1 (hW.diag_nonneg i)).1

/-- **The equality case of Ky Fan's inequality** for the principal projection `P` of a positive
semidefinite `S` at the threshold `c`: a star projection `Q` of rank at most the number of
eigenvalues of `S` that are at least `c`, with `Re tr (P S) ≤ Re tr (Q S)`, has its range inside
that of `P`: `Q P = Q`. -/
theorem _root_.IsStarProjection.mul_principalProjection_eq_of_re_trace_mul_le
    {Q : Matrix κ κ 𝕜} (hQ : IsStarProjection Q) (hS : S.PosSemidef) {c : ℝ}
    (hrank : Q.rank ≤ #{i | c ≤ hS.isHermitian.eigenvalues i})
    (htr : RCLike.re (S.principalProjection c * S).trace ≤ RCLike.re (Q * S).trace) :
    Q * S.principalProjection c = Q := by
  set hS' := hS.isHermitian
  obtain ⟨W, hW, hQW, h⟩ := hS.exists_re_trace_mul_add_le c hQ hrank
  subst hQW
  have hterm (i : κ) (hi : i ∈ ({i | ¬c ≤ hS'.eigenvalues i} : Finset κ)) :
      0 ≤ (max c 0 - hS'.eigenvalues i) * RCLike.re (W i i) :=
    mul_nonneg (sub_nonneg.2 ((not_le.1 (Finset.mem_filter.1 hi).2).le.trans (le_max_left c 0)))
      (RCLike.nonneg_iff.1 (hW.diag_nonneg i)).1
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1
    (le_antisymm (by linarith) (Finset.sum_nonneg hterm))
  -- A star projection is positive semidefinite, so a zero diagonal entry has a zero column.
  have hWpsd : W.PosSemidef := by
    have hWW : Wᴴ * W = W := isStarProjection_iff_star_mul_self_eq_self.1 hW
    simpa only [hWW] using posSemidef_conjTranspose_mul_self W
  have hcol (i j : κ) (hi : ¬c ≤ hS'.eigenvalues i) : W j i = 0 := by
    refine hWpsd.eq_zero_of_apply_self_eq_zero_right ?_
    have him := (RCLike.nonneg_iff.1 (hW.diag_nonneg i)).2
    rcases mul_eq_zero.1 (hzero i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)) with h | h
    · linarith [not_le.1 hi, le_max_left c 0]
    · exact RCLike.ext (by simpa using h) (by simpa using him)
  have hWD : W * diagonal (fun i ↦ if c ≤ hS'.eigenvalues i then 1 else 0) = W := by
    ext j i
    rw [mul_diagonal]
    split_ifs with hi
    · exact mul_one _
    · rw [hcol i j hi, zero_mul]
  rw [hS'.principalProjection_eq_conjStarAlgAut, ← map_mul, hWD]

end Matrix
