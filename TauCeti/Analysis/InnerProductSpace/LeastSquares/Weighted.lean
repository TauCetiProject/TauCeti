/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.OrthogonalTranslate
import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Projection

/-!
# Weighted least squares and the oblique projection along `S (Lᗮ)`

For a subspace `L` of an inner product space `F` and a symmetric or positive endomorphism
`S : F →ₗ[𝕜] F`, this file develops the oblique projection `Q = L.projection (Submodule.map S Lᗮ) h`
onto `L` along `S (Lᗮ)` and its weighted least-squares properties.

## Main results

* **Complementarity and intertwining.** For every positive `S`, `L` and `S (Lᗮ)` are disjoint
  (`LinearMap.IsPositive.disjoint_map_orthogonal`), and in finite dimension they are complementary
  iff `Disjoint Lᗮ S.ker` (`LinearMap.IsPositive.isCompl_map_orthogonal_iff`), holding in
  particular for every positive injective `S`
  (`LinearMap.IsPositive.isCompl_map_orthogonal_of_injective`). For symmetric `S`, every `a`
  admits a vector `b` with `b - a ∈ Lᗮ`, `S b = Q (S a)`, and `⟪a, Q y⟫ = ⟪b, y⟫` for all `y`
  (`LinearMap.IsSymmetric.exists_sub_mem_orthogonal_inner_projection_eq`); in finite dimension
  `Q ∘ₗ S = S ∘ₗ Q†` (`LinearMap.IsSymmetric.projection_comp_eq_comp_adjoint_projection`),
  `S (Q† a) ∈ L` (`LinearMap.IsSymmetric.apply_adjoint_projection_mem`), `b = Q† a` uniquely
  solves `b - a ∈ Lᗮ ∧ S b ∈ L`
  (`LinearMap.IsSymmetric.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection`), and
  `Q = L.starProjection` iff `L ∈ Module.End.invtSubmodule S`
  (`LinearMap.IsSymmetric.projection_eq_starProjection_iff_mem_invtSubmodule`, specializing to
  `S = c • id` in `LinearMap.projection_smul_id_eq_starProjection`). For maps `A, B` agreeing on
  `L`, `B S B†` splits as `(A Q) S (A Q)† + (B - A Q) S (B - A Q)†`
  (`LinearMap.IsSymmetric.comp_comp_adjoint_eq_add_of_eqOn`), with equality iff `B = A Q` when `S`
  is positive (`LinearMap.IsPositive.comp_comp_adjoint_eq_iff_of_eqOn`).
* **`S⁻¹`-orthogonality and weighted minimization.** For `Sinv ∘ₗ S = id`, `Q` satisfies
  `Sinv ∘ₗ Q = Q† ∘ₗ Sinv` (`LinearMap.IsSymmetric.comp_projection_eq_adjoint_projection_comp`),
  is self-adjoint for `⟪·, Sinv ·⟫` (`LinearMap.IsSymmetric.inner_projection_apply_eq`), is
  characterized as the `S⁻¹`-orthogonal projection onto `L`
  (`LinearMap.eq_projection_iff_mem_and_forall_inner_apply_sub_eq_zero`), satisfies weighted
  Pythagoras (`LinearMap.IsSymmetric.inner_sub_apply_sub_eq_add`), and over `ℝ` for positive `S`
  uniquely minimizes `m ↦ ⟪y - m, Sinv (y - m)⟫` on `L`
  (`LinearMap.IsPositive.isLeast_image_inner_sub_apply_sub`,
  `LinearMap.IsPositive.inner_sub_apply_sub_le_iff_eq_projection`); more generally, for any
  positive `W` with `Disjoint L W.ker`, `m ↦ ⟪y - m, W (y - m)⟫` has a unique minimizer on `L`
  (`LinearMap.IsPositive.existsUnique_min_inner_sub_apply_sub`).
* **Design formulas and weighted normal equations.** For a design `X : E →ₗ[𝕜] F`,
  `Q = X ∘ₗ T ∘ₗ X† ∘ₗ Sinv` and `Q† = Sinv ∘ₗ X ∘ₗ T ∘ₗ X†` when `T ∘ₗ X† ∘ₗ Sinv ∘ₗ X = id`
  (`LinearMap.projection_range_eq_of_comp_eq_id`,
  `LinearMap.IsSymmetric.adjoint_projection_range_eq_of_comp_eq_id`), specializing to
  `Q = X (X† S⁻¹ X)⁻¹ X† S⁻¹` (`LinearMap.IsPositive.projection_range_eq_ringInverse`). Over `ℝ`,
  for `X` of any rank, `b` minimizes `b' ↦ ⟪y - X b', Sinv (y - X b')⟫` iff `X b = Q y`
  (`LinearMap.IsPositive.forall_inner_sub_apply_le_iff_apply_eq_projection`), and for any positive
  weight `W` (not necessarily invertible), `b` minimizes `b' ↦ ⟪y - X b', W (y - X b')⟫` iff
  `X† (W (X b)) = X† (W y)`
  (`LinearMap.IsPositive.forall_inner_sub_apply_le_iff_adjoint_apply`), with unique solution
  `T (X† (W y))` when `T ∘ₗ X† ∘ₗ W ∘ₗ X = id`
  (`LinearMap.IsPositive.forall_inner_sub_apply_le_iff_eq_of_comp_eq_id`) and
  `(X† S⁻¹ X)⁻¹ X† S⁻¹ y` when `S` and `X` are injective
  (`LinearMap.IsPositive.forall_inner_sub_apply_le_iff_eq_ringInverse`).

## References

* A. C. Aitken, *On least squares and linear combination of observations*, Proceedings of the
  Royal Society of Edinburgh 55 (1935), 42–48.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, Sections 21.3 and
  21.6.1, pp. 363–364 and 376–377.
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace RealInnerProductSpace

namespace LinearMap

/-! ### Complementarity and the oblique projection along `S (Lᗮ)` -/

section ObliqueProjection

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- For any positive operator `S` and any subspace `L`, `L` and `S (Lᗮ)` are disjoint. No
finite-dimensionality or invertibility of `S` is required. -/
theorem IsPositive.disjoint_map_orthogonal {S : F →ₗ[𝕜] F} (hS : S.IsPositive)
    (L : Submodule 𝕜 F) : Disjoint L (Submodule.map S Lᗮ) := by
  rw [Submodule.disjoint_def]
  rintro x hxL ⟨v, hv, rfl⟩
  exact hS.apply_eq_zero_of_inner_map_self_eq_zero (Submodule.inner_right_of_mem_orthogonal hxL hv)

/-- In finite dimension, if `L` and `S (Lᗮ)` are complementary, then `Lᗮ` meets `ker S` only in
zero. No symmetry or positivity of `S` is required. -/
theorem disjoint_orthogonal_ker_of_isCompl_map_orthogonal [FiniteDimensional 𝕜 F]
    {S : F →ₗ[𝕜] F} {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) :
    Disjoint Lᗮ S.ker := by
  have hrank := S.finrank_map_add_finrank_inf_ker Lᗮ
  have hcompl := Submodule.finrank_add_eq_of_isCompl h
  have horth := L.finrank_add_finrank_orthogonal
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

/-- For positive `S` on a finite-dimensional inner product space, `L` and `S (Lᗮ)` are
complementary iff `Lᗮ` meets `ker S` only in zero. -/
theorem IsPositive.isCompl_map_orthogonal_iff [FiniteDimensional 𝕜 F] {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (L : Submodule 𝕜 F) :
    IsCompl L (Submodule.map S Lᗮ) ↔ Disjoint Lᗮ S.ker := by
  refine ⟨disjoint_orthogonal_ker_of_isCompl_map_orthogonal, fun hdisj ↦ ?_⟩
  have hrank := S.finrank_map_add_finrank_inf_ker Lᗮ
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hrank
  exact (Submodule.isCompl_iff_disjoint L (Submodule.map S Lᗮ)
    (by rw [hrank, L.finrank_add_finrank_orthogonal])).mpr (hS.disjoint_map_orthogonal L)

/-- For positive injective `S` on a finite-dimensional space, `L` and `S (Lᗮ)` are
complementary. -/
theorem IsPositive.isCompl_map_orthogonal_of_injective [FiniteDimensional 𝕜 F] {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (hS_inj : Function.Injective S) (L : Submodule 𝕜 F) :
    IsCompl L (Submodule.map S Lᗮ) :=
  (hS.isCompl_map_orthogonal_iff L).mpr
    (by rw [LinearMap.ker_eq_bot.mpr hS_inj]; exact disjoint_bot_right)

/-- For symmetric `S` and `Q` the projection onto `L` along `S (Lᗮ)`, every `a : F` admits a
vector `b` with `b - a ∈ Lᗮ`, `S b = Q (S a)`, and `⟪a, Q y⟫ = ⟪b, y⟫` for all `y : F`. No
completeness or finite-dimensionality is required. -/
theorem IsSymmetric.exists_sub_mem_orthogonal_inner_projection_eq {S : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) (a : F) :
    ∃ b : F, b - a ∈ Lᗮ ∧ S b = L.projection (Submodule.map S Lᗮ) h (S a) ∧
      ∀ y : F, ⟪a, L.projection (Submodule.map S Lᗮ) h y⟫_𝕜 = ⟪b, y⟫_𝕜 := by
  set Q := L.projection (Submodule.map S Lᗮ) h
  rcases Submodule.sub_projection_mem h (S a) with ⟨w, hw, hEq⟩
  have hSb : S (a - w) = Q (S a) := by rw [map_sub, hEq, sub_sub_cancel]
  refine ⟨a - w, by simpa using Lᗮ.neg_mem hw, hSb, fun y ↦ ?_⟩
  rcases Submodule.sub_projection_mem h y with ⟨v, hv, hyEq⟩
  have h1 : ⟪a - w, Q y⟫_𝕜 = ⟪a, Q y⟫_𝕜 := by
    rw [inner_sub_left, Submodule.inner_left_of_mem_orthogonal (Submodule.projection_apply_mem h y)
      hw, sub_zero]
  have h2 : ⟪a - w, S v⟫_𝕜 = 0 := by
    rw [← hS, hSb]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.projection_apply_mem h (S a)) hv
  rw [← h1]
  conv_rhs => rw [← sub_add_cancel y (Q y), ← hyEq, inner_add_right, h2, zero_add]

/-- **When oblique projection coincides with orthogonal projection.** For symmetric `S` and `Q`
the projection onto `L` along `S (Lᗮ)`, `Q = P_L` iff `S` maps `L` into `L`. -/
theorem IsSymmetric.projection_eq_starProjection_iff_mem_invtSubmodule {S : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) {L : Submodule 𝕜 F} [L.HasOrthogonalProjection]
    (h : IsCompl L (Submodule.map S Lᗮ)) :
    L.projection (Submodule.map S Lᗮ) h = L.starProjection.toLinearMap ↔
      L ∈ Module.End.invtSubmodule S := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨fun hQ m hm ↦ ?_, fun hinv ↦ LinearMap.ext fun y ↦ ?_⟩
  · suffices S m ∈ Lᗮᗮ by rwa [L.orthogonal_orthogonal] at this
    rw [Submodule.mem_orthogonal]; intro v hv; rw [← hS v m]
    exact Submodule.inner_left_of_mem_orthogonal hm (L.starProjection_apply_eq_zero_iff.mp <| by
      simpa [hQ] using Submodule.projection_apply_of_mem_right h (Submodule.mem_map_of_mem hv))
  · refine (L.eq_starProjection_of_mem_orthogonal (Submodule.projection_apply_mem h y) ?_).symm
    rcases Submodule.sub_projection_mem h y with ⟨v, hv, hEq⟩
    rw [← hEq, Submodule.mem_orthogonal]; intro m hm; rw [← hS m v]
    exact Submodule.inner_right_of_mem_orthogonal (hinv m hm) hv

/-- For `S = c • id`, the oblique projection onto `L` along `S (Lᗮ)` is `L.starProjection`. -/
theorem projection_smul_id_eq_starProjection {c : 𝕜} (L : Submodule 𝕜 F)
    [L.HasOrthogonalProjection] (h : IsCompl L (Submodule.map (c • LinearMap.id) Lᗮ)) :
    L.projection (Submodule.map (c • LinearMap.id) Lᗮ) h = L.starProjection.toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  rcases Submodule.sub_projection_mem h y with ⟨v, hv, hEq⟩
  exact (L.eq_starProjection_of_mem_orthogonal
    (Submodule.projection_apply_mem h y) (hEq ▸ Lᗮ.smul_mem c hv)).symm

section FiniteDimensional

variable [FiniteDimensional 𝕜 F]

/-- **Intertwining identity `Q S = S Q†`.** For symmetric `S` and `Q` the projection onto `L`
along `S (Lᗮ)`, `Q ∘ₗ S = S ∘ₗ Q†`. -/
theorem IsSymmetric.projection_comp_eq_comp_adjoint_projection {S : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) :
    L.projection (Submodule.map S Lᗮ) h ∘ₗ S =
      S ∘ₗ (L.projection (Submodule.map S Lᗮ) h).adjoint := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨b, -, hSb, hinner⟩ := hS.exists_sub_mem_orthogonal_inner_projection_eq h a
  have hQadj : (L.projection (Submodule.map S Lᗮ) h).adjoint a = b :=
    ext_inner_right 𝕜 fun y ↦ (adjoint_inner_left _ _ _).trans (hinner y)
  simp only [comp_apply, hQadj, hSb]

/-- For symmetric `S` and `Q` the projection onto `L` along `S (Lᗮ)`, `S (Q† a) ∈ L`. -/
theorem IsSymmetric.apply_adjoint_projection_mem {S : F →ₗ[𝕜] F} (hS : S.IsSymmetric)
    {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) (a : F) :
    S ((L.projection (Submodule.map S Lᗮ) h).adjoint a) ∈ L := by
  rw [← comp_apply, ← hS.projection_comp_eq_comp_adjoint_projection h, comp_apply]
  exact Submodule.projection_apply_mem h (S a)

/-- **Identification of the Aitken vector `b₀ = Q† a`.** For symmetric `S` and `Q` the projection
onto `L` along `S (Lᗮ)`, `b - a ∈ Lᗮ ∧ S b ∈ L` iff `b = Q† a`. -/
theorem IsSymmetric.sub_mem_orthogonal_and_apply_mem_iff_eq_adjoint_projection {S : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) (a b : F) :
    (b - a ∈ Lᗮ ∧ S b ∈ L) ↔ b = (L.projection (Submodule.map S Lᗮ) h).adjoint a := by
  have hQ₁ := adjoint_projection_sub_mem_orthogonal h a
  have hQ₂ := hS.apply_adjoint_projection_mem h a
  refine ⟨fun ⟨hb₁, hb₂⟩ ↦ ?_, fun hb ↦ hb ▸ ⟨hQ₁, hQ₂⟩⟩
  have hdL : b - (L.projection (Submodule.map S Lᗮ) h).adjoint a ∈ Lᗮ := by
    simpa using Lᗮ.sub_mem hb₁ hQ₁
  have hSd : S (b - (L.projection (Submodule.map S Lᗮ) h).adjoint a) = 0 :=
    Submodule.disjoint_def.mp h.disjoint _ (by rw [map_sub]; exact L.sub_mem hb₂ hQ₂)
      (Submodule.mem_map_of_mem hdL)
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp
    (disjoint_orthogonal_ker_of_isCompl_map_orthogonal h) _ hdL hSd)

/-- **Operator splitting along `Q`.** For symmetric `S`, `Q` the projection onto `L` along
`S (Lᗮ)`, and maps `A, B : F →ₗ[𝕜] G` agreeing on `L`,
`B S B† = (A Q) S (A Q)† + (B - A Q) S (B - A Q)†`. -/
theorem IsSymmetric.comp_comp_adjoint_eq_add_of_eqOn {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G] {S : F →ₗ[𝕜] F} (hS : S.IsSymmetric)
    {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) {A B : F →ₗ[𝕜] G}
    (hAB : Set.EqOn B A L) :
    B ∘ₗ S ∘ₗ B.adjoint =
      (A ∘ₗ L.projection (Submodule.map S Lᗮ) h) ∘ₗ S ∘ₗ
          (A ∘ₗ L.projection (Submodule.map S Lᗮ) h).adjoint +
        (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) h) ∘ₗ S ∘ₗ
          (B - A ∘ₗ L.projection (Submodule.map S Lᗮ) h).adjoint := by
  set Q := L.projection (Submodule.map S Lᗮ) h
  set C := B - A ∘ₗ Q
  have h1 : (A ∘ₗ Q) ∘ₗ S ∘ₗ C.adjoint = 0 := LinearMap.ext fun g ↦ by
    simp only [comp_apply, LinearMap.zero_apply]
    rw [Submodule.projection_apply_of_mem_right h
      (Submodule.mem_map_of_mem (adjoint_sub_comp_projection_mem_orthogonal h hAB g)), map_zero]
  have h2 : C ∘ₗ S ∘ₗ (A ∘ₗ Q).adjoint = 0 := by
    simpa only [adjoint_comp, adjoint_adjoint, hS.adjoint_eq, map_zero, comp_assoc] using
      congrArg LinearMap.adjoint h1
  conv_lhs => rw [show B = A ∘ₗ Q + C from (add_sub_cancel (A ∘ₗ Q) B).symm]
  simp only [map_add, add_comp, comp_add, comp_assoc]
  rw [show A ∘ₗ Q ∘ₗ S ∘ₗ C.adjoint = 0 by simpa [comp_assoc] using h1, h2, add_zero, zero_add]

/-- **Equality case of the operator splitting along `Q`.** For positive `S` with
`IsCompl L (Submodule.map S Lᗮ)` and maps `A, B : F →ₗ[𝕜] G` agreeing on `L`,
`B S B† = (A Q) S (A Q)†` iff `B = A Q`. -/
theorem IsPositive.comp_comp_adjoint_eq_iff_of_eqOn {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G] {S : F →ₗ[𝕜] F} (hS : S.IsPositive)
    {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ)) {A B : F →ₗ[𝕜] G}
    (hAB : Set.EqOn B A L) :
    B ∘ₗ S ∘ₗ B.adjoint =
        (A ∘ₗ L.projection (Submodule.map S Lᗮ) h) ∘ₗ S ∘ₗ
          (A ∘ₗ L.projection (Submodule.map S Lᗮ) h).adjoint ↔
      B = A ∘ₗ L.projection (Submodule.map S Lᗮ) h := by
  set Q := L.projection (Submodule.map S Lᗮ) h
  rw [hS.isSymmetric.comp_comp_adjoint_eq_add_of_eqOn h hAB, add_eq_left]
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ by rw [hEq, sub_self, zero_comp]⟩
  have hCadj : (B - A ∘ₗ Q).adjoint = 0 := LinearMap.ext fun g ↦ by
    have hg : ⟪S ((B - A ∘ₗ Q).adjoint g), (B - A ∘ₗ Q).adjoint g⟫_𝕜 = 0 := by
      have hg' := LinearMap.congr_fun h0 g
      simp only [comp_apply, LinearMap.zero_apply] at hg'
      rw [adjoint_inner_right, hg', inner_zero_left]
    exact Submodule.disjoint_def.mp (disjoint_orthogonal_ker_of_isCompl_map_orthogonal h) _
      (adjoint_sub_comp_projection_mem_orthogonal h hAB g)
      (hS.apply_eq_zero_of_inner_map_self_eq_zero hg)
  exact sub_eq_zero.mp (by
    simpa only [adjoint_adjoint, map_zero] using congrArg LinearMap.adjoint hCadj)

end FiniteDimensional

end ObliqueProjection

/-! ### `S⁻¹`-orthogonality and weighted quadratic minimization -/

section WeightedProjection

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- If `S` is symmetric with left inverse `Sinv`, then `Sinv ∘ₗ Q = Q† ∘ₗ Sinv`. -/
theorem IsSymmetric.comp_projection_eq_adjoint_projection_comp {S Sinv : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F}
    (h : IsCompl L (Submodule.map S Lᗮ)) :
    Sinv ∘ₗ L.projection (Submodule.map S Lᗮ) h =
      (L.projection (Submodule.map S Lᗮ) h).adjoint ∘ₗ Sinv := by
  calc
    Sinv ∘ₗ L.projection (Submodule.map S Lᗮ) h
        = Sinv ∘ₗ (L.projection (Submodule.map S Lᗮ) h ∘ₗ S) ∘ₗ Sinv := by
            simp only [comp_assoc, (LinearMap.comp_eq_id_comm 𝕜 F).mp hSinv, comp_id]
    _ = (L.projection (Submodule.map S Lᗮ) h).adjoint ∘ₗ Sinv := by
          rw [hS.projection_comp_eq_comp_adjoint_projection h, ← comp_assoc, ← comp_assoc,
            hSinv, id_comp]

/-- `Q` is self-adjoint for the weighted inner product `(u, v) ↦ ⟪u, Sinv v⟫`. -/
theorem IsSymmetric.inner_projection_apply_eq {S Sinv : F →ₗ[𝕜] F} (hS : S.IsSymmetric)
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ))
    (u v : F) :
    ⟪L.projection (Submodule.map S Lᗮ) h u, Sinv v⟫_𝕜 =
      ⟪u, Sinv (L.projection (Submodule.map S Lᗮ) h v)⟫_𝕜 := by
  rw [← adjoint_inner_right, ← comp_apply, ← hS.comp_projection_eq_adjoint_projection_comp hSinv h,
    comp_apply]

/-- **Characterization of `Q` as the `S⁻¹`-orthogonal projection onto `L`.** `m₀ = Q y` iff
`m₀ ∈ L` and `y - m₀` is `S⁻¹`-orthogonal to every vector in `L`. -/
theorem eq_projection_iff_mem_and_forall_inner_apply_sub_eq_zero {S Sinv : F →ₗ[𝕜] F}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ))
    (y m₀ : F) :
    m₀ = L.projection (Submodule.map S Lᗮ) h y ↔
      m₀ ∈ L ∧ ∀ m ∈ L, ⟪m, Sinv (y - m₀)⟫_𝕜 = 0 := by
  refine ⟨fun hm₀ ↦ ?_, fun ⟨hm₀, horth⟩ ↦ ?_⟩
  · subst hm₀; refine ⟨Submodule.projection_apply_mem h y, fun m hm ↦ ?_⟩
    rcases Submodule.sub_projection_mem h y with ⟨v, hv, hEq⟩
    rw [← hEq, ← comp_apply, hSinv, id_apply]
    exact Submodule.inner_right_of_mem_orthogonal hm hv
  · exact (Submodule.projection_apply_eq_of_mem_of_sub_mem h hm₀
      ⟨Sinv (y - m₀), (Submodule.mem_orthogonal L _).mpr horth,
        LinearMap.congr_fun ((LinearMap.comp_eq_id_comm 𝕜 F).mp hSinv) (y - m₀)⟩).symm

/-- **Weighted Pythagorean decomposition for `Q`.** For symmetric `S` with left inverse `Sinv`,
every `y : F`, and `m ∈ L`,
`⟪y - m, Sinv (y - m)⟫ = ⟪y - Q y, Sinv (y - Q y)⟫ + ⟪Q y - m, Sinv (Q y - m)⟫`. -/
theorem IsSymmetric.inner_sub_apply_sub_eq_add {S Sinv : F →ₗ[𝕜] F} (hS : S.IsSymmetric)
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule 𝕜 F} (h : IsCompl L (Submodule.map S Lᗮ))
    (y : F) {m : F} (hm : m ∈ L) :
    ⟪y - m, Sinv (y - m)⟫_𝕜 =
      ⟪y - L.projection (Submodule.map S Lᗮ) h y,
          Sinv (y - L.projection (Submodule.map S Lᗮ) h y)⟫_𝕜 +
        ⟪L.projection (Submodule.map S Lᗮ) h y - m,
          Sinv (L.projection (Submodule.map S Lᗮ) h y - m)⟫_𝕜 := by
  have hSinv_symm : Sinv.IsSymmetric := LinearMap.IsSymmetric.toLinearMap_symm
    (T := LinearEquiv.ofLinearMap S Sinv ((LinearMap.comp_eq_id_comm 𝕜 F).mp hSinv) hSinv) hS
  have hb₀ : Sinv (y - L.projection (Submodule.map S Lᗮ) h y) ∈ Lᗮ := by
    rcases Submodule.sub_projection_mem h y with ⟨v, hv, hEq⟩
    rwa [← hEq, ← comp_apply, hSinv, id_apply]
  have hb : (y - m) - (y - L.projection (Submodule.map S Lᗮ) h y) ∈ Lᗮᗮ := by
    rw [sub_sub_sub_cancel_left]
    exact L.le_orthogonal_orthogonal (L.sub_mem (Submodule.projection_apply_mem h y) hm)
  simpa only [sub_sub_sub_cancel_left] using
    hSinv_symm.inner_apply_self_eq_add_of_sub_mem_orthogonal (L := Lᗮ) hb₀ hb

end WeightedProjection

section WeightedMinimization

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Over `ℝ`, `Q y` achieves the least value of `m ↦ ⟪y - m, Sinv (y - m)⟫` on `L`. -/
theorem IsPositive.isLeast_image_inner_sub_apply_sub {S Sinv : F →ₗ[ℝ] F} (hS : S.IsPositive)
    (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule ℝ F} (h : IsCompl L (Submodule.map S Lᗮ))
    (y : F) :
    IsLeast ((fun m : F ↦ ⟪y - m, Sinv (y - m)⟫) '' (L : Set F))
      ⟪y - L.projection (Submodule.map S Lᗮ) h y,
        Sinv (y - L.projection (Submodule.map S Lᗮ) h y)⟫ := by
  refine ⟨⟨L.projection (Submodule.map S Lᗮ) h y, Submodule.projection_apply_mem h y, rfl⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  rw [hS.isSymmetric.inner_sub_apply_sub_eq_add hSinv h y hm]
  exact le_add_of_nonneg_right ((hS.isPositive_of_comp_eq_id hSinv).inner_nonneg_right _)

/-- **Unique minimizer characterization.** A point `m ∈ L` achieves at most the weighted squared
distance of `Q y` iff `m = Q y`. -/
theorem IsPositive.inner_sub_apply_sub_le_iff_eq_projection {S Sinv : F →ₗ[ℝ] F}
    (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id) {L : Submodule ℝ F}
    (h : IsCompl L (Submodule.map S Lᗮ)) (y : F) {m : F} (hm : m ∈ L) :
    ⟪y - m, Sinv (y - m)⟫ ≤
      ⟪y - L.projection (Submodule.map S Lᗮ) h y,
          Sinv (y - L.projection (Submodule.map S Lᗮ) h y)⟫ ↔
      m = L.projection (Submodule.map S Lᗮ) h y := by
  have hpos := hS.isPositive_of_comp_eq_id hSinv
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  rw [hS.isSymmetric.inner_sub_apply_sub_eq_add hSinv h y hm] at hle
  have h0 : ⟪Sinv (L.projection (Submodule.map S Lᗮ) h y - m),
      L.projection (Submodule.map S Lᗮ) h y - m⟫ = 0 := by
    rw [real_inner_comm]
    exact le_antisymm (by linarith) (hpos.inner_nonneg_right _)
  exact (sub_eq_zero.mp (LinearMap.injective_of_comp_eq_id Sinv S
    ((LinearMap.comp_eq_id_comm ℝ F).mp hSinv)
    (by rw [hpos.apply_eq_zero_of_inner_map_self_eq_zero h0, map_zero]))).symm

/-- For positive `W` with `Disjoint L W.ker`, the weighted squared distance
`m ↦ ⟪y - m, W (y - m)⟫` has a unique minimizer on `L`. -/
theorem IsPositive.existsUnique_min_inner_sub_apply_sub {W : F →ₗ[ℝ] F} (hW : W.IsPositive)
    {L : Submodule ℝ F} (hL : Disjoint L W.ker) (y : F) :
    ∃! m : F, m ∈ L ∧ ∀ m' ∈ L, ⟪y - m, W (y - m)⟫ ≤ ⟪y - m', W (y - m')⟫ := by
  let A : L →ₗ[ℝ] L := L.subtype.adjoint ∘ₗ W ∘ₗ L.subtype
  have hA_inj : Function.Injective A := by
    rw [← ker_eq_bot, hW.ker_adjoint_comp_comp, ker_eq_bot]
    intro u v huv
    apply Subtype.ext
    have h0 : W ((u : F) - v) = 0 := by
      simpa only [comp_apply, Submodule.subtype_apply, map_sub, sub_eq_zero] using huv
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hL _ (L.sub_mem u.property v.property) h0)
  obtain ⟨m₀, hm₀⟩ := LinearMap.injective_iff_surjective.mp hA_inj (L.subtype.adjoint (W y))
  have horth : W (y - (m₀ : F)) ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hsub : L.subtype.adjoint (W (y - (m₀ : F))) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact hm₀.symm
    have h0 := congrArg (fun v : L ↦ ⟪(⟨u, hu⟩ : L), v⟫) hsub
    simpa only [adjoint_inner_right, Submodule.subtype_apply, inner_zero_right] using h0
  have hpyth (m : F) (hm : m ∈ L) :
      ⟪y - m, W (y - m)⟫ = ⟪y - (m₀ : F), W (y - (m₀ : F))⟫ +
        ⟪(m₀ : F) - m, W ((m₀ : F) - m)⟫ := by
    have hsub : (y - m) - (y - (m₀ : F)) ∈ Lᗮᗮ := by
      rw [sub_sub_sub_cancel_left]
      exact L.le_orthogonal_orthogonal (L.sub_mem m₀.property hm)
    simpa only [sub_sub_sub_cancel_left] using
      hW.isSymmetric.inner_apply_self_eq_add_of_sub_mem_orthogonal (L := Lᗮ) horth hsub
  refine ⟨m₀, ⟨m₀.property, fun m' hm' ↦ ?_⟩, fun m ⟨hm, hmin⟩ ↦ ?_⟩
  · rw [hpyth m' hm']
    exact le_add_of_nonneg_right (hW.inner_nonneg_right _)
  · have hle := hmin m₀ m₀.property
    rw [hpyth m hm] at hle
    have h0 : ⟪W ((m₀ : F) - m), (m₀ : F) - m⟫ = 0 := by
      rw [real_inner_comm]
      exact le_antisymm (by linarith) (hW.inner_nonneg_right _)
    exact (sub_eq_zero.mp (Submodule.disjoint_def.mp hL _ (L.sub_mem m₀.property hm)
      (hW.apply_eq_zero_of_inner_map_self_eq_zero h0))).symm

end WeightedMinimization

/-! ### Explicit weighted design formulas and generalized normal equations -/

section DesignFormula

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Explicit formula for the weighted oblique projection.** If `Sinv ∘ₗ S = id` and
`T ∘ₗ X† ∘ₗ Sinv ∘ₗ X = id`, then `Q = X ∘ₗ T ∘ₗ X† ∘ₗ Sinv`. -/
theorem projection_range_eq_of_comp_eq_id {X : E →ₗ[𝕜] F} {S Sinv : F →ₗ[𝕜] F} {T : E →ₗ[𝕜] E}
    (hSinv : Sinv ∘ₗ S = LinearMap.id) (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id)
    (h : IsCompl (LinearMap.range X) (Submodule.map S (LinearMap.range X)ᗮ)) :
    (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) h =
      X ∘ₗ T ∘ₗ X.adjoint ∘ₗ Sinv := by
  refine LinearMap.ext fun y ↦ ?_
  set p := (X ∘ₗ T ∘ₗ X.adjoint ∘ₗ Sinv) y
  have horth : Sinv (y - p) ∈ (LinearMap.range X)ᗮ := by
    rw [LinearMap.orthogonal_range, LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
    simpa only [comp_apply, id_apply, p] using
      (LinearMap.congr_fun ((LinearMap.comp_eq_id_comm 𝕜 E).mp hT) (X.adjoint (Sinv y))).symm
  exact Submodule.projection_apply_eq_of_mem_of_sub_mem h ⟨(T ∘ₗ X.adjoint ∘ₗ Sinv) y, rfl⟩
    ⟨Sinv (y - p), horth, LinearMap.congr_fun ((LinearMap.comp_eq_id_comm 𝕜 F).mp hSinv) (y - p)⟩

/-- **Adjoint of the explicit weighted projection.** For symmetric `S`,
`Q† = Sinv ∘ₗ X ∘ₗ T ∘ₗ X†`. -/
theorem IsSymmetric.adjoint_projection_range_eq_of_comp_eq_id {X : E →ₗ[𝕜] F} {S Sinv : F →ₗ[𝕜] F}
    {T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (hT : T ∘ₗ X.adjoint ∘ₗ Sinv ∘ₗ X = LinearMap.id)
    (h : IsCompl (LinearMap.range X) (Submodule.map S (LinearMap.range X)ᗮ)) :
    ((LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) h).adjoint =
      Sinv ∘ₗ X ∘ₗ T ∘ₗ X.adjoint := by
  have hSinv_symm : Sinv.IsSymmetric := LinearMap.IsSymmetric.toLinearMap_symm
    (T := LinearEquiv.ofLinearMap S Sinv ((LinearMap.comp_eq_id_comm 𝕜 F).mp hSinv) hSinv) hS
  have hT_symm : T.IsSymmetric := LinearMap.IsSymmetric.toLinearMap_symm
    (T := LinearEquiv.ofLinearMap (X.adjoint ∘ₗ Sinv ∘ₗ X) T
      ((LinearMap.comp_eq_id_comm 𝕜 E).mp hT) hT) (hSinv_symm.adjoint_conj X)
  rw [projection_range_eq_of_comp_eq_id hSinv hT h]
  simp only [adjoint_comp, adjoint_adjoint, hSinv_symm.adjoint_eq, hT_symm.adjoint_eq, comp_assoc]

/-- Canonical `Ring.inverse` formula `Q = X ∘ₗ (X† S⁻¹ X)⁻¹ ∘ₗ X† ∘ₗ S⁻¹`. -/
theorem IsPositive.projection_range_eq_ringInverse {X : E →ₗ[𝕜] F} {S : F →ₗ[𝕜] F}
    (hS : S.IsPositive) (hS_inj : Function.Injective S) (hX : Function.Injective X) :
    (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ)
        (hS.isCompl_map_orthogonal_of_injective hS_inj (LinearMap.range X)) =
      X ∘ₗ Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S :=
  projection_range_eq_of_comp_eq_id
    (Ring.inverse_mul_cancel S ((LinearMap.isUnit_iff_ker_eq_bot S).mpr (ker_eq_bot.mpr hS_inj)))
    (Ring.inverse_mul_cancel _ ((hS.isUnit_adjoint_comp_ringInverse_comp_iff hS_inj X).mpr hX)) _

end DesignFormula

section DesignMinimization

/-- **Weighted least-squares fitted value for a design of any rank.** Over any real module `E`,
`b` minimizes `b' ↦ ⟪y - X b', Sinv (y - X b')⟫` iff `X b = Q y`. -/
theorem IsPositive.forall_inner_sub_apply_le_iff_apply_eq_projection {E F : Type*}
    [AddCommMonoid E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {X : E →ₗ[ℝ] F} {S Sinv : F →ₗ[ℝ] F} (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id)
    (h : IsCompl (LinearMap.range X) (Submodule.map S (LinearMap.range X)ᗮ)) (y : F) (b : E) :
    (∀ b' : E, ⟪y - X b, Sinv (y - X b)⟫ ≤ ⟪y - X b', Sinv (y - X b')⟫) ↔
      X b = (LinearMap.range X).projection (Submodule.map S (LinearMap.range X)ᗮ) h y := by
  refine ⟨fun hmin ↦ ?_, fun hXb b' ↦ hXb ▸
    (hS.isLeast_image_inner_sub_apply_sub hSinv h y).right ⟨X b', ⟨b', rfl⟩, rfl⟩⟩
  obtain ⟨b₀, hb₀⟩ := Submodule.projection_apply_mem h y
  exact (hS.inner_sub_apply_sub_le_iff_eq_projection hSinv h y ⟨b, rfl⟩).mp
    (by simpa [hb₀] using hmin b₀)

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Generalized normal equations for a design of any rank and any positive weight `W`.**
`b` minimizes `b' ↦ ⟪y - X b', W (y - X b')⟫` iff `X† (W (X b)) = X† (W y)`. -/
theorem IsPositive.forall_inner_sub_apply_le_iff_adjoint_apply {X : E →ₗ[ℝ] F}
    {W : F →ₗ[ℝ] F} (hW : W.IsPositive) (y : F) (b : E) :
    (∀ b' : E, ⟪y - X b, W (y - X b)⟫ ≤ ⟪y - X b', W (y - X b')⟫) ↔
      X.adjoint (W (X b)) = X.adjoint (W y) := by
  have hexp (d : E) (t : ℝ) :
      ⟪y - X (b + t • d), W (y - X (b + t • d))⟫ - ⟪y - X b, W (y - X b)⟫ =
        ⟪X d, W (X d)⟫ * (t * t) + (-2 * ⟪d, X.adjoint (W (y - X b))⟫) * t + 0 := by
    have hsym : ⟪y - X b, W (X d)⟫ = ⟪X d, W (y - X b)⟫ := by
      rw [← hW.isSymmetric, real_inner_comm]
    rw [map_add, map_smul, sub_add_eq_sub_sub, map_sub, map_smul, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hsym, adjoint_inner_right]
    simp only [conj_trivial]
    ring
  refine ⟨fun hmin ↦ ?_, fun hnorm b' ↦ ?_⟩
  · have hzero : X.adjoint (W (y - X b)) = 0 := ext_inner_left ℝ fun d ↦ by
      have hdisc := discrim_le_zero fun t : ℝ ↦ by
        rw [← hexp d t, sub_nonneg]
        exact hmin (b + t • d)
      rw [discrim, mul_zero, sub_zero, sq_nonpos_iff] at hdisc
      rw [inner_zero_right]
      linarith
    rw [map_sub, map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  · have hzero : X.adjoint (W (y - X b)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero, hnorm]
    have hstep := hexp (b' - b) 1
    rw [one_smul, add_sub_cancel, hzero, inner_zero_right] at hstep
    linarith [hW.inner_nonneg_right (X (b' - b))]

/-- **Unique weighted least-squares minimizer for an injective design (general inverse `T`).** -/
theorem IsPositive.forall_inner_sub_apply_le_iff_eq_of_comp_eq_id {X : E →ₗ[ℝ] F}
    {W : F →ₗ[ℝ] F} {T : E →ₗ[ℝ] E} (hW : W.IsPositive)
    (hT : T ∘ₗ X.adjoint ∘ₗ W ∘ₗ X = LinearMap.id) (y : F) (b : E) :
    (∀ b' : E, ⟪y - X b, W (y - X b)⟫ ≤ ⟪y - X b', W (y - X b')⟫) ↔
      b = (T ∘ₗ X.adjoint ∘ₗ W) y := by
  rw [hW.forall_inner_sub_apply_le_iff_adjoint_apply y b]
  refine ⟨fun hnorm ↦ ?_, fun hb ↦ hb ▸ by
    simpa only [comp_apply, id_apply] using
      LinearMap.congr_fun ((LinearMap.comp_eq_id_comm ℝ E).mp hT) (X.adjoint (W y))⟩
  simpa only [comp_apply, id_apply, hnorm] using (LinearMap.congr_fun hT b).symm

/-- **Unique weighted least-squares minimizer for an injective design (`Ring.inverse` form).** -/
theorem IsPositive.forall_inner_sub_apply_le_iff_eq_ringInverse {X : E →ₗ[ℝ] F} {S : F →ₗ[ℝ] F}
    (hS : S.IsPositive) (hS_inj : Function.Injective S) (hX : Function.Injective X) (y : F)
    (b : E) :
    (∀ b' : E, ⟪y - X b, Ring.inverse S (y - X b)⟫ ≤ ⟪y - X b', Ring.inverse S (y - X b')⟫) ↔
      b = (Ring.inverse (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ∘ₗ X.adjoint ∘ₗ Ring.inverse S) y :=
  hS.ringInverse.forall_inner_sub_apply_le_iff_eq_of_comp_eq_id
    (Ring.inverse_mul_cancel _ ((hS.isUnit_adjoint_comp_ringInverse_comp_iff hS_inj X).mpr hX)) y b

end DesignMinimization

end LinearMap
