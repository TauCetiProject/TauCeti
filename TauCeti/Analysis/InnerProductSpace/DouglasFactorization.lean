/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Douglas's lemma on range inclusion and factorization

For bounded operators `A : E → F` and `B : G → F` between Hilbert spaces, Douglas's lemma says
that the following are equivalent:

* the range of `A` is contained in the range of `B`;
* `A = B ∘ S` for some bounded operator `S : E → G`;
* `‖A† x‖ ≤ K * ‖B† x‖` for some real `K` and every `x`.

When they hold, exactly one bounded `S` with `A = B ∘ S` takes its values in `(ker B)ᗮ`.

The equivalence of the first two conditions, with the uniqueness, needs less: `E` a Banach
space, `G` a Hilbert space and `F` a Hausdorff topological vector space. The restriction of `B`
to `(ker B)ᗮ` is injective with the range of `B`, so the closed graph theorem
(`ContinuousLinearMap.exists_comp_eq_of_range_le_range`) gives the factor. For the third
condition, `A = B ∘ S` gives `A† = S† ∘ B†` and the bound with `K = ‖S†‖`; conversely a bound
gives `V` with `V ∘ B† = A†` (`ContinuousLinearMap.factorThru`), and `S = V†`.

For a factorization `A = B ∘ S`, the operator `S S† - P`, with `P` the orthogonal projection onto
`(ker B)ᗮ`, measures how far `A A†` is from `B B†`:
`⟪A† x, A† y⟫ = ⟪B† x, B† y⟫ + ⟪(S S† - P) B† x, B† y⟫`. If moreover the range of `A` contains
that of `B`, then `1 + (S S† - P)` is positive on nonzero vectors.

## Main results

* `ContinuousLinearMap.eq_of_comp_eq_comp_of_forall_mem_orthogonal_ker`: two operators with
  values in `(ker B)ᗮ` and the same composition with `B` are equal.
* `ContinuousLinearMap.existsUnique_eq_comp_of_range_le_range`: if the range of `A` is contained
  in the range of `B`, exactly one bounded `S` with values in `(ker B)ᗮ` has `A = B ∘ S`.
* `ContinuousLinearMap.range_le_range_iff_exists_eq_comp`: range inclusion is factorization.
* `ContinuousLinearMap.exists_eq_comp_iff_exists_norm_adjoint_le`,
  `ContinuousLinearMap.range_le_range_iff_exists_norm_adjoint_le`: factorization and range
  inclusion are a bound of `A†` by `B†`.
* `ContinuousLinearMap.douglas_factorization`: the three statements together.
* `ContinuousLinearMap.inner_adjoint_apply_adjoint_apply_of_eq_comp`,
  `ContinuousLinearMap.sq_norm_adjoint_apply_of_eq_comp`: for `A = B ∘ S`, the form of `A A†` in
  terms of that of `B B†` and the operator `S S† - P`.
* `ContinuousLinearMap.re_inner_comp_adjoint_sub_starProjection_add_sq_norm_pos`: if moreover the
  range of `A` contains the range of `B`, the form of `1 + (S S† - P)` is positive on nonzero
  vectors.

## References

* R. G. Douglas, On majorization, factorization, and range inclusion of operators on Hilbert
  space, *Proc. Amer. Math. Soc.* 17 (1966), 413–415, Theorem 1.
* A. M. Stuart, Inverse problems: a Bayesian perspective, *Acta Numerica* 19 (2010), 451–559,
  Lemma 6.15, p. 531 (the case of square roots of covariance operators).
-/

public section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]

section Unique

variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- Two continuous linear maps with values in `(ker B)ᗮ` and the same composition with `B` are
equal: their difference takes its values in `ker B ∩ (ker B)ᗮ = 0`. -/
theorem eq_of_comp_eq_comp_of_forall_mem_orthogonal_ker {B : G →L[𝕜] F} {S₁ S₂ : E →L[𝕜] G}
    (h : B ∘L S₁ = B ∘L S₂) (h₁ : ∀ x, S₁ x ∈ B.kerᗮ) (h₂ : ∀ x, S₂ x ∈ B.kerᗮ) : S₁ = S₂ := by
  ext x
  have hker : S₁ x - S₂ x ∈ B.ker := by
    simpa [sub_eq_zero] using DFunLike.congr_fun h x
  exact sub_eq_zero.1 (Submodule.disjoint_def.1 B.ker.orthogonal_disjoint _
    hker (sub_mem (h₁ x) (h₂ x)))

end Unique

section Range

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- **Douglas's lemma, the factor.** Let `A : E → F` and `B : G → F` be continuous linear maps,
with `E` a Banach space, `G` a Hilbert space and `F` a Hausdorff topological vector space. If
the range of `A` is contained in the range of `B`, then exactly one continuous linear map
`S : E → G` with values in `(ker B)ᗮ` has `A = B ∘ S`: `S x` is the point of `(ker B)ᗮ` that
`B` sends to `A x`, and `S` is continuous by the closed graph theorem. -/
theorem existsUnique_eq_comp_of_range_le_range {A : E →L[𝕜] F} {B : G →L[𝕜] F}
    (h : A.range ≤ B.range) : ∃! S : E →L[𝕜] G, A = B ∘L S ∧ ∀ x, S x ∈ B.kerᗮ := by
  have hcomplete : CompleteSpace B.ker := B.isClosed_ker.completeSpace_coe
  -- The restriction of `B` to `(ker B)ᗮ` is injective and has the range of `B`.
  let B' : B.kerᗮ →L[𝕜] F := B ∘L B.kerᗮ.subtypeL
  have hinj : Function.Injective B' :=
    (injective_iff_map_eq_zero B').2 fun z hz ↦ Subtype.ext
      (Submodule.disjoint_def.1 B.ker.orthogonal_disjoint _
        (LinearMap.mem_ker.2 hz) z.property)
  have hrange : A.range ≤ B'.range := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := h ⟨x, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := B.ker.exists_add_mem_mem_orthogonal w
    have hBu : B u = 0 := LinearMap.mem_ker.1 hu
    exact ⟨⟨v, hv⟩, by simp [B', ← hw, hBu]⟩
  obtain ⟨e, he⟩ := A.exists_comp_eq_of_range_le_range B' hinj hrange
  have hfactor : A = B ∘L (B.kerᗮ.subtypeL ∘L e) := by
    simpa [B', comp_assoc] using he.symm
  refine ⟨B.kerᗮ.subtypeL ∘L e, ⟨hfactor, fun x ↦ (e x).property⟩, fun S hS ↦ ?_⟩
  exact eq_of_comp_eq_comp_of_forall_mem_orthogonal_ker (hS.1.symm.trans hfactor) hS.2
    (fun x ↦ (e x).property)

/-- **Douglas's lemma, range inclusion and factorization.** For continuous linear maps
`A : E → F` and `B : G → F`, with `E` a Banach space, `G` a Hilbert space and `F` a Hausdorff
topological vector space, the range of `A` is contained in the range of `B` exactly when
`A = B ∘ S` for some continuous linear map `S : E → G`. -/
theorem range_le_range_iff_exists_eq_comp {A : E →L[𝕜] F} {B : G →L[𝕜] F} :
    A.range ≤ B.range ↔ ∃ S : E →L[𝕜] G, A = B ∘L S := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨S, hS, -⟩ := existsUnique_eq_comp_of_range_le_range h
    exact ⟨S, hS.1⟩
  · rintro ⟨S, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨S x, rfl⟩

end Range

section Adjoint

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- **Douglas's lemma, factorization and majorization.** For bounded operators `A : E → F` and
`B : G → F` between Hilbert spaces, `A = B ∘ S` for some bounded operator `S : E → G` exactly
when `‖A† x‖ ≤ K * ‖B† x‖` for some real `K` and every `x`. -/
theorem exists_eq_comp_iff_exists_norm_adjoint_le {A : E →L[𝕜] F} {B : G →L[𝕜] F} :
    (∃ S : E →L[𝕜] G, A = B ∘L S) ↔ ∃ K : ℝ, ∀ x, ‖adjoint A x‖ ≤ K * ‖adjoint B x‖ := by
  refine ⟨?_, fun h ↦ ⟨((A†).factorThru (B†))†, ?_⟩⟩
  · rintro ⟨S, rfl⟩
    refine ⟨‖S†‖, fun x ↦ ?_⟩
    rw [adjoint_comp, comp_apply]
    exact (S†).le_opNorm _
  · -- the adjoint of `V ∘ B† = A†`
    have hV := congrArg adjoint (factorThru_comp h)
    rw [adjoint_comp, adjoint_adjoint, adjoint_adjoint] at hV
    exact hV.symm

/-- **Douglas's lemma, range inclusion and majorization.** For bounded operators `A : E → F` and
`B : G → F` between Hilbert spaces, the range of `A` is contained in the range of `B` exactly
when `‖A† x‖ ≤ K * ‖B† x‖` for some real `K` and every `x`. -/
theorem range_le_range_iff_exists_norm_adjoint_le {A : E →L[𝕜] F} {B : G →L[𝕜] F} :
    A.range ≤ B.range ↔ ∃ K : ℝ, ∀ x, ‖adjoint A x‖ ≤ K * ‖adjoint B x‖ :=
  range_le_range_iff_exists_eq_comp.trans exists_eq_comp_iff_exists_norm_adjoint_le

/-- **Douglas's lemma.** For bounded operators `A : E → F` and `B : G → F` between Hilbert
spaces, the inclusion of the range of `A` in the range of `B` is equivalent to a bound
`‖A† x‖ ≤ K * ‖B† x‖` and to a factorization `A = B ∘ S`; under it, exactly one bounded `S`
with `A = B ∘ S` takes its values in `(ker B)ᗮ`. -/
theorem douglas_factorization (A : E →L[𝕜] F) (B : G →L[𝕜] F) :
    (A.range ≤ B.range ↔ ∃ K : ℝ, ∀ x, ‖adjoint A x‖ ≤ K * ‖adjoint B x‖) ∧
      (A.range ≤ B.range ↔ ∃ S : E →L[𝕜] G, A = B ∘L S) ∧
      (A.range ≤ B.range → ∃! S : E →L[𝕜] G, A = B ∘L S ∧ ∀ x, S x ∈ B.kerᗮ) :=
  ⟨range_le_range_iff_exists_norm_adjoint_le, range_le_range_iff_exists_eq_comp,
    existsUnique_eq_comp_of_range_le_range⟩

/-- If `A = B ∘ S`, then `⟪A† x, A† y⟫ = ⟪B† x, B† y⟫ + ⟪(S S† - P) B† x, B† y⟫`, where `P` is the
orthogonal projection onto `(ker B)ᗮ`. -/
theorem inner_adjoint_apply_adjoint_apply_of_eq_comp {A : E →L[𝕜] F} {B : G →L[𝕜] F}
    {S : E →L[𝕜] G} (h : A = B ∘L S) (x y : F) :
    ⟪adjoint A x, adjoint A y⟫_𝕜 = ⟪adjoint B x, adjoint B y⟫_𝕜 +
      ⟪(S ∘L adjoint S - B.kerᗮ.starProjection) (adjoint B x), adjoint B y⟫_𝕜 := by
  have hP : B.kerᗮ.starProjection (adjoint B x) = adjoint B x :=
    Submodule.starProjection_eq_self_iff.2 (B.adjoint_apply_mem_orthogonal_ker x)
  simp [h, adjoint_comp, hP, inner_sub_left, adjoint_inner_right]

/-- If `A = B ∘ S`, then `‖A† x‖² = ‖B† x‖² + ⟪(S S† - P) B† x, B† x⟫`, where `P` is the orthogonal
projection onto `(ker B)ᗮ`. -/
theorem sq_norm_adjoint_apply_of_eq_comp {A : E →L[𝕜] F} {B : G →L[𝕜] F} {S : E →L[𝕜] G}
    (h : A = B ∘L S) (x : F) :
    ‖adjoint A x‖ ^ 2 = ‖adjoint B x‖ ^ 2 +
      RCLike.re ⟪(S ∘L adjoint S - B.kerᗮ.starProjection) (adjoint B x), adjoint B x⟫_𝕜 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_adjoint_apply_adjoint_apply_of_eq_comp h, map_add,
    inner_self_eq_norm_sq]

end Adjoint

section Positive

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- If `A = B ∘ S` and the range of `A` contains the range of `B`, then
`0 < ⟪(S S† - P) x, x⟫ + ‖x‖²` for every `x ≠ 0`, where `P` is the orthogonal projection onto
`(ker B)ᗮ`. The factor `S` need not take its values in `(ker B)ᗮ`. -/
theorem re_inner_comp_adjoint_sub_starProjection_add_sq_norm_pos {A : E →L[𝕜] F} {B : G →L[𝕜] F}
    {S : E →L[𝕜] G} (h : A = B ∘L S) (hrange : B.range ≤ A.range) {x : G} (hx : x ≠ 0) :
    0 < RCLike.re ⟪(S ∘L adjoint S - B.kerᗮ.starProjection) x, x⟫_𝕜 + ‖x‖ ^ 2 := by
  have hP : RCLike.re ⟪B.kerᗮ.starProjection x, x⟫_𝕜 = ‖B.kerᗮ.starProjection x‖ ^ 2 := by
    rw [B.kerᗮ.re_inner_starProjection_eq_normSq, Submodule.starProjection_apply,
      Submodule.norm_coe]
  have hform : RCLike.re ⟪(S ∘L adjoint S - B.kerᗮ.starProjection) x, x⟫_𝕜 + ‖x‖ ^ 2 =
      ‖adjoint S x‖ ^ 2 + ‖B.kerᗮᗮ.starProjection x‖ ^ 2 := by
    rw [sub_apply, inner_sub_left, map_sub, comp_apply, ← adjoint_inner_right,
      inner_self_eq_norm_sq, hP]
    linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection x B.kerᗮ]
  rw [hform]
  refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' fun h0 ↦ hx ?_
  obtain ⟨hSx, hPx⟩ := sq_add_sq_eq_zero.1 h0
  have hxker : x ∈ B.kerᗮ := by
    rwa [norm_eq_zero, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.triorthogonal_eq_orthogonal] at hPx
  -- `B x = A z = B (S z)` for some `z`, so `x - S z` lies in `ker B` and is orthogonal to `x`.
  obtain ⟨z, hz⟩ := hrange ⟨x, rfl⟩
  have hker : x - S z ∈ B.ker := LinearMap.sub_mem_ker_iff.2 (by simpa [h] using hz.symm)
  have hinner := Submodule.inner_right_of_mem_orthogonal hker hxker
  rwa [inner_sub_left, ← adjoint_inner_right, norm_eq_zero.1 hSx, inner_zero_right, sub_zero,
    inner_self_eq_zero] at hinner

end Positive

end ContinuousLinearMap
