/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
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
(`LinearMap.continuous_of_injective_comp_eq`) gives the factor. For the third
condition, `A = B ∘ S` gives `A† = S† ∘ B†` and the bound with `K = ‖S†‖`; conversely a bound
gives `V` with `V ∘ B† = A†` (`ContinuousLinearMap.factorThru`), and `S = V†`.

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

## References

* R. G. Douglas, On majorization, factorization, and range inclusion of operators on Hilbert
  space, *Proc. Amer. Math. Soc.* 17 (1966), 413–415, Theorem 1.
* A. M. Stuart, Inverse problems: a Bayesian perspective, *Acta Numerica* 19 (2010), 451–559,
  Lemma 6.15, p. 531 (the case of square roots of covariance operators).
-/

public section

open scoped InnerProduct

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
    rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h x
  exact sub_eq_zero.1 (inner_self_eq_zero.1
    (Submodule.inner_right_of_mem_orthogonal hker (sub_mem (h₁ x) (h₂ x))))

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
  -- the restriction `B'` of `B` to `(ker B)ᗮ` is injective and has the range of `B`
  let B' : B.kerᗮ →ₗ[𝕜] F := (B : G →ₗ[𝕜] F) ∘ₗ B.kerᗮ.subtype
  have hinj : Function.Injective B' :=
    (injective_iff_map_eq_zero B').2 fun z hz ↦ Subtype.ext (inner_self_eq_zero.1
      (Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_ker.2 hz) z.property))
  have hrange (x : E) : (A : E →ₗ[𝕜] F) x ∈ LinearMap.range B' := by
    obtain ⟨w, hw⟩ := h ⟨x, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := B.ker.exists_add_mem_mem_orthogonal w
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [← hw, map_add, LinearMap.mem_ker.1 hu, zero_add, LinearMap.comp_apply,
      Submodule.subtype_apply]
  -- `e x` is the point of `(ker B)ᗮ` that `B` sends to `A x`
  let e : E →ₗ[𝕜] B.kerᗮ := (LinearEquiv.ofInjective B' hinj).symm.toLinearMap ∘ₗ
    (A : E →ₗ[𝕜] F).codRestrict (LinearMap.range B') hrange
  have he (x : E) : B (e x) = A x :=
    LinearEquiv.ofInjective_symm_apply (f := B') (h := hinj) _
  have hcont : Continuous e := e.continuous_of_injective_comp_eq A.continuous
    (B.continuous.comp continuous_subtypeVal) hinj he
  refine ⟨B.kerᗮ.subtypeL ∘L ⟨e, hcont⟩, ⟨ext fun x ↦ (he x).symm, fun x ↦ (e x).property⟩,
    fun S hS ↦ ?_⟩
  exact eq_of_comp_eq_comp_of_forall_mem_orthogonal_ker
    (hS.1.symm.trans (ext fun x ↦ (he x).symm)) hS.2 fun x ↦ (e x).property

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

end Adjoint

end ContinuousLinearMap
