/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.EvenToOdd
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green

import TauCeti.Analysis.Fredholm.SemiFredholm

/-!
# The index of the even-to-odd part of an odd self-adjoint operator

Let `D` be a self-adjoint operator on a Hilbert space `E`, graded by a continuous linear
involution `Γ` which `D` anticommutes with, and write `E⁺`, `E⁻` for the `1`- and
`-1`-eigenspaces of `Γ`. The even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻` of `D`
(`LinearPMap.evenToOddPart`) has kernel the even part `ker D ∩ E⁺` of the kernel of `D`. When the
range of `D` is closed, its cokernel is the odd part `ker D ∩ E⁻`
(`LinearPMap.cokerEvenToOddPartEquiv`): the range of `D` is the orthogonal complement of `ker D`,
so `E = range D ⊕ ker D`, and both summands are `Γ`-invariant, so `E⁻` is the sum of the range of
`D⁺` and of `ker D ∩ E⁻`; the sum is direct because `range D ⊥ ker D`. Hence

`index D⁺ = dim (ker D ∩ E⁺) - dim (ker D ∩ E⁻)`

(`LinearPMap.index_evenToOddPart`). For the operator `[[0, P*], [P, 0]]` of an operator `P`,
graded by `1 ⊕ -1`, this is `dim ker P - dim ker P*`; for a graded tensor product of two such
operators it is the right-hand side of the product formula for the index.

The operator `D⁺` is Fredholm when the bounded realization `D.graphSnd` of `D` on its graph space
is. For self-adjoint `D` this holds exactly when `D` has closed range and finite-dimensional
kernel (`IsSelfAdjoint.isFredholm_graphSnd_iff`), in particular when `D` has compact resolvent
(`IsSelfAdjoint.isFredholm_graphSnd_of_hasCompactResolvent`), as for a self-adjoint elliptic
operator on a closed manifold.

## Main declarations

* `IsSelfAdjoint.isFredholm_graphSnd_iff`: a self-adjoint operator is Fredholm on its graph space
  exactly when it has closed range and finite-dimensional kernel, and
  `IsSelfAdjoint.isFredholm_graphSnd_of_hasCompactResolvent`: so is one with compact resolvent.
* `LinearPMap.cokerEvenToOddPartEquiv`: the cokernel of `D⁺` is `ker D ∩ E⁻`.
* `LinearPMap.index_evenToOddPart`: `index D⁺ = dim (ker D ∩ E⁺) - dim (ker D ∩ E⁻)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, where the index of the external product is that of the even-to-odd part of the graded
  product operator.
-/

public section

open Module Module.End

/-! ### Self-adjoint operators that are Fredholm on their graph space -/

section Fredholm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {D : E →ₗ.[𝕜] E}

/-- **A self-adjoint operator is Fredholm on its graph space exactly when it has closed range and
finite-dimensional kernel**, that is, its bounded realization `D.graphSnd` is a Fredholm operator
exactly then. -/
theorem IsSelfAdjoint.isFredholm_graphSnd_iff (hD : IsSelfAdjoint D) :
    D.graphSnd.IsFredholm ↔
      FiniteDimensional 𝕜 D.ker ∧ IsClosed (LinearMap.range D.toFun : Set E) := by
  have : CompleteSpace D.graphSpace := hD.isClosed.completeSpace_graphSpace
  refine ⟨fun hF ↦ ⟨?_, ?_⟩, fun ⟨hker, hR⟩ ↦ ?_⟩
  · have := hF.finite_ker
    exact D.kerGraphSndEquiv.toLinearEquiv.finiteDimensional
  · simpa only [← D.range_graphSnd] using hF.isClosed_range
  · refine ContinuousLinearMap.IsFredholm.of_finite_ker_of_isClosed_range_of_finite_orthogonal _
      D.kerGraphSndEquiv.toLinearEquiv.symm.finiteDimensional ?_ ?_
    · rwa [D.range_graphSnd]
    · rwa [D.range_graphSnd, hD.orthogonal_range_eq_ker]

/-- **A self-adjoint operator with compact resolvent is Fredholm** as a bounded operator on its
graph space. -/
theorem IsSelfAdjoint.isFredholm_graphSnd_of_hasCompactResolvent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (h : A.HasCompactResolvent) : A.graphSnd.IsFredholm :=
  hA.isFredholm_graphSnd_iff.2 ⟨h.finiteDimensional_ker, hA.isClosed_range h⟩

end Fredholm

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}
variable (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph)

/-! ### The cokernel of the even-to-odd part -/

/-- The map `ker D ∩ E⁻ → E⁻ ⧸ range D⁺` sending a vector to its class. -/
private def kerToCokerEvenToOddPart :
    ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) →ₗ[𝕜]
      eigenspace (Γ : End 𝕜 E) (-1) ⧸
        LinearMap.range (evenToOddPart hΓ).toLinearMap :=
  (LinearMap.range (evenToOddPart hΓ).toLinearMap).mkQ ∘ₗ
    Submodule.inclusion inf_le_right

/-- For symmetric `D`, no nonzero vector of `ker D` lies in the range of `D⁺`, which is part of
the range of `D`. -/
private theorem kerToCokerEvenToOddPart_injective (hD : D.IsFormalAdjoint D) :
    Function.Injective (kerToCokerEvenToOddPart hΓ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨k, hkker, hk⟩ h
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have hz' := congrArg Subtype.val hz
  rw [ContinuousLinearMap.coe_coe, coe_evenToOddPart_apply,
    graphSnd_apply_eq_apply_toGraphSpace_symm, Submodule.coe_inclusion] at hz'
  have hrange : k ∈ LinearMap.range D.toFun := ⟨D.toGraphSpace.symm z, hz'⟩
  have hkk : inner 𝕜 k k = (0 : 𝕜) :=
    Submodule.inner_right_of_mem_orthogonal hkker (hD.range_le_orthogonal_ker hrange)
  exact Subtype.ext (inner_self_eq_zero.1 hkk)

/-- A vector `y` of `E⁻` written as `D x + k` with `k ∈ ker D` is `D⁺ x⁺ + k⁻`, where
`x⁺ = ½ (x + Γ x)` and `k⁻ = ½ (k - Γ k)`, the components of `x` in `E⁺` and of `k` in `E⁻`. -/
private theorem exists_eq_evenToOddPart_add (hΓinv : Function.Involutive Γ)
    (y : eigenspace (Γ : End 𝕜 E) (-1)) (x : D.domain) {k : E} (hk : k ∈ D.ker)
    (hy : D x + k = y) :
    ∃ z, ∃ k' : ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)),
      (evenToOddPart hΓ z : E) + k' = y := by
  have hΓy : Γ y = -(y : E) := by simpa using mem_eigenspace_iff.1 y.property
  have hΓΓ (v : E) : Γ (Γ v) = v := hΓinv v
  let x' : D.domain := (2 : 𝕜)⁻¹ • (x + ⟨Γ x, apply_mem_domain_of_anticommute hΓ x.property⟩)
  have hx' : (x' : E) ∈ eigenspace (Γ : End 𝕜 E) 1 := by
    rw [mem_eigenspace_iff, one_smul]
    simp [x', hΓΓ, add_comm]
  let k' : E := (2 : 𝕜)⁻¹ • (k - Γ k)
  have hk' : k' ∈ D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1) := by
    refine Submodule.mem_inf.2
      ⟨D.ker.smul_mem _ (D.ker.sub_mem hk (apply_mem_ker_of_anticommute hΓ hk)), ?_⟩
    rw [mem_eigenspace_iff]
    simp [k', hΓΓ, smul_sub]
    abel
  refine ⟨⟨D.toGraphSpace x', toGraphSpace_mem_eigenspace_one hΓ x' hx'⟩, ⟨k', hk'⟩, ?_⟩
  rw [coe_evenToOddPart_apply, graphSnd_toGraphSpace]
  -- `D x⁺ + k⁻ = ½ ((D x + k) - Γ (D x + k)) = ½ (y - Γ y) = y`.
  have hDx' : D x' = (2 : 𝕜)⁻¹ • (D x - Γ (D x)) := by
    simp only [x', LinearPMap.map_smul, LinearPMap.map_add, apply_apply_eq_neg_apply_apply hΓ,
      sub_eq_add_neg]
  have hy' : (y : E) = (2 : 𝕜)⁻¹ • ((D x + k) - Γ (D x + k)) := by
    rw [hy, hΓy, sub_neg_eq_add, ← two_smul 𝕜 (y : E), smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hy', hDx', Γ.map_add]
  simp only [k', smul_sub, smul_add]
  abel

/-- For self-adjoint `D` with closed range, every vector of `E⁻` is congruent modulo the range of
`D⁺` to a vector of `ker D ∩ E⁻`, since `E = range D ⊕ ker D`. -/
private theorem kerToCokerEvenToOddPart_surjective [CompleteSpace E]
    (hΓinv : Function.Involutive Γ) (hD : IsSelfAdjoint D)
    (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E)) :
    Function.Surjective (kerToCokerEvenToOddPart hΓ) := by
  have : CompleteSpace (LinearMap.range D.toFun) := hR.completeSpace_coe
  intro c
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hy : (y : E) ∈ LinearMap.range D.toFun ⊔ D.ker := by
    rw [← hD.orthogonal_range_eq_ker, Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top
  obtain ⟨_, ⟨x, rfl⟩, k, hk, hxk⟩ := Submodule.mem_sup.1 hy
  obtain ⟨z, k', h⟩ := exists_eq_evenToOddPart_add hΓ hΓinv y x hk hxk
  refine ⟨k', (Submodule.Quotient.eq _).2 ⟨-z, Subtype.ext ?_⟩⟩
  simp [← h]

/-- **The cokernel of the even-to-odd part.** For a self-adjoint operator `D` with closed range,
anticommuting with an involution `Γ`, the cokernel `E⁻ ⧸ range D⁺` of the even-to-odd part is
the odd part `ker D ∩ E⁻` of the kernel of `D`. Its inverse sends a vector to its class
(`LinearPMap.cokerEvenToOddPartEquiv_symm_apply`). -/
noncomputable def cokerEvenToOddPartEquiv [CompleteSpace E] (hΓinv : Function.Involutive Γ)
    (hD : IsSelfAdjoint D) (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E)) :
    (eigenspace (Γ : End 𝕜 E) (-1) ⧸
        LinearMap.range (evenToOddPart hΓ).toLinearMap) ≃ₗ[𝕜]
      ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) :=
  (LinearEquiv.ofBijective (kerToCokerEvenToOddPart hΓ)
    ⟨kerToCokerEvenToOddPart_injective hΓ hD.isFormalAdjoint,
      kerToCokerEvenToOddPart_surjective hΓ hΓinv hD hR⟩).symm

@[simp]
theorem cokerEvenToOddPartEquiv_symm_apply [CompleteSpace E] (hΓinv : Function.Involutive Γ)
    (hD : IsSelfAdjoint D) (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E))
    (k : ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1))) :
    (cokerEvenToOddPartEquiv hΓ hΓinv hD hR).symm k =
      Submodule.Quotient.mk (Submodule.inclusion inf_le_right k) :=
  (rfl)

/-- **The index of the even-to-odd part.** For a self-adjoint operator `D` with closed range,
anticommuting with an involution `Γ`, the index of the even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻` is
`dim (ker D ∩ E⁺) - dim (ker D ∩ E⁻)`. It is a Fredholm index when `D` also has
finite-dimensional kernel (`LinearPMap.isFredholm_evenToOddPart`,
`IsSelfAdjoint.isFredholm_graphSnd_iff`). -/
theorem index_evenToOddPart [CompleteSpace E] (hΓinv : Function.Involutive Γ)
    (hD : IsSelfAdjoint D) (hR : _root_.IsClosed (LinearMap.range D.toFun : Set E)) :
    (evenToOddPart hΓ).index =
      (finrank 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1) : ℤ) -
        finrank 𝕜 ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) (-1)) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, (kerEvenToOddPartEquiv hΓ).finrank_eq,
    (cokerEvenToOddPartEquiv hΓ hΓinv hD hR).finrank_eq]

end LinearPMap
