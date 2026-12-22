/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite

/-!
# The polar factorization of an injective map

Let `A : E → F` be an injective linear map between finite-dimensional real or complex inner
product spaces.  Its modulus `|A| = √(A† A)` (`LinearMap.operatorAbs`) has the same pointwise norms
as `A`, so it is injective, hence invertible.  The map `W = A |A|⁻¹` is then an isometric
embedding of `E` into `F`, and `A = W |A|`.  In other words `A` factors as an isometric embedding,
the *orthonormalization* of `A`, after an invertible positive coordinate change on its source.
The isometric factor is the canonical polar factor `LinearMap.polarFactor`, bundled as an
isometry. It has the same range as `A`, and the factorization is unique among factorizations
`A = W C` with `W` isometric and `C` positive.

A lower frame bound `‖x‖ ≤ c ‖A x‖` controls the inverse coordinate change:
`‖|A|⁻¹ y‖ ≤ c ‖y‖`.  Consequently, composing with `|A|⁻¹` on the right costs at most a factor `c`
in every unitarily invariant seminorm.  This is how estimates proved for isometric embeddings
transfer to arbitrary injective maps, such as a basis of a trial subspace in subspace
perturbation theory.

## Main declarations

* `LinearMap.operatorAbsEquiv`: the modulus of an injective map, as a linear automorphism.
* `LinearMap.isUnit_operatorAbs`: the modulus of an injective map is invertible.
* `LinearMap.polarIsometry`: the canonical polar factor `A |A|⁻¹` of an injective map, as an
  isometric embedding.
* `LinearMap.polarFactor_mul_self_of_adjoint_eq_neg`: the polar factor of an injective
  skew-adjoint endomorphism is a complex structure, `U² = -1`.
* `LinearMap.coe_polarIsometry`: the isometric factor is `LinearMap.polarFactor`, so the
  factorization `A = W |A|` comes from the polar-factor API.
* `LinearMap.range_polarIsometry`: the isometric factor has the same range as `A`.
* `LinearMap.exists_linearIsometry_eq_polarFactor_iff`: the canonical polar factor is an isometric
  embedding exactly when `A` is injective.
* `LinearMap.IsPositive.eq_operatorAbs_of_comp_eq`, `LinearMap.eq_polarIsometry_of_comp_eq`:
  uniqueness of the factorization, including the invertible endomorphism case `A = U P`
  with `U` unitary and `P` positive.
* `LinearMap.norm_operatorAbsEquiv_symm_apply_le`: a lower frame bound for `A` bounds `|A|⁻¹`.
* `TauCeti.UnitarilyInvariantSeminorm.map_comp_operatorAbsEquiv_symm_le`: the resulting cost
  of composing with `|A|⁻¹` in a unitarily invariant seminorm.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 7.3.1.
* The invertible unitary uniqueness statement also appears as
  `TauCeti.polarFactor_eq_of_isUnit_eq_comp_positive` in
  `ForTauCeti/Analysis/InnerProductSpace/Polar/Decomposition.lean` of the
  [AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
  (Apache-2.0; Copyright (c) 2026 Kitware, Inc.; Jon Crall and Claude Opus 4.8).
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

variable (A : E →ₗ[𝕜] F) (hA : Function.Injective A)

/-- The modulus `|A|` of an injective map `A`, as a linear automorphism of the source. -/
noncomputable def operatorAbsEquiv : E ≃ₗ[𝕜] E :=
  LinearEquiv.ofInjectiveEndo A.operatorAbs (operatorAbs_injective_iff.2 hA)

@[simp]
theorem coe_operatorAbsEquiv : ⇑(A.operatorAbsEquiv hA) = A.operatorAbs :=
  (rfl)

@[simp]
theorem toLinearMap_operatorAbsEquiv : (A.operatorAbsEquiv hA : E →ₗ[𝕜] E) = A.operatorAbs :=
  (rfl)

@[simp]
theorem operatorAbs_operatorAbsEquiv_symm_apply (y : E) :
    A.operatorAbs ((A.operatorAbsEquiv hA).symm y) = y :=
  (A.operatorAbsEquiv hA).apply_symm_apply y

@[simp]
theorem operatorAbsEquiv_symm_operatorAbs_apply (x : E) :
    (A.operatorAbsEquiv hA).symm (A.operatorAbs x) = x :=
  (A.operatorAbsEquiv hA).symm_apply_apply x

include hA in
/-- The modulus of an injective map is invertible. -/
theorem isUnit_operatorAbs : IsUnit A.operatorAbs :=
  (Module.End.isUnit_iff _).mpr (A.operatorAbsEquiv hA).bijective

/-- The isometric polar factor `A |A|⁻¹` of an injective map `A`: the canonical polar factor
`A.polarFactor`, bundled as an isometric embedding. -/
noncomputable def polarIsometry : E →ₗᵢ[𝕜] F where
  toLinearMap := A.polarFactor
  norm_map' y := A.norm_polarFactor_apply <| by
    simp [(ker_eq_bot (f := A)).2 hA]

@[simp]
theorem polarIsometry_toLinearMap : (A.polarIsometry hA).toLinearMap = A.polarFactor :=
  (rfl)

@[simp]
theorem coe_polarIsometry : ⇑(A.polarIsometry hA) = A.polarFactor :=
  (rfl)

/-- The isometric polar factor of `A` has the same range as `A`. -/
theorem range_polarIsometry : Set.range (A.polarIsometry hA) = Set.range A := by
  rw [coe_polarIsometry, ← coe_range, range_polarFactor, coe_range]

theorem polarIsometry_apply (y : E) :
    A.polarIsometry hA y = A ((A.operatorAbsEquiv hA).symm y) := by
  rw [coe_polarIsometry, ← A.polarFactor_operatorAbs_apply,
    operatorAbs_operatorAbsEquiv_symm_apply]

/-- The canonical polar factor is an isometric embedding exactly when the map is injective. -/
theorem exists_linearIsometry_eq_polarFactor_iff :
    (∃ W : E →ₗᵢ[𝕜] F, W.toLinearMap = A.polarFactor) ↔ Function.Injective A := by
  refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun h ↦ ⟨A.polarIsometry h, A.polarIsometry_toLinearMap h⟩⟩
  rw [← ker_eq_bot, ← A.ker_polarFactor, ← hW]
  exact ker_eq_bot.mpr W.injective

variable {A}

/-- **Uniqueness of the positive factor.** If `A = W C` with `W` an isometric embedding and `C`
positive, then `C = A.operatorAbs`. In particular, this identifies the positive factor in an
invertible unitary-positive factorization `A = U P`. -/
theorem IsPositive.eq_operatorAbs_of_comp_eq {C : E →ₗ[𝕜] E} (hC : C.IsPositive) (W : E →ₗᵢ[𝕜] F)
    (hWC : W.toLinearMap ∘ₗ C = A) : C = A.operatorAbs := by
  have hT := isPositive_adjoint_comp_self A
  rw [hT.sqrt_unique A.isPositive_operatorAbs A.operatorAbs_sq]
  refine hT.sqrt_unique hC ?_
  rw [← hWC, adjoint_comp, comp_assoc, ← comp_assoc C, LinearIsometry.adjoint_comp_self', id_comp,
    hC.isSymmetric.adjoint_eq]

/-- **Uniqueness of the isometric factor.** If `A = W C` with `W` an isometric embedding and `C`
positive, then `W` is the isometric polar factor of `A`. For an injective endomorphism factored
as `A = U P` with `U` a linear isometric equivalence and `P` positive, applying this to
`U.toLinearIsometry` gives `U.toLinearMap = A.polarFactor` via `polarIsometry_toLinearMap`. -/
theorem eq_polarIsometry_of_comp_eq {C : E →ₗ[𝕜] E} (hC : C.IsPositive) (W : E →ₗᵢ[𝕜] F)
    (hWC : W.toLinearMap ∘ₗ C = A) : W = A.polarIsometry hA := by
  obtain rfl := hC.eq_operatorAbs_of_comp_eq W hWC
  ext y
  obtain ⟨x, rfl⟩ := (A.operatorAbsEquiv hA).surjective y
  simpa using congr($hWC x)

/-- **Polar factors of skew-adjoint maps.** The canonical polar factor `U` of an injective
skew-adjoint endomorphism `A` squares to `-1`: it is an orthogonal complex structure. -/
theorem polarFactor_mul_self_of_adjoint_eq_neg {A : E →ₗ[𝕜] E} (hA : Function.Injective A)
    (hS : A.adjoint = -A) : A.polarFactor * A.polarFactor = -1 := by
  -- With `P = |A|`, `P² = A† A = -A²`, and `U` commutes with `P`, so
  -- `U² P² = (U P)² = A² = -P²`; cancel the invertible `P²`.
  have hP := A.isUnit_operatorAbs hA
  have hUP : A.polarFactor * A.operatorAbs = A := A.polarFactor_comp_operatorAbs
  have hPP := operatorAbs_mul_self_of_adjoint_eq_neg hS
  have hc := (commute_polarFactor_operatorAbs_of_commute
    (commute_operatorAbs_of_adjoint_eq_neg hS)).eq
  generalize A.polarFactor = U at *
  generalize A.operatorAbs = P at *
  rw [← hUP] at hPP
  have h : U * U * (P * P) = -1 * (P * P) :=
    calc U * U * (P * P) = U * (U * P) * P := by simp only [mul_assoc]
      _ = U * P * (U * P) := by
        conv_lhs => rw [hc]
        simp only [mul_assoc]
      _ = -1 * (P * P) := by rw [hPP, neg_one_mul, neg_neg]
  exact (hP.mul hP).mul_left_inj.mp h

/-- **Inverse-coordinate bound.** If `A` satisfies the lower frame bound `‖x‖ ≤ c ‖A x‖`, then the
inverse of its modulus satisfies `‖|A|⁻¹ y‖ ≤ c ‖y‖`.  For `ε > 0`, the frame bound
`ε ‖x‖ ≤ ‖A x‖` is the case `c = ε⁻¹`. -/
theorem norm_operatorAbsEquiv_symm_apply_le {c : ℝ} (hc : ∀ x, ‖x‖ ≤ c * ‖A x‖) (y : E) :
    ‖(A.operatorAbsEquiv hA).symm y‖ ≤ c * ‖y‖ := by
  simpa [← A.norm_operatorAbs_apply] using hc ((A.operatorAbsEquiv hA).symm y)

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- **Composition cost of the inverse modulus.** If the injective map `A : E → F` satisfies the
lower frame bound `‖x‖ ≤ c ‖A x‖`, then `N (B |A|⁻¹) ≤ c N(B)` for every map `B : E → G` and every
unitarily invariant seminorm `N`. -/
theorem map_comp_operatorAbsEquiv_symm_le (N : UnitarilyInvariantSeminorm 𝕜 E G) (B : E →ₗ[𝕜] G)
    {A : E →ₗ[𝕜] F} (hA : Function.Injective A) {c : ℝ} (hc : ∀ x, ‖x‖ ≤ c * ‖A x‖) :
    N (B ∘ₗ ((A.operatorAbsEquiv hA).symm : E →ₗ[𝕜] E)) ≤ c * N B :=
  N.map_comp_le_right B _ (A.norm_operatorAbsEquiv_symm_apply_le hA hc)

end TauCeti.UnitarilyInvariantSeminorm
