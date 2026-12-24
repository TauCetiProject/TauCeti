/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Unital
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.BoundedOperator
import TauCeti.Analysis.Fredholm.Calkin
import TauCeti.Analysis.Fredholm.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.BoundedOperator

/-!
# The index map of the Calkin extension

For a complex Hilbert space `H`, the compact operators `K(H)`, the bounded operators `B(H)` and the
Calkin algebra `Q(H) = B(H) ⧸ K(H)` form an extension `0 → K(H) → B(H) → Q(H) → 0` of C⋆-algebras.
This file studies its index map `δ₁ : K₁(Q(H)) → K₀(K(H))` (`TauCeti.CalkinAlgebra.indexMap`).

Since `K₁(B(H)) = 0`, the index map is always injective. Its range is the kernel of
`K₀(K(H)) → K₀(B(H))`, and `K₀(B(H)) = 0` when `H` is zero or infinite-dimensional, so in that case
`δ₁` is an isomorphism (`TauCeti.CalkinAlgebra.indexEquiv`).

By Atkinson's theorem the units of `Q(H)` are the classes of the Fredholm operators. The index map
sends the class of a Fredholm operator `T` to the formal difference
`[P_{ker T}] - [P_{ker T†}]` of the orthogonal projections onto its kernel and onto the kernel of
its adjoint, which represents its cokernel (`TauCeti.CalkinAlgebra.coe_indexMap_ofUnits`). So `δ₁`
is the Fredholm index with values in `K₀(K(H))`. The proof replaces `T` by the partial isometry of
its polar decomposition `T = U |T|`: the modulus `|T|` is self-adjoint, hence of index zero, hence a
compact perturbation of an invertible operator, and does not contribute to `K₁`.

## Main definitions

* `TauCeti.CalkinAlgebra.indexMap`: the index map `K₁(Q(H)) → K₀(K(H))`.
* `TauCeti.CalkinAlgebra.indexEquiv`: the index map as an isomorphism, for `H` zero or
  infinite-dimensional.

## Main statements

* `TauCeti.CalkinAlgebra.indexMap_injective`: the index map is injective.
* `TauCeti.CalkinAlgebra.ofUnits_eq_one_of_index_eq_zero`: a Fredholm operator of index zero has
  trivial class in `K₁(Q(H))`.
* `TauCeti.CalkinAlgebra.coe_indexMap_ofUnits`: `δ₁[T] = [P_{ker T}] - [P_{ker T†}]` for a Fredholm
  operator `T`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Section 9.4.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 8.3.
-/

public section

open Matrix Algebra ContinuousLinearMap
open scoped InnerProduct

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace CalkinAlgebra

/-! ### The index map -/

variable (H) in
/-- The **index map of the Calkin extension** `0 → K(H) → B(H) → Q(H) → 0`, a homomorphism
`δ₁ : K₁(Q(H)) → K₀(K(H))`. -/
noncomputable def indexMap :
    Additive (UnitizationKOne ℂ (CalkinAlgebra ℂ H)) →+
      UnitizationKZero ℂ (compactOperatorIdeal ℂ H) :=
  UnitizationKOne.indexMap (compactOperatorIdeal ℂ H).starAlgHom
    (mkStarAlgHom H).toNonUnitalStarAlgHom (compactOperatorIdeal ℂ H).starAlgHom_injective
    (mkStarAlgHom_surjective H) (exact_starAlgHom_mkStarAlgHom H)

/-- The index map of the Calkin extension is the general index map
`TauCeti.UnitizationKOne.indexMap` of the exact sequence `0 → K(H) → B(H) → Q(H) → 0`. -/
theorem indexMap_def :
    indexMap H = UnitizationKOne.indexMap (compactOperatorIdeal ℂ H).starAlgHom
      (mkStarAlgHom H).toNonUnitalStarAlgHom (compactOperatorIdeal ℂ H).starAlgHom_injective
      (mkStarAlgHom_surjective H) (exact_starAlgHom_mkStarAlgHom H) :=
  (rfl)

/-- The index map of the Calkin extension is injective, because `K₁(B(H)) = 0`. -/
theorem indexMap_injective : Function.Injective (indexMap H) :=
  UnitizationKOne.indexMap_injective _ _ _

/-- **The index isomorphism of the Calkin extension**: `K₁(Q(H)) ≃+ K₀(K(H))` when `H` is zero or
infinite-dimensional. -/
noncomputable def indexEquiv (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    Additive (UnitizationKOne ℂ (CalkinAlgebra ℂ H)) ≃+
      UnitizationKZero ℂ (compactOperatorIdeal ℂ H) :=
  have := UnitizationKZero.subsingleton_continuousLinearMap_iff.2 hH
  UnitizationKOne.indexEquiv (compactOperatorIdeal ℂ H).starAlgHom
    (mkStarAlgHom H).toNonUnitalStarAlgHom (compactOperatorIdeal ℂ H).starAlgHom_injective
    (mkStarAlgHom_surjective H) (exact_starAlgHom_mkStarAlgHom H)

/-- The index isomorphism of the Calkin extension is its index map. -/
@[simp]
theorem indexEquiv_apply (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H)
    (x : Additive (UnitizationKOne ℂ (CalkinAlgebra ℂ H))) :
    indexEquiv hH x = indexMap H x :=
  have := UnitizationKZero.subsingleton_continuousLinearMap_iff.2 hH
  UnitizationKOne.indexEquiv_apply _ _ _ x

/-! ### The index of a Fredholm operator -/

/-- A Fredholm operator of index zero has trivial class in `K₁(Q(H))`: it is a compact perturbation
of an invertible operator, and `K₁(B(H)) = 0`. Being Fredholm is the hypothesis that the class of
`T` in the Calkin algebra is a unit `u`. -/
theorem ofUnits_eq_one_of_index_eq_zero {T : H →L[ℂ] H} (h0 : T.index = 0)
    {u : (CalkinAlgebra ℂ H)ˣ} (hu : (u : CalkinAlgebra ℂ H) = mk ℂ H T) :
    UnitizationKOne.ofUnits ℂ (CalkinAlgebra ℂ H) u = 1 := by
  have hT : T.IsFredholm := isUnit_mk_iff.1 (hu ▸ u.isUnit)
  obtain ⟨C, ⟨e, rfl⟩, hCT⟩ :=
    hT.exists_isInvertible_sub_isCompactOperator_of_index_eq_zero h0
  let c : (H →L[ℂ] H)ˣ := e.toUnit
  have hc : Units.map (mkStarAlgHom H : (H →L[ℂ] H) →* CalkinAlgebra ℂ H) c = u :=
    Units.ext <| by simpa [hu, c, ContinuousLinearEquiv.toUnit] using mk_eq_mk_iff.2 hCT
  rw [← hc, ← UnitizationKOne.map_ofUnits, Subsingleton.elim (UnitizationKOne.ofUnits ℂ _ c) 1,
    map_one]

/-- The projection onto the kernel of `T` is the initial defect of its polar factor. -/
private theorem coe_compactStarProjection_ker {T : H →L[ℂ] H} (h : FiniteDimensional ℂ T.ker) :
    (T.ker.compactStarProjection h : H →L[ℂ] H) = 1 - star T.polarFactor * T.polarFactor := by
  rw [star_polarFactor_mul_polarFactor, Submodule.starProjection_orthogonal', sub_sub_cancel,
    Submodule.coe_compactStarProjection]

/-- The projection onto the kernel of `T†` is the final defect of the polar factor of `T`. -/
private theorem coe_compactStarProjection_ker_adjoint {T : H →L[ℂ] H}
    (h : FiniteDimensional ℂ (T†).ker) :
    ((T†).ker.compactStarProjection h : H →L[ℂ] H) =
      1 - T.polarFactor * star T.polarFactor := by
  have hr : T.range.topologicalClosure = (T†).kerᗮ := by
    rw [← orthogonal_range, Submodule.orthogonal_orthogonal_eq_closure]
  rw [polarFactor_mul_star_polarFactor, Submodule.coe_compactStarProjection]
  simp_rw [hr]
  rw [Submodule.starProjection_orthogonal', sub_sub_cancel]

/-- A Fredholm operator and its polar factor have the same class in `K₁(Q(H))`: they differ by the
modulus, which is self-adjoint and so has index zero. -/
private theorem ofUnits_eq_ofUnits_of_coe_eq_mk_polarFactor {T : H →L[ℂ] H}
    {u w : (CalkinAlgebra ℂ H)ˣ} (hu : (u : CalkinAlgebra ℂ H) = mk ℂ H T)
    (hw : (w : CalkinAlgebra ℂ H) = mk ℂ H T.polarFactor) :
    UnitizationKOne.ofUnits ℂ (CalkinAlgebra ℂ H) u = UnitizationKOne.ofUnits ℂ _ w := by
  have hm : ((w⁻¹ * u : (CalkinAlgebra ℂ H)ˣ) : CalkinAlgebra ℂ H) = mk ℂ H T.modulus := by
    rw [Units.val_mul, Units.inv_mul_eq_iff_eq_mul, hu, hw, ← map_mul, mul_def,
      polarFactor_comp_modulus]
  have hF : T.modulus.IsFredholm := isUnit_mk_iff.1 (hm ▸ Units.isUnit _)
  have h0 : T.modulus.index = 0 := index_eq_zero_of_isSelfAdjoint hF T.isSelfAdjoint_modulus
  rw [← mul_inv_cancel_left w u, map_mul, ofUnits_eq_one_of_index_eq_zero h0 hm, mul_one]

/-- The class in the Calkin algebra of the polar factor `U` of a Fredholm operator `T` is a unit,
since the defects `1 - U⋆U` and `1 - UU⋆` are the projections onto the finite-dimensional kernels of
`T` and `T†`. -/
private theorem exists_coe_eq_mk_polarFactor {T : H →L[ℂ] H} (hT : T.IsFredholm) :
    ∃ w : (CalkinAlgebra ℂ H)ˣ, (w : CalkinAlgebra ℂ H) = mk ℂ H T.polarFactor := by
  refine ⟨⟨mk ℂ H T.polarFactor, mk ℂ H (star T.polarFactor), ?_, ?_⟩, rfl⟩
  · rw [← map_mul, ← map_one (mk ℂ H), eq_comm, mk_eq_mk_iff,
      ← coe_compactStarProjection_ker_adjoint hT.adjoint.finite_ker]
    exact mem_compactOperatorIdeal.1 (SetLike.coe_mem _)
  · rw [← map_mul, ← map_one (mk ℂ H), eq_comm, mk_eq_mk_iff,
      ← coe_compactStarProjection_ker hT.finite_ker]
    exact mem_compactOperatorIdeal.1 (SetLike.coe_mem _)

/-- **The index boundary**: the index map of the Calkin extension sends the class of a Fredholm
operator `T` on a complex Hilbert space to `[P_{ker T}] - [P_{ker T†}]` in `K₀(K(H))`, where the
class of a projection of `K(H)` is that of the `1 × 1` matrix over `K(H)⁺` with this entry. -/
theorem coe_indexMap_ofUnits {T : H →L[ℂ] H} (hT : T.IsFredholm)
    {u : (CalkinAlgebra ℂ H)ˣ} (hu : (u : CalkinAlgebra ℂ H) = mk ℂ H T) :
    (indexMap H (.ofMul (UnitizationKOne.ofUnits ℂ (CalkinAlgebra ℂ H) u)) :
        ProjectionKZero (Unitization ℂ (compactOperatorIdeal ℂ H))) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk
          (diagonal fun _ : Fin 1 ↦ (T.ker.compactStarProjection hT.finite_ker :
            Unitization ℂ (compactOperatorIdeal ℂ H)))
          (isStarProjection_diagonal_iff.2 fun _ ↦
            (Submodule.isStarProjection_compactStarProjection _ _).inr)) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk
          (diagonal fun _ : Fin 1 ↦ ((T†).ker.compactStarProjection hT.adjoint.finite_ker :
            Unitization ℂ (compactOperatorIdeal ℂ H)))
          (isStarProjection_diagonal_iff.2 fun _ ↦
            (Submodule.isStarProjection_compactStarProjection _ _).inr)) := by
  obtain ⟨w, hw⟩ := exists_coe_eq_mk_polarFactor hT
  rw [ofUnits_eq_ofUnits_of_coe_eq_mk_polarFactor hu hw]
  refine UnitizationKOne.coe_indexMap_ofUnits _ _ _ (v := T.polarFactor) ?_
    (Submodule.isStarProjection_compactStarProjection _ _)
    (Submodule.isStarProjection_compactStarProjection _ _) ?_ ?_
  · rw [hw, StarAlgHom.coe_toNonUnitalStarAlgHom, coe_mkStarAlgHom]
  · rw [TwoSidedIdeal.starAlgHom_apply, coe_compactStarProjection_ker]
  · rw [TwoSidedIdeal.starAlgHom_apply, coe_compactStarProjection_ker_adjoint]

end CalkinAlgebra

end TauCeti
