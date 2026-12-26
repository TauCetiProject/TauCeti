/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Opposite roots of a reductive group

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero. The
Killing form of `Lie G` is invariant under `T`, so it pairs the weight space of a character `α`
with that of a character `β` to zero unless `β = -α`. Its radical is the centre of `Lie G`, which
contains no root vector. Over an algebraic closure this shows that no nonzero root vector
commutes with the whole opposite root space. The conclusion descends because the Lie bracket and
root spaces commute with scalar extension. In particular, the negative of a root is a root.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_mem_adjointWeightSpace_neg_lie_ne_zero`: a nonzero root vector
  of the root `α` has a nonzero bracket with some vector of the root space of `-α`.
* `TauCeti.SplitMaximalTorus.ofAdd_neg_mem_nontrivialAdjointWeights_iff`: the negative of a root
  is a root.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§8.1–8.3.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

private theorem exists_mem_adjointWeightSpace_neg_lie_ne_zero_of_isAlgClosed [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : x ≠ 0) :
    ∃ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)),
      ⁅x, y⁆ ≠ 0 := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  let κ := killingForm k (Dual k (Bialgebra.CotangentSpace k H))
  -- The tangent vector `t i` of `T` acts on the weight space of `χ` by the `i`-th exponent of `χ`.
  let t (i : ULift.{u} (Fin r)) : Dual k (Bialgebra.CotangentSpace k H) :=
    Derivation.cotangentDualLieEquiv.symm (derivationComp (B := k) T.coordinateMap.hom
      (SplitTorus.tangentBasis (R := k) (B := k) i))
  have ht (i) {χ : ULift.{u} (Fin r) →₀ ℤ} {z : Dual k (Bialgebra.CotangentSpace k H)}
      (hz : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
      ⁅t i, z⁆ = (χ i : k) • z := by
    rw [Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace _ hz]
    exact congrArg (· • z) (SplitTorus.algEquivSelf_tangentBasis_single i (Multiplicative.ofAdd χ))
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hα
  have hi' : (α i : k) ≠ 0 := Int.cast_ne_zero.mpr hi
  -- A root vector is not central, so it is not in the radical of the Killing form.
  have hxκ : x ∉ LieIdeal.killingCompl k (Dual k (Bialgebra.CotangentSpace k H)) ⊤ := by
    rw [killingCompl_top_eq_center]
    exact fun h ↦ smul_ne_zero hi' hx₀
      ((ht i hx).symm.trans ((LieModule.mem_maxTrivSubmodule _ _ _ x).mp h _))
  obtain ⟨β, y, hy, hyx⟩ : ∃ β : ULift.{u} (Fin r) →₀ ℤ, ∃ y ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β), κ y x ≠ 0 := by
    by_contra! h
    refine hxκ ((LieIdeal.mem_killingCompl _ _ _).mpr fun z _ ↦ ?_)
    have hz : z ∈ ⨆ β, Derivation.adjointWeightSpace T.coordinateMap.hom β := by
      -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
      let _ := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
      rw [(Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSup_eq_top]
      exact Submodule.mem_top
    exact (iSup_le fun β y hy ↦ h (Multiplicative.toAdd β) y hy :
      (⨆ β, Derivation.adjointWeightSpace T.coordinateMap.hom β) ≤ LinearMap.ker (κ.flip x)) hz
  -- By invariance under `T`, the two weights are opposite.
  obtain rfl : β = -α := by
    refine eq_neg_of_add_eq_zero_left (Finsupp.ext fun j ↦ ?_)
    have h : κ ⁅y, t j⁆ x = κ y ⁅t j, x⁆ := LieModule.traceForm_apply_lie_apply _ _ _ y (t j) x
    rw [← lie_skew, ht j hy, ht j hx] at h
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at h
    have hmul : ((β j + α j : ℤ) : k) * κ y x = 0 := by
      push_cast
      linear_combination -h
    have h' := (mul_eq_zero.mp hmul).resolve_right hyx
    exact_mod_cast h'
  refine ⟨y, hy, fun h ↦ smul_ne_zero hi' hyx ?_⟩
  have h' : κ ⁅t i, x⁆ y = κ (t i) ⁅x, y⁆ := LieModule.traceForm_apply_lie_apply _ _ _ (t i) x y
  rwa [ht i hx, h, map_zero, map_smul, LinearMap.smul_apply, LieModule.traceForm_comm] at h'

/-- In a reductive group over a field of characteristic zero, a nonzero vector of the weight
space of a nonzero character of a split maximal torus has a nonzero bracket with some vector of
the opposite weight space. -/
theorem exists_mem_adjointWeightSpace_neg_lie_ne_zero
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : x ≠ 0) :
    ∃ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)),
      ⁅x, y⁆ ≠ 0 := by
  let K := AlgebraicClosure k
  let e := Derivation.cotangentDualBaseChangeEquiv k K H
  let xK := e (1 ⊗ₜ[k] x)
  have hxK : xK ∈
      Derivation.adjointWeightSpace (T.baseChange K).coordinateMap.hom
        (Multiplicative.ofAdd α) := by
    exact (T.adjointWeightSpace_baseChange K (Multiplicative.ofAdd α)).symm ▸
      Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem 1 hx)
  have hxK₀ : xK ≠ 0 := by
    intro h
    apply hx₀
    apply Module.Flat.tensorProduct_mk_injective k _ K
    rw [TensorProduct.mk_apply, TensorProduct.mk_apply, TensorProduct.tmul_zero]
    exact e.injective (h.trans e.map_zero.symm)
  obtain ⟨y, hy, hxy⟩ :=
    (T.baseChange K).exists_mem_adjointWeightSpace_neg_lie_ne_zero_of_isAlgClosed
      (hH.baseChange (K := K)) hα hxK hxK₀
  by_contra! h
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp
    ((T.adjointWeightSpace_baseChange K (Multiplicative.ofAdd (-α))) ▸ hy)
  apply hxy
  let bracket := LieAlgebra.ad K _ xK ∘ₗ e.toLinearMap
  have hker : (Derivation.adjointWeightSpace T.coordinateMap.hom
      (Multiplicative.ofAdd (-α))).baseChange K ≤ LinearMap.ker bracket := by
    rw [Submodule.baseChange_le_iff_le_comap]
    intro v hv
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mem_ker,
      TensorProduct.mk_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
      LinearEquiv.coe_toLinearMap]
    apply (Derivation.cotangentLinearEquiv (B := K)).injective
    simp only [map_zero, Derivation.cotangentLinearEquiv_bracket, xK, e,
      Derivation.cotangentLinearEquiv_cotangentDualBaseChangeEquiv, ← LieEquiv.map_lie,
      ← Derivation.tangentScalarExtensionEquiv_bracket, LieAlgebra.ExtendScalars.bracket_tmul,
      h v hv, TensorProduct.tmul_zero]
  exact hker hz

/-- **The negative of a root of a reductive group is a root**, for a split maximal torus over a
field of characteristic zero. -/
theorem ofAdd_neg_mem_nontrivialAdjointWeights_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ} :
    Multiplicative.ofAdd (-α) ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  suffices h : ∀ β : ULift.{u} (Fin r) →₀ ℤ,
      Multiplicative.ofAdd β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
      Multiplicative.ofAdd (-β) ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom from
    ⟨fun hα ↦ neg_neg α ▸ h _ hα, h α⟩
  intro β hβ
  rw [Derivation.mem_nontrivialAdjointWeights] at hβ ⊢
  have hβ₀ : β ≠ 0 := fun h ↦ hβ.1 (ofAdd_eq_one.mpr h)
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
  obtain ⟨y, hy, hxy⟩ := T.exists_mem_adjointWeightSpace_neg_lie_ne_zero hH hβ₀ hx hx₀
  exact ⟨fun h ↦ neg_ne_zero.mpr hβ₀ (ofAdd_eq_one.mp h), (Submodule.ne_bot_iff _).mpr
    ⟨y, hy, fun h ↦ hxy (by rw [h, lie_zero])⟩⟩

end TauCeti.SplitMaximalTorus
