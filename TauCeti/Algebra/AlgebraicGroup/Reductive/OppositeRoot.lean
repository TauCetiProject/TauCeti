/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
public import Mathlib.Algebra.Lie.Sl2
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.Lie.AdjointAction.CentralizerFiltration
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.RangeKer

/-!
# Opposite roots of a reductive group

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero. The
Killing form of `Lie G` is invariant under `T`, so it pairs the weight space of a character `α`
with that of a character `β` to zero unless `β = -α`. Its radical is the centre of `Lie G`, which
contains no root vector. Over an algebraic closure this shows that no nonzero root vector
commutes with the whole opposite root space. The conclusion descends because the Lie bracket and
root spaces commute with scalar extension. In particular, the negative of a root is a root.

A nonzero root vector `x` of a root `α` therefore belongs to an `sl₂`-triple `(h, x, y)` with `h`
in the zero weight space and `y` of weight `-α`. Indeed `h' = ⁅x, y'⁆ ≠ 0` for some `y'` of weight
`-α`, and `h'` acts on `x` by a scalar, which is nonzero: otherwise `h'` would be `ad`-nilpotent,
and it is also `ad`-semisimple, so it would be a central commutator. The representation theory of
the triple then shows that the bracket of root vectors of two roots `α` and `β` is nonzero as soon
as `α + β` is a weight.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_mem_adjointWeightSpace_neg_lie_ne_zero`: a nonzero root vector
  of the root `α` has a nonzero bracket with some vector of the root space of `-α`.
* `TauCeti.SplitMaximalTorus.ofAdd_neg_mem_nontrivialAdjointWeights_iff`: the negative of a root
  is a root.
* `TauCeti.SplitMaximalTorus.exists_forall_lie_eq_smul`: a vector of weight zero acts on the weight
  space of each character by a scalar which is additive in the character.
* `TauCeti.SplitMaximalTorus.exists_isSl2Triple_of_mem_adjointWeightSpace`: a nonzero root vector
  is the raising element of an `sl₂`-triple of weight vectors.
* `TauCeti.SplitMaximalTorus.lie_ne_zero_of_mem_adjointWeightSpace`: `⁅x, z⁆ ≠ 0` for nonzero root
  vectors `x` and `z` of roots `α` and `β` such that `α + β` is a weight.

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
      Derivation.adjointWeightSpace (T.baseChange K).coordinateMap.hom (Multiplicative.ofAdd α) :=
    T.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace K hx 1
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
      LinearEquiv.coe_toLinearMap, ← Derivation.cotangentDualBaseChangeEquiv_bracket,
      LieAlgebra.ExtendScalars.bracket_tmul, h v hv, TensorProduct.tmul_zero, map_zero]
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

/-- In a reductive group over a field of characteristic zero, a vector `h` of weight zero for a
split maximal torus acts on the weight space of each character `χ` by a scalar `c χ`, and `c` is
additive: it is the differential of the characters in the direction `h`. -/
theorem exists_forall_lie_eq_smul
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    {h : Dual k (Bialgebra.CotangentSpace k H)}
    (hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    ∃ c : (ULift.{u} (Fin r) →₀ ℤ) →+ k, ∀ (χ : ULift.{u} (Fin r) →₀ ℤ),
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ),
        ⁅h, x⁆ = c χ • x := by
  rw [T.mem_adjointWeightSpace_one_iff hH, lieSubalgebra_definingIdeal, LieHom.mem_range] at hh
  obtain ⟨e, he⟩ := hh
  refine ⟨AddMonoidHom.mk' (fun χ ↦ Bialgebra.CounitAlgebra.algEquivSelf k _ k
    (e (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1))) fun χ ψ ↦
      e.algEquivSelf_apply_single_mul _ _, fun χ x hx ↦ ?_⟩
  rw [derivationCompLieHom_apply] at he
  have := Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace e hx
  rwa [he, Derivation.cotangentDualLieEquiv_symm_apply, LinearEquiv.symm_apply_apply] at this

private theorem lie_lie_ne_zero_of_isAlgClosed [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)))
    (hxy : ⁅x, y⁆ ≠ 0) : ⁅x, ⁅x, y⁆⁆ ≠ 0 := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  intro h0
  have hn := isNilpotent_ad_lie_of_lie_lie_eq_zero (K := k) h0
  have h₁ : ⁅x, y⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 :=
    Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy
  obtain ⟨c, hc⟩ := T.exists_forall_lie_eq_smul hH h₁
  -- `⁅x, y⁆` is `ad`-nilpotent and acts by a scalar on every weight space, so it is central.
  have hz : LieAlgebra.ad k _ ⁅x, y⁆ = 0 := by
    -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
    let _ := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
    rw [← LinearMap.ker_eq_top, eq_top_iff,
      ← (Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSup_eq_top]
    refine iSup_le fun χ z hz ↦ ?_
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply, hc (Multiplicative.toAdd χ) z hz]
    by_contra hne
    have hz₀ : z ≠ 0 := fun h ↦ hne (by rw [h, smul_zero])
    have hev : (LieAlgebra.ad k _ ⁅x, y⁆).HasEigenvalue (c (Multiplicative.toAdd χ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector (x := z)
        ⟨Module.End.mem_eigenspace_iff.mpr (hc (Multiplicative.toAdd χ) z hz), hz₀⟩
    exact hne (by rw [(hev.isNilpotent_of_isNilpotent hn).eq_zero, zero_smul])
  have hmem : ⁅x, y⁆ ∈ LieAlgebra.center k (Dual k (Bialgebra.CotangentSpace k H)) ⊓
      LieAlgebra.derivedSeries k (Dual k (Bialgebra.CotangentSpace k H)) 1 := by
    refine ⟨?_, ?_⟩
    · refine (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun z ↦ ?_
      rw [← lie_skew, ← LieAlgebra.ad_apply k, hz, LinearMap.zero_apply, neg_zero]
    · exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  rw [center_inf_derivedSeries_eq_bot, LieSubmodule.mem_bot] at hmem
  exact hxy hmem

/-- A nonzero commutator `⁅x, y⁆` of vectors of opposite weights does not commute with `x`. -/
private theorem lie_lie_ne_zero
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)))
    (hxy : ⁅x, y⁆ ≠ 0) : ⁅x, ⁅x, y⁆⁆ ≠ 0 := by
  let K := AlgebraicClosure k
  have hlie (v w : Dual k (Bialgebra.CotangentSpace k H)) :
      ⁅Derivation.cotangentDualBaseChangeEquiv k K H (1 ⊗ₜ v),
          Derivation.cotangentDualBaseChangeEquiv k K H (1 ⊗ₜ w)⁆ =
        Derivation.cotangentDualBaseChangeEquiv k K H (1 ⊗ₜ ⁅v, w⁆) := by
    rw [← Derivation.cotangentDualBaseChangeEquiv_bracket, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul]
  have h := (T.baseChange K).lie_lie_ne_zero_of_isAlgClosed (hH.baseChange (K := K))
    (T.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace K hx 1)
    (T.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace K hy 1)
    (by rw [hlie]; simpa using hxy)
  rw [hlie, hlie] at h
  exact fun h0 ↦ h (by rw [h0, TensorProduct.tmul_zero, map_zero])

/-- **Root vectors belong to `sl₂`-triples of weight vectors.** In a reductive group over a field of
characteristic zero, a nonzero vector `x` of the weight space of a nonzero character `α` of a split
maximal torus is the raising element of an `sl₂`-triple `(h, x, y)` in which `h` has weight zero and
`y` has weight `-α`. -/
theorem exists_isSl2Triple_of_mem_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : x ≠ 0) :
    ∃ h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1,
      ∃ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)),
        IsSl2Triple h x y := by
  obtain ⟨y, hy, hxy⟩ := T.exists_mem_adjointWeightSpace_neg_lie_ne_zero hH hα hx hx₀
  have h₁ : ⁅x, y⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 :=
    Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy
  obtain ⟨c, hc⟩ := T.exists_forall_lie_eq_smul hH h₁
  have hcα : c α ≠ 0 := fun h ↦ T.lie_lie_ne_zero hH hx hy hxy <| by
    rw [← lie_skew, hc α x hx, h, zero_smul, neg_zero]
  -- Rescale `⁅x, y⁆` and `y` so that `⁅x, y⁆` acts on `x` by `2`.
  have hs : 2 / c α ≠ 0 := div_ne_zero two_ne_zero hcα
  refine ⟨(2 / c α) • ⁅x, y⁆, Submodule.smul_mem _ _ h₁, (2 / c α) • y, Submodule.smul_mem _ _ hy,
    smul_ne_zero hs hxy, lie_smul .., ?_, ?_⟩
  · rw [smul_lie, hc α x hx, smul_smul, div_mul_cancel₀ _ hcα, ofNat_smul_eq_nsmul]
  · rw [smul_lie, lie_smul, hc (-α) y hy, map_neg, neg_smul, smul_neg, smul_neg,
      smul_smul _ (c α), div_mul_cancel₀ _ hcα, ← ofNat_smul_eq_nsmul k 2, smul_comm]

/-- **The bracket of two root vectors is nonzero when the sum of the roots is a root.** In a
reductive group over a field of characteristic zero, let `x` and `z` be nonzero vectors of the
weight spaces of nonzero characters `α` and `β` of a split maximal torus. If `α + β` is a weight of
the Lie algebra, then `⁅x, z⁆ ≠ 0`. In particular `[𝔤_α, 𝔤_β] = 𝔤_{α + β}` if `α`, `β` and `α + β`
are roots. -/
theorem lie_ne_zero_of_mem_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α β : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (α + β)) ≠ ⊥)
    {x z : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : x ≠ 0)
    (hz : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β))
    (hz₀ : z ≠ 0) : ⁅x, z⁆ ≠ 0 := by
  -- Suppose `⁅x, z⁆ = 0` and embed `x` in a triple `(h, x, y)`. Then `z` is a primitive vector, so
  -- its weight `n` is a natural number.
  intro hxz
  obtain ⟨h, hh, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hα hx hx₀
  obtain ⟨c, hc⟩ := T.exists_forall_lie_eq_smul hH hh
  have hcα : c α = 2 := by
    have h := hc α x hx
    rw [t.lie_h_e_smul k] at h
    exact (smul_left_injective k hx₀ h).symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c β = n :=
    IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t) ⟨hz₀, hc β z hz, hxz⟩
  -- A nonzero vector `w` of weight `α + β` has `h`-weight `n + 2 > 0`, so `⁅y, w⁆` is nonzero.
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hαβ
  have hv : ⁅y, w⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β) :=
    Derivation.lie_mem_adjointWeightSpace_ofAdd (neg_add_cancel_left α β) hy hw
  have hv₀ : ⁅y, w⁆ ≠ 0 := fun h0 ↦ hw₀ <| Submodule.disjoint_def.mp
    (t.disjoint_ker_toEnd_f_eigenspace (K := k) (M := Dual k (Bialgebra.CotangentSpace k H))
      (μ := c (α + β)) fun m hm ↦ by
        rw [map_add, hcα, hn] at hm
        have : (2 + n + m : ℕ) = (0 : k) := by push_cast; rw [hm]; ring
        have := Nat.cast_eq_zero.mp this
        omega) w h0 (Module.End.mem_eigenspace_iff.mpr (hc _ w hw))
  -- It is a multiple of `z`, so it is killed by `x`. But no nonzero vector of the image of `y` is.
  obtain ⟨a, ha⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hβ hz hz₀ hv
  refine hv₀ (Submodule.disjoint_def.mp
    (t.symm.isCompl_range_ad_e_ker_ad_f (K := k)).disjoint _ ⟨w, rfl⟩ ?_)
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, ← ha, lie_smul, hxz, smul_zero]

end TauCeti.SplitMaximalTorus
