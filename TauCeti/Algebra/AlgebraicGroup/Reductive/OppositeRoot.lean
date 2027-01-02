/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
public import Mathlib.Algebra.Lie.Sl2
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.AdjointAction.CentralizerFiltration
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap

/-!
# Opposite roots of a reductive group

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero. The
Killing form of `Lie G` is invariant under `T`, so it pairs the weight space of a character `α`
with that of a character `β` to zero unless `β = -α`. Its radical is the centre of `Lie G`, which
contains no root vector. Hence no nonzero root vector commutes with the whole opposite root space.
In particular, the negative of a root is a root.

A nonzero root vector `x` of a root `α` therefore belongs to an `sl₂`-triple `(h, x, y)` with `h`
in the zero weight space and `y` of weight `-α`. Indeed `h' = ⁅x, y'⁆ ≠ 0` for some `y'` of weight
`-α`, and `h'` acts on `x` by a scalar, which is nonzero: otherwise `h'` would be `ad`-nilpotent,
and it is also `ad`-semisimple, so it would be a central commutator. The representation theory of
the triple then shows that the bracket of root vectors of two roots `α` and `β` is nonzero as soon
as `α + β` is a weight.

## Main declarations

* `TauCeti.SplitMaximalTorus.killingForm_eq_zero_of_mem_adjointWeightSpace`: weight spaces of
  weights that are not opposite are orthogonal for the Killing form.
* `TauCeti.SplitMaximalTorus.exists_mem_adjointWeightSpace_neg_lie_ne_zero`: a nonzero root vector
  of the root `α` has a nonzero bracket with some vector of the root space of `-α`.
* `TauCeti.SplitMaximalTorus.ofAdd_neg_mem_nontrivialAdjointWeights_iff`: the negative of a root
  is a root. `TauCeti.SplitMaximalTorus.ofAdd_neg_mem_nontrivialAdjointWeights_iff_of_isDomain` is
  the same statement over a domain of characteristic zero.
* `TauCeti.SplitMaximalTorus.exists_isSl2Triple_of_mem_adjointWeightSpace`: a nonzero root vector
  is the raising element of an `sl₂`-triple of weight vectors.
* `TauCeti.SplitMaximalTorus.lie_ne_zero_of_mem_adjointWeightSpace`: `⁅x, z⁆ ≠ 0` for nonzero root
  vectors `x` and `z` of roots `α` and `β` such that `α + β` is a weight.
* `TauCeti.SplitMaximalTorus.adjointWeightSpace_add_le`: a Lie subalgebra which contains the
  weight spaces of two weights `α` and `β` with `α + β ≠ 0` contains the weight space of `α + β`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§8.1–8.3.
-/

public section

open Module

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **Adjoint weight spaces are orthogonal for the Killing form** unless their weights are
opposite: over a field of characteristic zero, the Killing form of `Lie G` pairs the weight spaces
of the characters `α` and `β` of a split maximal torus to zero when `α + β ≠ 0`. The group `G` need
not be reductive. -/
theorem killingForm_eq_zero_of_mem_adjointWeightSpace (T : SplitMaximalTorus k H r)
    {α β : ULift.{u} (Fin r) →₀ ℤ} (hαβ : α + β ≠ 0)
    {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β)) :
    killingForm k (Dual k (Bialgebra.CotangentSpace k H)) x y = 0 := by
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hαβ
  -- Some vector `t` of `Lie G` acts on the weight space of `χ` by the `j`-th exponent of `χ`.
  obtain ⟨t, ht⟩ := Derivation.exists_forall_lie_eq_apply_smul T.coordinateMap.hom
    ((Int.castAddHom k).comp (FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) j))
  let κ := killingForm k (Dual k (Bialgebra.CotangentSpace k H))
  -- Invariance under the torus gives `(α j + β j) κ(x, y) = 0`.
  have h : κ ⁅x, t⁆ y = κ x ⁅t, y⁆ := LieModule.traceForm_apply_lie_apply _ _ _ x t y
  rw [← lie_skew, ht α x hx, ht β y hy] at h
  simp only [AddMonoidHom.comp_apply, FunLike.evalAddMonoidHom_apply, Int.coe_castAddHom, map_neg,
    map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at h
  have hmul : ((α j + β j : ℤ) : k) * κ x y = 0 := by
    push_cast
    linear_combination -h
  exact (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hj)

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
  have := hH.hasCentralRadical_dual_cotangentSpace
  let κ := killingForm k (Dual k (Bialgebra.CotangentSpace k H))
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hα
  -- Some vector `t` of `Lie G` acts on the weight space of `χ` by the `i`-th exponent of `χ`.
  obtain ⟨t, ht'⟩ := Derivation.exists_forall_lie_eq_apply_smul
    (A := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
    ((Int.castAddHom k).comp (FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) i))
  have ht {χ : ULift.{u} (Fin r) →₀ ℤ} {z : Dual k (Bialgebra.CotangentSpace k H)}
      (hz : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
      ⁅t, z⁆ = (χ i : k) • z := ht' χ z hz
  have hi' : (α i : k) ≠ 0 := Int.cast_ne_zero.mpr hi
  -- A root vector is not central, so it is not in the radical of the Killing form.
  have hxκ : x ∉ LieIdeal.killingCompl k (Dual k (Bialgebra.CotangentSpace k H)) ⊤ := by
    rw [killingCompl_top_eq_center]
    exact fun h ↦ smul_ne_zero hi' hx₀
      ((ht hx).symm.trans ((LieModule.mem_maxTrivSubmodule _ _ _ x).mp h _))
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
  -- The Killing form pairs the two weight spaces nontrivially, so the weights are opposite.
  obtain rfl : β = -α := eq_neg_of_add_eq_zero_left <| by_contra fun h ↦
    hyx (T.killingForm_eq_zero_of_mem_adjointWeightSpace h hy hx)
  refine ⟨y, hy, fun h ↦ smul_ne_zero hi' hyx ?_⟩
  have h' : κ ⁅t, x⁆ y = κ t ⁅x, y⁆ := LieModule.traceForm_apply_lie_apply _ _ _ t x y
  rwa [ht hx, h, map_zero, map_smul, LinearMap.smul_apply, LieModule.traceForm_comm] at h'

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

/-- The negative of a root is a root, for a split maximal torus of a reductive group over a domain
of characteristic zero. Over a field this is `ofAdd_neg_mem_nontrivialAdjointWeights_iff`. -/
theorem ofAdd_neg_mem_nontrivialAdjointWeights_iff_of_isDomain {R : Type u} [CommRing R]
    [IsDomain R] [CharZero R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {α : ULift.{u} (Fin r) →₀ ℤ} :
    Multiplicative.ofAdd (-α) ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have : Algebra.Smooth R H := hH.smooth
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  rw [← nontrivialAdjointWeights_baseChange K T]
  exact (T.baseChange K).ofAdd_neg_mem_nontrivialAdjointWeights_iff
    (hH.baseChange K).reductiveCommHopfAlgProperty

/-- A nonzero commutator `⁅x, y⁆` of vectors of opposite weights does not commute with `x`. -/
private theorem lie_lie_ne_zero
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (-α)))
    (hxy : ⁅x, y⁆ ≠ 0) : ⁅x, ⁅x, y⁆⁆ ≠ 0 := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  intro h0
  have hn := isNilpotent_ad_lie_of_lie_lie_eq_zero (K := k) h0
  have h₁ : ⁅x, y⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
    simpa only [ofAdd_zero] using
      Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy
  -- `⁅x, y⁆` is `ad`-nilpotent and `ad`-semisimple, so it is central.
  have hz := Module.End.eq_zero_of_isNilpotent_isSemisimple hn
    (T.isSemisimple_ad_of_mem_adjointWeightSpace_one hH h₁)
  have hmem : ⁅x, y⁆ ∈ LieAlgebra.center k (Dual k (Bialgebra.CotangentSpace k H)) ⊓
      LieAlgebra.derivedSeries k (Dual k (Bialgebra.CotangentSpace k H)) 1 :=
    ⟨LieAlgebra.ad_eq_zero_iff.mp hz,
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)⟩
  rw [center_inf_derivedSeries_eq_bot, LieSubmodule.mem_bot] at hmem
  exact hxy hmem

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
  have h₁ : ⁅x, y⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
    simpa only [ofAdd_zero] using
      Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy
  obtain ⟨c, hc⟩ := T.exists_forall_lie_eq_smul hH h₁
  have hcα : c α ≠ 0 := fun h ↦ T.lie_lie_ne_zero hH hx hy hxy <| by
    rw [← lie_skew, hc α x hx, h, zero_smul, neg_zero]
  -- Rescale `⁅x, y⁆` and `y` so that `⁅x, y⁆` acts on `x` by `2`.
  have hs' {χ : ULift.{u} (Fin r) →₀ ℤ} {z : Dual k (Bialgebra.CotangentSpace k H)}
      (hz : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)) :
      ⁅(2 / c α) • ⁅x, y⁆, z⁆ = (2 / c α * c χ) • z := by
    rw [smul_lie, hc χ z hz, smul_smul]
  have hs : 2 / c α ≠ 0 := div_ne_zero two_ne_zero hcα
  refine ⟨(2 / c α) • ⁅x, y⁆, Submodule.smul_mem _ _ h₁, (2 / c α) • y, Submodule.smul_mem _ _ hy,
    smul_ne_zero hs hxy, lie_smul .., ?_, ?_⟩
  · rw [hs' hx, div_mul_cancel₀ _ hcα, ofNat_smul_eq_nsmul]
  · rw [hs' (Submodule.smul_mem _ _ hy), map_neg, mul_neg, div_mul_cancel₀ _ hcα, neg_smul,
      ofNat_smul_eq_nsmul]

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
  have hcα : c α = 2 := t.eq_two_of_lie_h_e_eq_smul (hc α x hx)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c β = n :=
    IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t) ⟨hz₀, hc β z hz, hxz⟩
  -- A nonzero vector `w` of weight `α + β` has `h`-weight `n + 2 > 0`, so `⁅y, w⁆` is nonzero.
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hαβ
  have hv : ⁅y, w⁆ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β) :=
    Derivation.lie_mem_adjointWeightSpace_ofAdd (neg_add_cancel_left α β) hy hw
  have hcw : c (α + β) = ((2 + n : ℤ) : k) := by
    rw [map_add, hcα, hn]
    norm_cast
  have hv₀ : ⁅y, w⁆ ≠ 0 := fun h0 ↦ hw₀ <| Submodule.disjoint_def.mp
    (t.isSl2TripleOrZero.disjoint_ker_toEnd_f_eigenspace_intCast (K := k)
      (M := Dual k (Bialgebra.CotangentSpace k H)) (j := 2 + n) (by omega)) w
    (by rw [LinearMap.mem_ker, LieModule.toEnd_apply_apply, h0])
    (by rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, hc _ w hw, hcw])
  -- It is a multiple of `z`, so it is killed by `x`. But no nonzero vector of the image of `y` is.
  obtain ⟨a, ha⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hβ hz hz₀ hv
  refine hv₀ (Submodule.disjoint_def.mp
    (t.symm.isCompl_range_ad_e_ker_ad_f (K := k)).disjoint _ ⟨w, LieAlgebra.ad_apply ..⟩ ?_)
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, ← ha, lie_smul, hxz, smul_zero]

/-- **The weight space of a nonzero sum of two weights is generated by the two weight spaces.** Let
`α` and `β` be weights of a split maximal torus on the Lie algebra of a reductive group over a field
of characteristic zero, with `α + β ≠ 0`. A Lie subalgebra which contains the weight spaces of `α`
and `β` contains the weight space of `α + β`. -/
theorem adjointWeightSpace_add_le
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α β : ULift.{u} (Fin r) →₀ ℤ} (hαβ : α + β ≠ 0)
    (hα : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ≠ ⊥)
    (hβ : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β) ≠ ⊥)
    {S : LieSubalgebra k (Dual k (Bialgebra.CotangentSpace k H))}
    (hαS : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) ≤
      S.toSubmodule)
    (hβS : Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β) ≤
      S.toSubmodule) :
    Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (α + β)) ≤
      S.toSubmodule := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · rwa [zero_add]
  rcases eq_or_ne β 0 with rfl | hβ₀
  · rwa [add_zero]
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz₀
  · exact zero_mem _
  obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  obtain ⟨c, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hαβ
    (Derivation.lie_mem_adjointWeightSpace_ofAdd (A := ULift.{u} (Fin r) →₀ ℤ) rfl hu hv)
    (T.lie_ne_zero_of_mem_adjointWeightSpace hH hα₀ hβ₀
      ((Submodule.ne_bot_iff _).mpr ⟨z, hz, hz₀⟩) hu hu₀ hv hv₀) hz
  exact S.smul_mem c (S.lie_mem (hαS hu) (hβS hv))

end TauCeti.SplitMaximalTorus
