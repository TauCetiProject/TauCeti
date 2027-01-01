/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# Inner conjugacy in a direct sum of Lie ideals

A finite internal direct sum of Lie ideals admits independent inner actions on its summands.
Thus simultaneous inner conjugacy of a family of elements can be tested one ideal at a time.
For an `sl₂` triple in a semisimple Lie algebra this lets one use a different test module on
each simple ideal, pulled back along the Lie algebra projection. Even isomorphic ideals retain
their separate labels.

The argument uses the generators of `TauCeti.intLieAlgebra`. An ad-nilpotent element of an
ideal is still ad-nilpotent in the ambient algebra, and its exponential acts trivially on the
other ideals.
-/

public section

open TauCeti LieAlgebra LinearMap.GeneralLinearGroup

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable [LieAlgebra ℚ L]

/-- An inner automorphism descends along any surjective Lie homomorphism. -/
theorem LieHom.exists_mem_intLieAlgebra_of_surjective {M : Type*} [LieRing M] [LieAlgebra R M]
    [LieAlgebra ℚ M] (p : L →ₗ⁅R⁆ M) (hp : Function.Surjective p)
    {g : LinearMap.GeneralLinearGroup R L} (hg : g ∈ intLieAlgebra R L) :
    ∃ u ∈ intLieAlgebra R M, ∀ x : L, p (g • x) = u • p x := by
  induction hg using intLieAlgebra_induction with
  | expAd x hx =>
    have hy := p.isNilpotent_ad_of_surjective hp hx
    refine ⟨_, ofLinearEquiv_expAd_mem_intLieAlgebra _ hy, fun y ↦ ?_⟩
    rw [ofLinearEquiv_smul, ofLinearEquiv_smul]
    exact p.map_expAd hx.exists_pow_apply_eq_zero hy.exists_pow_apply_eq_zero y
  | one => exact ⟨1, one_mem _, fun x ↦ by simp⟩
  | mul g k _ _ ih ik =>
    obtain ⟨u, hu, hgu⟩ := ih
    obtain ⟨v, hv, hkv⟩ := ik
    exact ⟨u * v, mul_mem hu hv, fun x ↦ by rw [mul_smul, hgu, hkv, mul_smul]⟩
  | inv g _ ih =>
    obtain ⟨u, hu, hgu⟩ := ih
    exact ⟨u⁻¹, inv_mem hu, fun x ↦ by rw [eq_inv_smul_iff, ← hgu, smul_inv_smul]⟩

/-- An inner automorphism of an ideal extends to an inner automorphism fixing the
centralizer of the ideal pointwise. No complementary ideal is required. -/
theorem LieIdeal.exists_mem_intLieAlgebra_extension (I : LieIdeal R L) [LieAlgebra ℚ I]
    {u : LinearMap.GeneralLinearGroup R I} (hu : u ∈ intLieAlgebra R I) :
    ∃ g ∈ intLieAlgebra R L, (∀ x : I, g • (x : L) = (u • x : I)) ∧
      ∀ y : L, (∀ x : I, ⁅(x : L), y⁆ = 0) → g • y = y := by
  induction hu using intLieAlgebra_induction with
  | expAd x hx =>
    have hy := I.isNilpotent_ad_iff.mp hx
    refine ⟨_, ofLinearEquiv_expAd_mem_intLieAlgebra _ hy, fun z ↦ ?_, fun y h ↦ ?_⟩
    · rw [ofLinearEquiv_smul, ofLinearEquiv_smul]
      exact (I.incl.map_expAd hx.exists_pow_apply_eq_zero hy.exists_pow_apply_eq_zero z).symm
    · rw [ofLinearEquiv_smul]
      exact expAd_apply_of_lie_eq_zero hy.exists_pow_apply_eq_zero (h x)
  | one => exact ⟨1, one_mem _, fun x ↦ by simp, fun y _ ↦ one_smul _ _⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨g, hg, hgu, hgfix⟩ := ihu
    obtain ⟨k, hk, hkv, hkfix⟩ := ihv
    exact ⟨g * k, mul_mem hg hk, fun x ↦ by rw [mul_smul, hkv, hgu, mul_smul],
      fun y hy ↦ by rw [mul_smul, hkfix y hy, hgfix y hy]⟩
  | inv u _ ih =>
    obtain ⟨g, hg, hgu, hfix⟩ := ih
    exact ⟨g⁻¹, inv_mem hg, fun x ↦ by rw [inv_smul_eq_iff, hgu, smul_inv_smul],
      fun y hy ↦ by rw [inv_smul_eq_iff, hfix y hy]⟩

namespace DirectSum.IsInternal

variable {ι : Type*} [DecidableEq ι] {I : ι → LieIdeal R L}
  (h : DirectSum.IsInternal fun i ↦ (I i).toSubmodule) [∀ i, LieAlgebra ℚ (I i)]

private theorem exists_mem_intLieAlgebra_finset (hd : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (u : ∀ i, intLieAlgebra R (I i)) (s : Finset ι) :
    ∃ g ∈ intLieAlgebra R L, ∀ i (x : I i),
      g • (x : L) = if i ∈ s then (↑((u i).val • x) : L) else (x : L) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun i x ↦ by simp⟩
  | @insert j s hj ih =>
    obtain ⟨g, hg, hgx⟩ := ih
    obtain ⟨k, hk, hkj, hfix⟩ := (I j).exists_mem_intLieAlgebra_extension (u j).property
    refine ⟨g * k, mul_mem hg hk, fun i x ↦ ?_⟩
    rw [mul_smul]
    by_cases hij : i = j
    · subst i
      rw [hkj, hgx, ite_eq_right hj, ite_eq_left (Finset.mem_insert_self ..)]
    · have hkx := hfix x fun y ↦ LieIdeal.lie_eq_zero_of_disjoint
        (hd (Ne.symm hij)) y.property x.property
      simp only [hkx, hgx, Finset.mem_insert, hij, false_or]

/-- Independent inner actions on finitely many ideal summands are realized by one inner
automorphism of the ambient Lie algebra. -/
theorem exists_mem_intLieAlgebra_of_components [Finite ι] (u : ∀ i, intLieAlgebra R (I i)) :
    ∃ g ∈ intLieAlgebra R L, ∀ i (x : L),
      h.lieIdealProjection i (g • x) = (u i).val • h.lieIdealProjection i x := by
  let := Fintype.ofFinite ι
  obtain ⟨g, hg, hgx⟩ := exists_mem_intLieAlgebra_finset
    (fun _ _ hij ↦ h.lieSubmodule_disjoint hij) u Finset.univ
  simp only [Finset.mem_univ, ite_true] at hgx
  refine ⟨g, hg, fun i x ↦ ?_⟩
  induction x using h.induction with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | mem j x hx =>
    let z : I j := ⟨x, hx⟩
    rw [hgx j z]
    by_cases hij : j = i
    · subst j
      rw [h.lieIdealProjection_apply_coe, h.lieIdealProjection_apply_coe i z]
    · rw [h.lieIdealProjection_apply_of_ne hij, h.lieIdealProjection_apply_of_ne hij z, smul_zero]

/-- Two families are simultaneously inner-conjugate exactly when their projections to
each ideal are simultaneously inner-conjugate. Taking a family of three elements tests
conjugacy of triples, with the same conjugator for all three entries in each factor. -/
theorem exists_mem_intLieAlgebra_smul_eq_iff [Finite ι] {α : Type*} (x y : α → L) :
    (∃ g ∈ intLieAlgebra R L, ∀ a, g • x a = y a) ↔
      ∀ i, ∃ u ∈ intLieAlgebra R (I i), ∀ a,
        u • h.lieIdealProjection i (x a) = h.lieIdealProjection i (y a) := by
  constructor
  · rintro ⟨g, hg, hxy⟩ i
    obtain ⟨u, hu, he⟩ := (h.lieIdealProjection i).exists_mem_intLieAlgebra_of_surjective
      (h.lieIdealProjection_surjective i) hg
    exact ⟨u, hu, fun a ↦ by rw [← he, hxy]⟩
  · intro hc
    choose u hu hxy using hc
    obtain ⟨g, hg, he⟩ := h.exists_mem_intLieAlgebra_of_components fun i ↦ ⟨u i, hu i⟩
    refine ⟨g, hg, fun a ↦ ?_⟩
    let := Fintype.ofFinite ι
    rw [← h.sum_lieModuleProjection_apply (g • x a), ← h.sum_lieModuleProjection_apply (y a)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [coe_lieIdealProjection_apply] using
      congrArg Subtype.val ((he i (x a)).trans (hxy i a))

end DirectSum.IsInternal
