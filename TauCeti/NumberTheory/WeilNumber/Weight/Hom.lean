/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Weight.Spectrum
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import TauCeti.LinearAlgebra.Charpoly.Hom
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.Data.Multiset.Bind

/-!
# Weights on a Hom space

The weights of the action on `Hom(V, W)` are target weights minus source weights.
We compute both the multiset and its support, and deduce stability of real and Weil
purity under Hom. In particular the endomorphisms of a pure object have weight zero.

See P. Deligne, *La conjecture de Weil. II*, §1.2, Stabilités (1.2.5)(ii).
-/

public section

open Module TauCeti
open scoped Pointwise

namespace LinearEquiv

variable {R V W Ω : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Free R V]
  [Module.Finite R V] [AddCommGroup W] [Module R W] [Free R W] [Module.Finite R W]
  [Field Ω] [Algebra R Ω] {ι : Ω →+* ℂ} {q : ℝ}
  (F : V ≃ₗ[R] V) (G : W ≃ₗ[R] W)
  (hF : (F.toLinearMap.charpoly.map (algebraMap R Ω)).Splits)
  (hG : (G.toLinearMap.charpoly.map (algebraMap R Ω)).Splits)

include hF hG

/-- Each ordered pair of characteristic roots contributes its weight difference,
including when distinct pairs give the same difference. -/
theorem map_iotaWeight_aroots_charpoly_arrowCongr :
    ((F.arrowCongr G : (V →ₗ[R] W) ≃ₗ[R] (V →ₗ[R] W)).toLinearMap.charpoly.aroots Ω).map
      (iotaWeight ι q) =
      ((F.toLinearMap.charpoly.aroots Ω).map (iotaWeight ι q) ×ˢ
        (G.toLinearMap.charpoly.aroots Ω).map (iotaWeight ι q)).map fun p ↦ p.2 - p.1 := by
  rw [F.aroots_charpoly_arrowCongr G hF hG, ← Multiset.prodMap_map_product,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p hp ↦ ?_
  rw [Multiset.mem_product] at hp
  apply iotaWeight_div
  · exact fun h ↦ LinearMap.zero_notMem_aroots_charpoly
      ((End.isUnit_iff G.toLinearMap).mpr G.bijective) Ω (h ▸ hp.2)
  · exact fun h ↦ LinearMap.zero_notMem_aroots_charpoly
      ((End.isUnit_iff F.toLinearMap).mpr F.bijective) Ω (h ▸ hp.1)

/-- The real weight set on Hom is the pointwise difference of the two weight sets. -/
theorem iotaWeights_arrowCongr :
    ι.iotaWeights q (F.arrowCongr G : (V →ₗ[R] W) ≃ₗ[R] (V →ₗ[R] W)).toLinearMap =
      ι.iotaWeights q G.toLinearMap - ι.iotaWeights q F.toLinearMap := by
  rw [iotaWeights_def, F.map_iotaWeight_aroots_charpoly_arrowCongr G hF hG,
    iotaWeights_def, iotaWeights_def]
  ext x
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Prod.exists, Multiset.mem_product,
    Finset.mem_sub]
  grind

/-- If the source and target are real-pure of weights `a` and `b`, Hom is pure of weight
`b - a` for the same embedding. -/
theorem forall_isIotaPure_aroots_charpoly_arrowCongr {a b : ℝ}
    (hp : ∀ α ∈ F.toLinearMap.charpoly.aroots Ω, IsIotaPure ι q a α)
    (hq : ∀ β ∈ G.toLinearMap.charpoly.aroots Ω, IsIotaPure ι q b β) :
    ∀ z ∈ (F.arrowCongr G : (V →ₗ[R] W) ≃ₗ[R] (V →ₗ[R] W)).toLinearMap.charpoly.aroots Ω,
      IsIotaPure ι q (b - a) z := by
  rw [F.aroots_charpoly_arrowCongr G hF hG, Multiset.forall_mem_map_iff]
  intro p h
  rw [Multiset.mem_product] at h
  exact (hq _ h.2).div (hp _ h.1)

end LinearEquiv

/-- Hom between Weil-pure spaces is pure of the difference of their weights. -/
theorem TauCeti.IsPure.arrowCongr {K V W : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {F : V ≃ₗ[K] V} {G : W ≃ₗ[K] W} {q : ℝ} {n m : ℤ}
    (hF : IsPure q n F.toLinearMap) (hG : IsPure q m G.toLinearMap) :
    IsPure q (m - n) (F.arrowCongr G : (V →ₗ[K] W) ≃ₗ[K] (V →ₗ[K] W)).toLinearMap := by
  rw [isPure_iff_forall_mem_aroots (AlgebraicClosure K),
    F.aroots_charpoly_arrowCongr G (IsAlgClosed.splits _) (IsAlgClosed.splits _),
    Multiset.forall_mem_map_iff]
  intro p h
  rw [Multiset.mem_product] at h
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using
    (hG.isWeilNumber_of_mem_aroots h.2).mul (hF.isWeilNumber_of_mem_aroots h.1).inv
