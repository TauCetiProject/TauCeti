/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homogeneity
public import TauCeti.Geometry.Manifold.Instances.Sphere.Stereographic
import TauCeti.Geometry.Sphere.Connected

/-!
# Two-point homogeneity of unit spheres

A compactly supported smooth diffeotopy can take any ordered pair of distinct points
on a positive-dimensional unit sphere to any other such pair.
-/

public section

open Set Function Metric
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]

/-- A compactly supported diffeotopy of a positive-dimensional unit sphere takes any injective
pair of points to any other. -/
theorem exists_diffeotopy_final_apply_eq_of_injective_sphere
    (x y : Fin 2 → sphere (0 : E) 1)
    (hx : Injective x) (hy : Injective y) :
    ∃ (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
      (K : Set (sphere (0 : E) 1)), IsCompact K ∧
      (∀ t, ∀ z ∉ K, Φ (t, z) = z) ∧ ∀ i, Φ.final (x i) = y i := by
  have : ConnectedSpace (sphere (0 : E) 1) :=
    TauCeti.connectedSpace_sphere (E := E) n
  obtain ⟨Φ, K, hK, hΦK, hΦ⟩ := exists_diffeotopy_final_apply_eq
    (I := 𝓡 n) (n := ∞) (m := ⊤) le_top le_rfl (x 0) (y 0)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hstart : Φ.final (x 1) ∈ ({y 0}ᶜ : Set _) := by
    rw [mem_compl_iff, mem_singleton_iff, ← hΦ]
    exact Φ.final.injective.ne (hx.ne hne)
  have hend : y 1 ∈ ({y 0}ᶜ : Set _) := by
    rw [mem_compl_iff, mem_singleton_iff]
    exact hy.ne hne
  have hpre : IsPreconnected ({y 0}ᶜ : Set _) := by
    rw [← range_sphereBall (n := n) (y 0)]
    exact isPreconnected_range (isOpenEmbedding_sphereBall (n := n) (y 0)).continuous
  obtain ⟨Ψ, L, hL, hLU, hΨL, hΨ⟩ :=
    exists_diffeotopy_final_apply_eq_of_isPreconnected
      (I := 𝓡 n) (n := ∞) (m := ⊤) le_top le_rfl
      isClosed_singleton.isOpen_compl hpre hstart hend
  refine ⟨Φ.trans Ψ, K ∪ L, hK.union hL, ?_, ?_⟩
  · intro t z hz
    have hzK : z ∉ K := fun h ↦ hz (Or.inl h)
    have hzL : z ∉ L := fun h ↦ hz (Or.inr h)
    simp only [Diffeotopy.trans_apply, hΦK t hzK, id_eq, hΨL t hzL]
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, comp_apply, hΦ, Diffeotopy.final_apply]
      exact hΨL 1 (fun hyL ↦ (hLU hyL) rfl)
    · simpa only [Diffeotopy.final_trans, Diffeomorph.coe_trans, comp_apply] using hΨ

end TauCeti
