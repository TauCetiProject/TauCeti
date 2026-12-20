/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation
public import TauCeti.LinearAlgebra.Span.Preconnected

/-!
# Generating transvections along a connected graph

Suppose a family of vectors is indexed by a preconnected graph, with nonzero pairing
along every edge. Over a field of characteristic different from two, the full
transvection subgroups along these vectors generate all transvections along their span.

This is the generation step in Lawrence–Venkatesh, Lemma 2.14. A parallelogram identity
for orthogonal directions replaces a density argument, so finite fields of odd
characteristic are allowed. The span may be degenerate and the graph may be infinite.
-/

public section

open Submodule

namespace LinearMap.BilinForm.IsAlt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {ω : LinearMap.BilinForm K V} (hω : ω.IsAlt)
  {S : Type*} [SetLike S ω.isometryGroup] [SubmonoidClass S ω.isometryGroup] {H : S}

/-- Perturb `x` by `z` in the old subspace, add `y`, then remove the perturbation. -/
private theorem transvection_add_of_neighbor {U : Submodule K V}
    (hU : ∀ u ∈ U, ∀ t, hω.symplecticTransvection u t ∈ H)
    {x y z : V} (hx : x ∈ U) (hz : z ∈ U)
    (hy : ∀ t, hω.symplecticTransvection y t ∈ H)
    (hxy : ω x y = 0) (hzy : ω z y ≠ 0) (hn : ω z (x + y) ≠ 0)
    (t : K) : hω.symplecticTransvection (x + y) t ∈ H := by
  have h₁ : ω (x + z) y ≠ 0 := by simpa [hxy] using hzy
  have h₂ : ω (-z) (x + z + y) ≠ 0 := by
    have e : ω (-z) (x + z + y) = -ω z (x + y) := by
      rw [map_neg, LinearMap.neg_apply, map_add, map_add, hω.self_eq_zero, add_zero, map_add]
    rwa [e, neg_ne_zero]
  have hp := hω.symplecticTransvection_add_mem_of_pairing_ne_zero (hU _ (U.add_mem hx hz)) hy h₁
  have h := hω.symplecticTransvection_add_mem_of_pairing_ne_zero (hU _ (U.neg_mem hz)) hp h₂ t
  rwa [show -z + (x + z + y) = x + y by module] at h

variable {ι : Type*} {G : SimpleGraph ι} {v : ι → V}

variable [NeZero (2 : K)]

/-- Adjoin a vector pairing nontrivially with the subspace already generated. -/
private theorem transvection_sup_span_singleton {U : Submodule K V}
    (hU : ∀ u ∈ U, ∀ t, hω.symplecticTransvection u t ∈ H) {v z : V}
    (hv : ∀ t, hω.symplecticTransvection v t ∈ H) (hz : z ∈ U) (hzv : ω z v ≠ 0) :
    ∀ w ∈ U ⊔ K ∙ v, ∀ t, hω.symplecticTransvection w t ∈ H := by
  intro w hw t
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp hw
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hy
  by_cases ha : a = 0
  · rw [ha, zero_smul, add_zero]
    exact hU x hx t
  have hy' := hω.symplecticTransvection_smul_mem hv a
  have hzy : ω z (a • v) ≠ 0 := by simpa [ha] using hzv
  by_cases hxy : ω x (a • v) = 0
  · by_cases hn : ω z (x + a • v) = 0
    · -- If z is orthogonal to the sum, it pairs nontrivially with the difference.
      have hd : ω z (x + -(a • v)) ≠ 0 := by
        have e : ω z (x + -(a • v)) = -(2 * ω z (a • v)) := by
          rw [map_add, add_eq_zero_iff_eq_neg] at hn
          rw [map_add, map_neg, hn, two_mul, neg_add]
        rw [e, neg_ne_zero]
        exact mul_ne_zero two_ne_zero hzy
      have hneg (r : K) : hω.symplecticTransvection (-(a • v)) r ∈ H := by
        simpa only [symplecticTransvection_neg] using hy' r
      have h := hω.transvection_add_of_neighbor hU hx hz hneg
        (by rw [map_neg, hxy, neg_zero]) (by rwa [map_neg, neg_ne_zero]) hd (-t)
      rw [← sub_eq_add_neg, ← symplecticTransvection_inv] at h
      have hp := mul_mem (mul_mem (hU x hx (2 * t)) (hy' (2 * t))) h
      rwa [← hω.symplecticTransvection_parallelogram hxy, mul_inv_cancel_right] at hp
    exact hω.transvection_add_of_neighbor hU hx hz hy' hxy hzy hn t
  exact hω.symplecticTransvection_add_mem_of_pairing_ne_zero (hU _ hx) hy' hxy t

/-- **Transvections along a connected graph.** If the pairing is nonzero along each edge
of a preconnected graph, a submonoid containing the transvection subgroup at each vertex
contains all transvections along the span. Neither the span nor the ambient space needs
to be nondegenerate. -/
theorem symplecticTransvection_mem_of_preconnected (hG : G.Preconnected)
    (hadj : ∀ ⦃i j⦄, G.Adj i j → ω (v i) (v j) ≠ 0)
    (hv : ∀ i t, hω.symplecticTransvection (v i) t ∈ H)
    {w : V} (hw : w ∈ span K (Set.range v)) (r : K) : hω.symplecticTransvection w r ∈ H := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [Set.range_eq_empty, span_empty, mem_bot] at hw
    rw [hw, symplecticTransvection_zero_left]
    exact one_mem H
  | inr h =>
    obtain ⟨i₀⟩ := h
    let P (U : Submodule K V) := ∀ u ∈ U, ∀ t, hω.symplecticTransvection u t ∈ H
    have h₀ : P (K ∙ v i₀) := by
      intro u hu
      obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
      exact hω.symplecticTransvection_smul_mem (hv i₀) a
    have step : ∀ U, P U → ∀ ⦃i j⦄, v i ∈ U → G.Adj i j → P (U ⊔ K ∙ v j) :=
      fun _ hU _ j hi hij ↦ hω.transvection_sup_span_singleton hU (hv j) hi (hadj hij)
    obtain ⟨W, -, hW, hw'⟩ := hG.exists_extension_of_mem_span step hw i₀ _
      h₀ (mem_span_singleton_self _)
    exact hW w hw' r

/-- Transvection subgroups along a connected spanning family generate the symplectic
group of a finite-dimensional nondegenerate alternating space. -/
theorem eq_top_of_symplecticTransvection_mem_of_preconnected [FiniteDimensional K V]
    (hnd : ω.Nondegenerate) (hG : G.Preconnected)
    (hadj : ∀ ⦃i j⦄, G.Adj i j → ω (v i) (v j) ≠ 0)
    (hspan : span K (Set.range v) = ⊤) {L : Subgroup ω.isometryGroup}
    (hv : ∀ i t, hω.symplecticTransvection (v i) t ∈ L) : L = ⊤ := by
  apply hω.eq_top_of_symplecticTransvection_mem hnd
  exact fun w ↦ hω.symplecticTransvection_mem_of_preconnected hG hadj hv
    (hspan ▸ mem_top (x := w))

end LinearMap.BilinForm.IsAlt
