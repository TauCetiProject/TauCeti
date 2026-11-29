/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.QuotientNorm

/-!
# Exactness passes to inductive limits with injective connecting maps

Let `L` be the C*-inductive limit (`TauCeti.CStarInductiveLimit`) of a directed system of
C*-algebras `A i` whose connecting maps are injective. If every `A i` is exact, so is `L`
(Blackadar IV.3.4.5, the case of injective connecting maps).

The proof uses the quotient-norm formulation of exactness
(`TauCeti.CStarAlgebra.isExact_iff_norm_map_mkStarAlgHom_eq_infDist`). For a closed ideal `J` of
`B`, the elements `u ∈ L ⊗min B` at which the norm of the image in `L ⊗min (B/J)` equals the
distance to the image of `L ⊗min J` form a closed set. It contains the image of each
`A i ⊗min B`: the map `A i ⊗min B → L ⊗min B` is isometric, since `A i → L` is injective
(`TauCeti.CStarInductiveLimit.of_injective`, `TauCeti.MinTensorProduct.norm_map`), and it sends the
image of `A i ⊗min J` into that of `L ⊗min J`, so exactness of `A i` gives the inequality that is
not automatic. These images are directed and their union is dense
(`TauCeti.CStarInductiveLimit.dense_iUnion_range_minTensorProductMap`, which holds for every
directed system), so the set is everything.

## Main statements

* `TauCeti.CStarInductiveLimit.dense_iUnion_range_minTensorProductMap`: the images of the
  `A i ⊗min B` are dense in `L ⊗min B`.
* `TauCeti.CStarInductiveLimit.isExact`: the inductive limit of exact C*-algebras along injective
  connecting maps is exact.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  IV.3.4.5.
-/

public section

open TensorProduct
open scoped CStarAlgebra

universe w

namespace TauCeti

namespace CStarInductiveLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]
  {B : Type*} [NonUnitalCStarAlgebra B]

open MinTensorProduct

/-- For `i ≤ j`, the image of `A i ⊗min B` in `(lim A) ⊗min B` lies in the image of
`A j ⊗min B`. -/
theorem range_minTensorProductMap_subset {i j : ι} (h : i ≤ j) :
    Set.range (MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ B)) ⊆
      Set.range (MinTensorProduct.map (of A f j) (NonUnitalStarAlgHom.id ℂ B)) := by
  rintro _ ⟨u, rfl⟩
  refine ⟨MinTensorProduct.map (NonUnitalStarAlgHom.ofClass (f i j h) :
    A i →⋆ₙₐ[ℂ] A j) (NonUnitalStarAlgHom.id ℂ B) u, ?_⟩
  rw [MinTensorProduct.map_map]
  congr 2
  exact NonUnitalStarAlgHom.ext fun a ↦ of_f h a

variable (A f B) in
/-- The images of the minimal tensor products `A i ⊗min B` are dense in `(lim A) ⊗min B`. -/
theorem dense_iUnion_range_minTensorProductMap :
    Dense (⋃ i, Set.range (MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ B))) := by
  let S : ι → NonUnitalStarSubalgebra ℂ (MinTensorProduct (CStarInductiveLimit A f) B) :=
    fun i ↦ (MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ B)).range
  have hS : Directed (· ≤ ·) S := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨k, fun x hx ↦ range_minTensorProductMap_subset hik hx,
      fun x hx ↦ range_minTensorProductMap_subset hjk hx⟩
  have hU : (⋃ i, Set.range (MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ B))) =
      ((⨆ i, S i : NonUnitalStarSubalgebra ℂ _) : Set _) := by
    rw [NonUnitalStarSubalgebra.coe_iSup_of_directed hS]
    simp [S, NonUnitalStarAlgHom.coe_range]
  rw [hU]
  set U := (⨆ i, S i : NonUnitalStarSubalgebra ℂ _)
  have htmul (a : CStarInductiveLimit A f) (b : B) :
      CStarTensorProduct.of (minCStarTensorNorm _ B) (a ⊗ₜ[ℂ] b) ∈ closure (U : Set _) := by
    let g : CStarInductiveLimit A f →+ MinTensorProduct (CStarInductiveLimit A f) B :=
      (CStarTensorProduct.of (minCStarTensorNorm (CStarInductiveLimit A f) B) :
        CStarInductiveLimit A f ⊗[ℂ] B →+ MinTensorProduct (CStarInductiveLimit A f) B).comp
        ((TensorProduct.mk ℂ (CStarInductiveLimit A f) B).flip b).toAddMonoidHom
    have hg : Continuous g := AddMonoidHomClass.continuous_of_bound g ‖b‖ fun a ↦ by
      simp [g, mul_comm]
    refine map_mem_closure (f := ⇑g) hg (dense_iUnion_range_of A f a) ?_
    rintro _ ⟨_, ⟨i, rfl⟩, a, rfl⟩
    refine le_iSup S i ⟨CStarTensorProduct.of _ (a ⊗ₜ b), ?_⟩
    exact MinTensorProduct.map_of_tmul _ _ a b
  have hrange : Set.range (CStarTensorProduct.of (minCStarTensorNorm (CStarInductiveLimit A f) B)) ⊆
      closure (U : Set _) := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact htmul a b
    | add x y hx hy =>
      rw [map_add]
      exact U.topologicalClosure.add_mem hx hy
  exact fun u ↦ closure_minimal hrange isClosed_closure (CStarTensorProduct.denseRange_of u)

open TwoSidedIdeal.Quotient MinTensorProduct in
/-- **Exactness passes to inductive limits with injective connecting maps** (Blackadar
IV.3.4.5): if the connecting maps are injective and every `A i` is exact, the C*-inductive limit
is exact. -/
theorem isExact (hf : ∀ i j (h : i ≤ j), Function.Injective (f i j h))
    [∀ i, CStarAlgebra.IsExact.{w} (A i)] :
    CStarAlgebra.IsExact.{w} (CStarInductiveLimit A f) := by
  refine CStarAlgebra.isExact_iff_norm_map_mkStarAlgHom_eq_infDist.2 fun B _ J _ ↦ ?_
  set L := CStarInductiveLimit A f
  set q := MinTensorProduct.map (NonUnitalStarAlgHom.id ℂ L) (mkStarAlgHom J)
  set R := Set.range (MinTensorProduct.map (NonUnitalStarAlgHom.id ℂ L) J.starAlgHom)
  have hclosed : IsClosed {u : MinTensorProduct L B | ‖q u‖ = Metric.infDist u R} :=
    isClosed_eq (continuous_norm.comp (map_continuous _)) (Metric.continuous_infDist_pt R)
  have hsub : (⋃ i, Set.range (MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ B))) ⊆
      {u | ‖q u‖ = Metric.infDist u R} := by
    rintro _ ⟨_, ⟨i, rfl⟩, v, rfl⟩
    have hinj : Function.Injective (of A f i) := of_injective fun j h ↦ hf i j h
    set Φ := MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ B)
    have hΦ : Isometry Φ :=
      AddMonoidHomClass.isometry_of_norm Φ (MinTensorProduct.norm_map hinj fun _ _ h ↦ h)
    refine le_antisymm (norm_map_mkStarAlgHom_le_infDist J _) ?_
    have hnorm : ‖q (Φ v)‖ =
        ‖MinTensorProduct.map (NonUnitalStarAlgHom.id ℂ (A i)) (mkStarAlgHom J) v‖ := by
      rw [← MinTensorProduct.norm_map hinj (ψ := NonUnitalStarAlgHom.id ℂ (B ⧸ J)) fun _ _ h ↦ h,
        MinTensorProduct.map_map, MinTensorProduct.map_map]
      rfl
    rw [hnorm, CStarAlgebra.IsExact.norm_map_mkStarAlgHom_eq_infDist J v,
      ← Metric.infDist_image hΦ]
    refine Metric.infDist_le_infDist_of_subset ?_ ((Set.range_nonempty _).image _)
    rintro _ ⟨_, ⟨w', rfl⟩, rfl⟩
    refine ⟨MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ J) w', ?_⟩
    simp only [Φ, MinTensorProduct.map_map]
    rfl
  exact fun u ↦ closure_minimal hsub hclosed (dense_iUnion_range_minTensorProductMap A f B u)

end CStarInductiveLimit

end TauCeti
