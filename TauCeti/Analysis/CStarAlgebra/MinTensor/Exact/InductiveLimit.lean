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
(Blackadar IV.3.4.5, the case of injective connecting maps). This is a special case of a more
general statement: a C*-algebra `L` is exact when it carries injective maps `φ i : A i → L` from
exact C*-algebras whose ranges are directed and have dense union.

The proof uses the quotient-norm formulation of exactness
(`TauCeti.CStarAlgebra.isExact_iff_norm_map_mkStarAlgHom_eq_infDist`). For a closed ideal `J` of
`B`, the elements `u ∈ L ⊗min B` at which the norm of the image in `L ⊗min (B/J)` equals the
distance to the image of `L ⊗min J` form a closed set. It contains the image of each
`A i ⊗min B`: the map `A i ⊗min B → L ⊗min B` is isometric, since `φ i` is injective
(`TauCeti.MinTensorProduct.norm_map`), and it sends the image of `A i ⊗min J` into that of
`L ⊗min J`, so exactness of `A i` gives the inequality that is not automatic. These images are
directed, since `φ i` factors through `φ k` when its range lies in that of `φ k`, and their union
is dense, so the set is everything. For inductive limits the maps are the canonical maps
`TauCeti.CStarInductiveLimit.of`, injective by `TauCeti.CStarInductiveLimit.of_injective`, and the
density of the images of the `A i ⊗min B`
(`TauCeti.CStarInductiveLimit.dense_iUnion_range_minTensorProductMap`) holds for every directed
system.

## Main statements

* `TauCeti.CStarAlgebra.isExact_of_dense_iUnion_range`: a C*-algebra with a directed family of
  injective maps from exact C*-algebras whose ranges have dense union is exact.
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

open MinTensorProduct

section Directed

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalCStarAlgebra (A i)] {L : Type*}
  [NonUnitalCStarAlgebra L] {B : Type*} [NonUnitalCStarAlgebra B]

/-- If the ranges of the maps `A i ⊗min B → L ⊗min B` induced by `φ i : A i → L` are directed and
the ranges of the `φ i` have dense union, then the ranges of the induced maps have dense union. -/
private theorem dense_iUnion_range_map_of_directed [Nonempty ι] (φ : ∀ i, A i →⋆ₙₐ[ℂ] L)
    (hdir : Directed (· ≤ ·)
      fun i ↦ (MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B)).range)
    (hd : Dense (⋃ i, Set.range (φ i))) :
    Dense (⋃ i, Set.range (MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B))) := by
  set S := fun i ↦ (MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B)).range
  have hU : (⋃ i, Set.range (MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B))) =
      ((⨆ i, S i : NonUnitalStarSubalgebra ℂ _) : Set _) := by
    rw [NonUnitalStarSubalgebra.coe_iSup_of_directed hdir]
    simp [S, NonUnitalStarAlgHom.coe_range]
  rw [hU]
  set U := (⨆ i, S i : NonUnitalStarSubalgebra ℂ _)
  have htmul (a : L) (b : B) :
      CStarTensorProduct.of (minCStarTensorNorm _ B) (a ⊗ₜ[ℂ] b) ∈ closure (U : Set _) := by
    let g : L →+ MinTensorProduct L B :=
      (CStarTensorProduct.of (minCStarTensorNorm L B) : L ⊗[ℂ] B →+ MinTensorProduct L B).comp
        ((TensorProduct.mk ℂ L B).flip b).toAddMonoidHom
    have hg : Continuous g := AddMonoidHomClass.continuous_of_bound g ‖b‖ fun a ↦ by
      simp [g, mul_comm]
    refine map_mem_closure (f := ⇑g) hg (hd a) ?_
    rintro _ ⟨_, ⟨i, rfl⟩, a, rfl⟩
    refine le_iSup S i ⟨CStarTensorProduct.of _ (a ⊗ₜ b), ?_⟩
    exact MinTensorProduct.map_of_tmul _ _ a b
  have hrange : Set.range (CStarTensorProduct.of (minCStarTensorNorm L B)) ⊆
      closure (U : Set _) := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact htmul a b
    | add x y hx hy =>
      rw [map_add]
      exact U.topologicalClosure.add_mem hx hy
  exact fun u ↦ closure_minimal hrange isClosed_closure (CStarTensorProduct.denseRange_of u)

open TwoSidedIdeal.Quotient in
/-- **Exactness of a dense directed union of exact C*-algebras**: if `φ i : A i → L` are injective,
their ranges are directed with dense union, and every `A i` is exact, then `L` is exact. -/
theorem CStarAlgebra.isExact_of_dense_iUnion_range (φ : ∀ i, A i →⋆ₙₐ[ℂ] L)
    (hφ : ∀ i, Function.Injective (φ i)) (hdir : Directed (· ≤ ·) fun i ↦ (φ i).range)
    (hd : Dense (⋃ i, Set.range (φ i))) [∀ i, CStarAlgebra.IsExact.{w} (A i)] :
    CStarAlgebra.IsExact.{w} L := by
  refine CStarAlgebra.isExact_iff_norm_map_mkStarAlgHom_eq_infDist.2 fun B _ J _ ↦ ?_
  set q := MinTensorProduct.map (NonUnitalStarAlgHom.id ℂ L) (mkStarAlgHom J)
  set R := Set.range (MinTensorProduct.map (NonUnitalStarAlgHom.id ℂ L) J.starAlgHom)
  obtain ⟨i₀, -⟩ := Set.mem_iUnion.1 hd.nonempty.some_mem
  have : Nonempty ι := ⟨i₀⟩
  have hle {i k : ι} (h : (φ i).range ≤ (φ k).range) :
      (MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B)).range ≤
        (MinTensorProduct.map (φ k) (NonUnitalStarAlgHom.id ℂ B)).range := by
    let e := StarAlgEquiv.ofInjective' (φ k) (hφ k)
    let c := (φ i).codRestrict (φ k).range fun x ↦ h ⟨x, rfl⟩
    let g : A i →⋆ₙₐ[ℂ] A k := (NonUnitalStarAlgHom.ofClass e.symm).comp c
    have hg : (φ k).comp g = φ i :=
      NonUnitalStarAlgHom.ext fun x ↦ congrArg Subtype.val (e.apply_symm_apply (c x))
    rw [← SetLike.coe_subset_coe, NonUnitalStarAlgHom.coe_range, NonUnitalStarAlgHom.coe_range]
    rintro _ ⟨u, rfl⟩
    refine ⟨MinTensorProduct.map g (NonUnitalStarAlgHom.id ℂ B) u, ?_⟩
    rw [MinTensorProduct.map_map, hg, NonUnitalStarAlgHom.id_comp]
  have hdirB : Directed (· ≤ ·)
      fun i ↦ (MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B)).range :=
    fun i j ↦ (hdir i j).imp fun _ ⟨hik, hjk⟩ ↦ ⟨hle hik, hle hjk⟩
  have hclosed : IsClosed {u : MinTensorProduct L B | ‖q u‖ = Metric.infDist u R} :=
    isClosed_eq (continuous_norm.comp (map_continuous _)) (Metric.continuous_infDist_pt R)
  have hsub : (⋃ i, Set.range (MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B))) ⊆
      {u | ‖q u‖ = Metric.infDist u R} := by
    rintro _ ⟨_, ⟨i, rfl⟩, v, rfl⟩
    set Φ := MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ B)
    have hΦ : Isometry Φ :=
      AddMonoidHomClass.isometry_of_norm Φ (MinTensorProduct.norm_map (hφ i) fun _ _ h ↦ h)
    refine le_antisymm (norm_map_mkStarAlgHom_le_infDist J _) ?_
    have hnorm : ‖q (Φ v)‖ =
        ‖MinTensorProduct.map (NonUnitalStarAlgHom.id ℂ (A i)) (mkStarAlgHom J) v‖ := by
      rw [← MinTensorProduct.norm_map (hφ i) (ψ := NonUnitalStarAlgHom.id ℂ (B ⧸ J))
        fun _ _ h ↦ h, MinTensorProduct.map_map, MinTensorProduct.map_map]
      simp only [NonUnitalStarAlgHom.id_comp, NonUnitalStarAlgHom.comp_id]
    rw [hnorm, CStarAlgebra.IsExact.norm_map_mkStarAlgHom_eq_infDist J v,
      ← Metric.infDist_image hΦ]
    refine Metric.infDist_le_infDist_of_subset ?_ ((Set.range_nonempty _).image _)
    rintro _ ⟨_, ⟨w', rfl⟩, rfl⟩
    refine ⟨MinTensorProduct.map (φ i) (NonUnitalStarAlgHom.id ℂ J) w', ?_⟩
    simp only [Φ, MinTensorProduct.map_map, NonUnitalStarAlgHom.id_comp,
      NonUnitalStarAlgHom.comp_id]
  exact fun u ↦ closure_minimal hsub hclosed (dense_iUnion_range_map_of_directed φ hdirB hd u)

end Directed

namespace CStarInductiveLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]
  {B : Type*} [NonUnitalCStarAlgebra B]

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
    Dense (⋃ i, Set.range (MinTensorProduct.map (of A f i) (NonUnitalStarAlgHom.id ℂ B))) :=
  dense_iUnion_range_map_of_directed (of A f)
    (directed_of (· ≤ ·) · · |>.imp fun _ ⟨hik, hjk⟩ ↦
      ⟨fun _ hx ↦ range_minTensorProductMap_subset hik hx,
        fun _ hx ↦ range_minTensorProductMap_subset hjk hx⟩)
    (dense_iUnion_range_of A f)

/-- **Exactness passes to inductive limits with injective connecting maps** (Blackadar
IV.3.4.5): if the connecting maps are injective and every `A i` is exact, the C*-inductive limit
is exact. -/
theorem isExact (hf : ∀ i j (h : i ≤ j), Function.Injective (f i j h))
    [∀ i, CStarAlgebra.IsExact.{w} (A i)] :
    CStarAlgebra.IsExact.{w} (CStarInductiveLimit A f) :=
  CStarAlgebra.isExact_of_dense_iUnion_range (of A f) (fun i ↦ of_injective fun j h ↦ hf i j h)
    (fun i j ↦ (directed_of (· ≤ ·) i j).imp fun _ ⟨hik, hjk⟩ ↦
      ⟨fun _ ⟨a, ha⟩ ↦ ⟨f i _ hik a, (of_f hik a).trans ha⟩,
        fun _ ⟨a, ha⟩ ↦ ⟨f j _ hjk a, (of_f hjk a).trans ha⟩⟩)
    (dense_iUnion_range_of A f)

end CStarInductiveLimit

end TauCeti
