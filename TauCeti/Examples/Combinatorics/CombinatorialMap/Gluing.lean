/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.CombinatorialMap.Gluing
import TauCeti.Examples.Combinatorics.CombinatorialMap.SimpleBoundary

/-!
# Gluing a triangle into a triangular hole

Two copies of the triangle with their marked faces removed glue to the triangle map of the sphere.
The two surviving cycles follow their original face orders. Matching in the same order along the
removed cycles instead gives a one-vertex map of Euler characteristic zero. Filling a digon
with the single edge pairs the two surviving host darts across the folded seam.
-/

namespace TauCeti.Examples.SimpleBoundaryMap

open Equiv Function CombinatorialMap TauCeti.Examples.SmallMaps

-- The host keeps darts 1, 3, 5. The filling sends these darts to 0, 4, 2, respectively.
example :
    let T := triangle.toLocallyFiniteMap
    ∃ (iM iF : T.offFace 0 → Fin 6),
      IsGluing T.toCombinatorialMap 0 T.toCombinatorialMap 0 T.toCombinatorialMap iM iF := by
  intro T
  have hT : T.toCombinatorialMap = triangle := toCombinatorialMap_toLocallyFiniteMap _
  let q := swap (2 : Fin 6) 4 * T.α
  have hφ : triangle.facePerm = swap 0 2 * swap 2 4 * (swap 1 5 * swap 5 3) := by
    rw [facePerm_def, triangle_σ, triangle_α]
    decide +kernel
  have hs : T.IsSimpleFace 0 3 := by
    rw [hT]
    exact (isSimpleBoundaryTriangulation_iff_isSimpleFace.mp
      isSimpleBoundaryTriangulation_triangle).1
  have hg : ∀ d, T.facePerm.SameCycle 0 d → T.α d ∈ T.offFace 0 := by
    simp only [mem_offFace, hφ, hT, triangle_α]
    decide +kernel
  have hi : ∀ d, d ∈ T.offFace 0 → T.α d ∉ T.offFace 0 := by
    simp only [mem_offFace, hφ, hT, triangle_α]
    decide +kernel
  have hq : ∀ d, d ∈ T.offFace 0 → T.facePerm (q d) = q (T.facePerm d) := by
    simp only [q, mem_offFace, hφ, hT, triangle_α]
    decide +kernel
  have hc : T.facePerm ^ 3 = 1 := by rw [hT, hφ]; decide +kernel
  have hc' : T.facePerm⁻¹ ^ 3 = 1 := by rw [inv_pow, hc, inv_one]
  have hf : ∀ j : Fin 3, (T.facePerm⁻¹ ^ (j : ℕ)) 0 = q (T.α ((T.facePerm ^ (j : ℕ)) 0)) := by
    simp only [q, hφ, hT, triangle_α]
    decide +kernel
  have hseam (j : ℕ) : (T.facePerm⁻¹ ^ j) 0 = q (T.α ((T.facePerm ^ j) 0)) := by
    rw [pow_eq_pow_mod j hc', pow_eq_pow_mod j hc]
    exact hf ⟨j % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨Subtype.val, fun x ↦ q x, ⟨⟨3, hs, hs⟩, hg, ?_, ?_, ?_, ?_⟩⟩
  · constructor
    · have hdisj : ∀ a b, a ∈ T.offFace 0 → b ∈ T.offFace 0 → a ≠ q b := by
        simp only [mem_offFace, q, hφ, hT, triangle_α]
        decide +kernel
      exact Subtype.val_injective.sumElim (q.injective.comp Subtype.val_injective)
        fun a b ↦ hdisj a b a.property b.property
    · simp only [Surjective, Sum.exists, Subtype.exists, Sum.elim_inl, Sum.elim_inr,
        mem_offFace, q, hφ, hT, triangle_α]
      decide +kernel
  · exact fun _ ↦ rfl
  · exact fun d ↦ hq d d.property
  · intro a b hab
    cases hab with
    | host h => exact (hi _ (Subtype.property _) (h ▸ Subtype.property _)).elim
    | filling h => exact (hi _ (Subtype.property _) (h ▸ Subtype.property _)).elim
    | seam j hd hx => simpa only [Sum.elim_inl, Sum.elim_inr, ← hd, ← hx, α_α] using hseam j
    | seamSymm j hd hx =>
      simpa only [Sum.elim_inl, Sum.elim_inr, ← hd, ← hx] using
        congrArg T.α (hseam j).symm
    | fold j k _ _ h =>
      have hj := hg _ ((Perm.SameCycle.refl _ _).pow_right (n := j))
      exact (T.mem_offFace.mp hj (h ▸ (Perm.SameCycle.refl _ _).pow_right (n := k))).elim

example : (triangle.vertexCount, triangle.edgeCount, triangle.faceCount) = (3, 3, 2) := by
  have hcounts : (triangle.toPermutationTriple (Equiv.refl _)).computedCycleCounts =
      (3, 3, 2) := by rw [toPermutationTriple_refl, triangle_σ, triangle_α]; decide +kernel
  simpa only [PermutationTriple.computedCycleCounts_eq, cycleCounts_toPermutationTriple]
    using hcounts

-- Using `α` as the filling embedding matches equal forward indices on the two removed faces.
example :
    ∃ G : CombinatorialMap (Fin 6), G.α = triangle.α ∧
      (∀ d ∈ triangle.offFace 0, G.facePerm d = triangle.facePerm d ∧
        G.facePerm (triangle.α d) = triangle.α (triangle.facePerm d)) ∧
      (G.vertexCount, G.edgeCount, G.faceCount) = (1, 3, 2) := by
  let φ := swap (0 : Fin 6) 4 * swap 4 2 * (swap 1 5 * swap 5 3)
  let G := ofFacePerm φ triangle.α triangle.isPerfectMatching_α
  have hφ : triangle.facePerm = swap 0 2 * swap 2 4 * (swap 1 5 * swap 5 3) := by
    rw [facePerm_def, triangle_σ, triangle_α]
    decide +kernel
  refine ⟨G, ofFacePerm_α _ _, ?_, ?_⟩
  · simp only [G, facePerm_ofFacePerm, φ, mem_offFace, hφ, triangle_α]
    decide +kernel
  · have hcounts : (G.toPermutationTriple (Equiv.refl _)).computedCycleCounts =
        (1, 3, 2) := by
      simp only [toPermutationTriple_refl, G, ofFacePerm_σ, ofFacePerm_α, φ, triangle_α]
      decide +kernel
    simpa only [PermutationTriple.computedCycleCounts_eq, cycleCounts_toPermutationTriple]
      using hcounts

-- A folded seam, including a nonminimal seam index.
example :
    let M := digon.toLocallyFiniteMap
    let F := singleEdge.toLocallyFiniteMap
    ∃ (G : LocallyFiniteMap (M.offFace 0 ⊕ F.offFace 0))
      (d d' : M.offFace 0), (d : Fin 4) = 1 ∧ (d' : Fin 4) = 2 ∧
      IsGluing M.toCombinatorialMap 0 F.toCombinatorialMap 0 G.toCombinatorialMap Sum.inl Sum.inr ∧
      G.α (.inl d) = .inl d' := by
  intro M F
  have hM : M.toCombinatorialMap = digon := toCombinatorialMap_toLocallyFiniteMap _
  have hF : F.toCombinatorialMap = singleEdge := toCombinatorialMap_toLocallyFiniteMap _
  have hm : M.IsSimpleFace 0 2 := by
    rw [hM, isSimpleFace_iff, hasSimpleBoundary_iff, faceDegree_def,
      ← Perm.cycleLenOf_eq_minimalPeriod]
    simp only [faceOf_eq_faceOf_iff, vertexOf_eq_vertexOf_iff, facePerm_def]
    decide +kernel
  have hf : F.IsSimpleFace 0 2 := by
    rw [hF]
    exact (isSimpleBoundaryTriangulation_iff_isSimpleFace.mp
      isSimpleBoundaryTriangulation_singleEdge).1
  have hg : ∀ d, M.facePerm.SameCycle 0 d → M.α d ∈ M.offFace 0 := by
    simp only [mem_offFace, hM, facePerm_def]
    decide +kernel
  obtain ⟨G, hG⟩ := M.exists_isGluing 0 F 0 hm hf hg
  have h₁ : M.α ((M.facePerm⁻¹ ^ (6 : ℕ)) 0) = 1 := by rw [hM, facePerm_def]; decide +kernel
  have h₂ : M.α ((M.facePerm⁻¹ ^ (7 : ℕ)) 0) = 2 := by rw [hM, facePerm_def]; decide +kernel
  have h₃ : F.α ((F.facePerm ^ (6 : ℕ)) 0) = (F.facePerm ^ (7 : ℕ)) 0 := by
    rw [hF, facePerm_singleEdge]
    decide +kernel
  let d : M.offFace 0 := ⟨1, h₁ ▸ hg _ ((Perm.SameCycle.refl _ _).inv.pow_right.of_inv)⟩
  let d' : M.offFace 0 := ⟨2, h₂ ▸ hg _ ((Perm.SameCycle.refl _ _).inv.pow_right.of_inv)⟩
  exact ⟨G, d, d', rfl, rfl, hG, hG.edge (.fold 6 7 h₁ h₂ h₃)⟩

end TauCeti.Examples.SimpleBoundaryMap
