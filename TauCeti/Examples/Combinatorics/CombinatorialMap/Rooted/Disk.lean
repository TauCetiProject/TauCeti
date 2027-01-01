/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.CombinatorialMap.SimpleBoundary
import TauCeti.Combinatorics.CombinatorialMap.Rooted.Disk

/-!
# Small rooted triangulations of a polygon

A monogon needs an inner vertex. The single edge fills the digon with no inner vertices, and
the loop around a pendant edge fills the monogon with one inner vertex. The triangle is the
unique triangulation of the triangle with no inner vertices.
-/

namespace TauCeti.Examples

open Function Equiv Equiv.Perm CombinatorialMap SmallMaps SimpleBoundaryMap

example : triangulationCount 0 1 = 0 :=
  triangulationCount_eq_zero_of_lt (by decide)

example : triangulationCount 0 2 = 1 := by
  rw [triangulationCount_eq_natCard (n := 0) (p := 2) (by decide), Nat.card_eq_one_iff_exists]
  refine ⟨RootedClass.mk _
    ⟨singleEdge, isPlanar_singleEdge, isSimpleBoundaryTriangulation_singleEdge⟩, fun c ↦ ?_⟩
  have hDegree := (isSimpleBoundaryTriangulation_iff_sameCycle.1 c.out.property.2).1
  rw [facePerm_def] at hDegree
  have hClassify : ∀ (σ α : Perm (Fin 2)), IsPerfectMatching α →
      (σ * α).cycleLenOf 0 = 2 → σ = 1 ∧ α = swap 0 1 := by decide
  obtain ⟨hσ, hα⟩ := hClassify _ _ c.out.val.isPerfectMatching_α hDegree
  have hMap : c.out.val = singleEdge := by
    apply CombinatorialMap.ext
    · simp [hσ, singleEdge, ofFinTwo]
    · simp [hα, singleEdge, ofFinTwo]
  rw [← c.mk_out]
  exact congrArg (RootedClass.mk _) (Subtype.ext hMap)

example : triangulationCount 1 1 = 1 := by
  rw [triangulationCount_eq_natCard (n := 1) (p := 1) (by decide), Nat.card_eq_one_iff_exists]
  refine ⟨RootedClass.mk _ ⟨monogon, isPlanar_monogon, isSimpleBoundaryTriangulation_monogon⟩,
    fun c ↦ ?_⟩
  obtain ⟨hRoot, hOther, _⟩ := isSimpleBoundaryTriangulation_iff_sameCycle.1 c.out.property.2
  rw [facePerm_def] at hRoot hOther
  have hClassify : ∀ (σ α : Perm (Fin 4)), IsPerfectMatching α →
      (σ * α).cycleLenOf 0 = 1 →
      (∀ d, ¬ (σ * α).SameCycle d 0 → (σ * α).cycleLenOf d = 3) →
      ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ.permCongr σ = monogon.σ ∧ τ.permCongr α = monogon.α := by
    rw [monogon_σ, monogon_α]
    let (σ α : Perm (Fin 4)) : Decidable (∃ τ : Perm (Fin 4), τ 0 = 0 ∧
        τ.permCongr σ = swap 0 2 * swap 2 1 ∧
        τ.permCongr α = swap 0 1 * swap 2 3) := Fintype.decidableExistsFintype
    decide
  obtain ⟨τ, hτ, hσ, hα⟩ := hClassify _ _ c.out.val.isPerfectMatching_α hRoot hOther
  have hMap : c.out.val.transport τ = monogon := by
    apply CombinatorialMap.ext
    · rw [transport_σ, hσ]
    · rw [transport_α, hα]
  rw [← c.mk_out]
  exact RootedClass.mk_eq_mk_iff.2 ⟨τ, hτ, (smul_eq_transport _ _).trans hMap⟩

/-- Root-preserving labelling of a simple triangular face by its darts and their
opposites, starting with the root at `0`. -/
private theorem exists_transport_triangle_labels {M : CombinatorialMap (Fin 6)}
    (hT : M.IsSimpleFace 0 3) :
    ∃ τ : Perm (Fin 6), τ 0 = 0 ∧ (M.transport τ).α = triangle.α ∧
      (M.transport τ).facePerm 0 = 2 ∧ (M.transport τ).facePerm 2 = 4 := by
  let u (i : Fin 3) := M.facePerm^[i.val] 0
  have hp : minimalPeriod M.facePerm 0 = 3 := (M.faceDegree_def 0).symm.trans hT.faceDegree_eq
  have hu : Injective u := by
    intro i j hij
    apply Fin.ext
    apply iterate_injOn_Iio_minimalPeriod (f := (M.facePerm : Fin 6 → Fin 6)) (x := 0)
    · simpa only [Set.mem_Iio, hp] using i.isLt
    · simpa only [Set.mem_Iio, hp] using j.isLt
    · exact hij
  have hb (i : Fin 3) : M.faceOf (u i) = M.faceOf 0 := M.faceOf_iterate_facePerm _ _
  have hx (i j : Fin 3) : u i ≠ M.α (u j) := by
    intro hij
    have hs : M.HasSimpleBoundary (M.faceOf (u j)) := (hb j).symm ▸ hT.hasSimpleBoundary
    have hd := M.faceDegree_eq_of_faceOf_eq (hb j)
    exact hs.faceOf_α_ne (by rw [hd, hT.faceDegree_eq]; decide) (by rw [← hij, hb i, hb j])
  let f (x : Fin 3 × Fin 2) : Fin 6 := if x.2 = 0 then u x.1 else M.α (u x.1)
  have hf : Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    fin_cases a <;> fin_cases b
    · exact congrArg (·, 0) (hu h)
    · exact (hx i j h).elim
    · exact (hx j i h.symm).elim
    · exact congrArg (·, 1) (hu (M.α.injective h))
  have hfBij : Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩
  let e : Perm (Fin 6) := finProdFinEquiv.symm.trans (Equiv.ofBijective f hfBij)
  have he (i : Fin 3) (j : Fin 2) : e (finProdFinEquiv (i, j)) = f (i, j) := by
    simp [e]
  have he0 : e 0 = 0 := he 0 0
  refine ⟨e.symm, e.symm_apply_eq.2 he0.symm, ?_, ?_, ?_⟩
  · -- Each pair of consecutive labels is one edge.
    have hPair : ∀ i : Fin 3, ∀ j : Fin 2,
        (swap 0 1 * swap 2 3 * swap 4 5 : Perm (Fin 6)) (finProdFinEquiv (i, j)) =
          finProdFinEquiv (i, 1 - j) := by decide
    apply Equiv.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective d
    apply e.injective
    simp only [transport_α, permCongr_apply, symm_symm, apply_symm_apply, triangle_α, hPair, he]
    fin_cases j <;> simp [f]
  · apply e.injective
    simp only [facePerm_transport, permCongr_apply, symm_symm, apply_symm_apply, he0]
    exact (he 1 0).symm
  · apply e.injective
    simp only [facePerm_transport, permCongr_apply, symm_symm, apply_symm_apply]
    have h2 : e 2 = M.facePerm 0 := he 1 0
    rw [h2]
    exact (he 2 0).symm

/-- The two possibilities for the face permutation whose root cycle is `0, 2, 4`, when all
cycles have length three. -/
private theorem triangle_facePerm_cases {φ : Perm (Fin 6)} (h02 : φ 0 = 2) (h24 : φ 2 = 4)
    (hPeriod : ∀ d, minimalPeriod φ d = 3) :
    φ = swap 0 2 * swap 2 4 * (swap 1 3 * swap 3 5) ∨ φ = triangle.facePerm := by
  have hIter (d : Fin 6) : φ (φ (φ d)) = d := by
    simpa only [hPeriod d, iterate_succ_apply', iterate_zero, id_eq] using
      (iterate_minimalPeriod (f := (φ : Fin 6 → Fin 6)) (x := d))
  have h40 : φ 4 = 0 := by simpa only [h02, h24] using hIter 0
  have hFree (d : Fin 6) : φ d ≠ d := by
    intro hd
    have hOne : minimalPeriod φ d = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 hd
    rw [hPeriod d] at hOne
    contradiction
  have hRest (d : Fin 6) (h0 : d ≠ 0) (h2 : d ≠ 2) (h4 : d ≠ 4) :
      φ d = 1 ∨ φ d = 3 ∨ φ d = 5 := by
    have hn0 : φ d ≠ 0 := fun h ↦ h4 (φ.injective (h.trans h40.symm))
    have hn2 : φ d ≠ 2 := fun h ↦ h0 (φ.injective (h.trans h02.symm))
    have hn4 : φ d ≠ 4 := fun h ↦ h2 (φ.injective (h.trans h24.symm))
    omega
  have hDarts : ∀ d : Fin 6, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide
  have hTail {a b : Fin 6} (h1a : φ 1 = a)
      (hChoices : φ a = 1 ∨ φ a = a ∨ φ a = b) : φ a = b ∧ φ b = 1 := by
    rcases hChoices with hBack | hFix | hStep
    · have hReturn := hIter 1
      rw [h1a, hBack, h1a] at hReturn
      exact (hFree 1 (h1a.trans hReturn)).elim
    · exact (hFree a hFix).elim
    · exact ⟨hStep, by simpa only [h1a, hStep] using hIter 1⟩
  rcases hRest 1 (by decide) (by decide) (by decide) with h11 | h13 | h15
  · exact (hFree 1 h11).elim
  · obtain ⟨h35, h51⟩ := hTail h13 (hRest 3 (by decide) (by decide) (by decide))
    refine Or.inl (Equiv.ext fun d ↦ ?_)
    rcases hDarts d with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rw [h02] | rw [h13] | rw [h24] | rw [h35] | rw [h40] | rw [h51]
    all_goals decide
  · have hChoices := hRest 5 (by decide) (by decide) (by decide)
    rw [or_comm (a := φ 5 = 3)] at hChoices
    obtain ⟨h53, h31⟩ := hTail h15 hChoices
    refine Or.inr (Equiv.ext fun d ↦ ?_)
    rcases hDarts d with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rw [h02] | rw [h15] | rw [h24] | rw [h31] | rw [h40] | rw [h53]
    all_goals rw [facePerm_def, triangle_σ, triangle_α]; decide

/-- A triangulation of the triangle on six darts is the triangle map up to a relabelling that
fixes the root. -/
public theorem exists_transport_eq_triangle {M : CombinatorialMap (Fin 6)}
    (hT : M.IsSimpleBoundaryTriangulation 0 3) :
    ∃ τ : Perm (Fin 6), τ 0 = 0 ∧ M.transport τ = triangle := by
  have hSimple := (isSimpleBoundaryTriangulation_iff_isSimpleFace.1 hT).1
  obtain ⟨τ, hτ, hA, hF0, hF2⟩ := exists_transport_triangle_labels hSimple
  let N := M.transport τ
  have hτ' : τ.symm 0 = 0 := τ.symm_apply_eq.2 hτ.symm
  have htN : N.IsSimpleBoundaryTriangulation 0 3 := by
    simpa only [N, isSimpleBoundaryTriangulation_transport_iff, hτ'] using hT
  have hPeriod (d : Fin 6) : minimalPeriod N.facePerm d = 3 := by
    rw [← N.faceDegree_def]
    exact htN.forall_faceDegree_eq_three d
  refine ⟨τ, hτ, ?_⟩
  rcases triangle_facePerm_cases hF0 hF2 hPeriod with hBad | hGood
  · have hσ := N.facePerm_mul_α
    rw [hBad, hA, triangle_α] at hσ
    have hCycle : N.σ.SameCycle 0 2 := by rw [← hσ]; decide
    have hFace : N.faceOf 2 = N.faceOf 0 := by rw [← hF0, faceOf_facePerm]
    have hVertex := N.vertexOf_eq_vertexOf_iff.2 hCycle
    have hDart := (htN.hasSimpleBoundary.vertexOf_eq_vertexOf_iff hFace).1 hVertex
    exact False.elim ((by decide : (0 : Fin 6) ≠ 2) hDart)
  · exact N.ext_facePerm hGood hA

example : triangulationCount 0 3 = 1 := by
  rw [triangulationCount_eq_natCard (n := 0) (p := 3) (by decide), Nat.card_eq_one_iff_exists]
  refine ⟨RootedClass.mk _ ⟨triangle, isPlanar_triangle, isSimpleBoundaryTriangulation_triangle⟩,
    fun c ↦ ?_⟩
  obtain ⟨τ, hτ, hMap⟩ := exists_transport_eq_triangle c.out.property.2
  rw [← c.mk_out]
  exact RootedClass.mk_eq_mk_iff.2 ⟨τ, hτ, (smul_eq_transport _ _).trans hMap⟩

end TauCeti.Examples
