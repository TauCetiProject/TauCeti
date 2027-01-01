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

A monogon needs an inner vertex. The triangle is the unique triangulation of the triangle with no
inner vertices: a map on six darts whose root face is a simple triangle is the triangle up to a
relabelling that fixes the root. The counts of the digon without inner vertices and of the monogon
with one inner vertex are `TauCeti.triangulationCount_zero_two` and
`TauCeti.triangulationCount_one_one`.
-/

namespace TauCeti.Examples

open Function Equiv Equiv.Perm CombinatorialMap SimpleBoundaryMap

example : triangulationCount 0 1 = 0 :=
  triangulationCount_eq_zero_of_lt (by decide)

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

/-- A rotation that sends the darts `1`, `3`, `5` to `2`, `4`, `0`, the dart `0` neither to `1` nor
to `3`, and the dart `2` not to `3`, is the rotation of the triangle. -/
private theorem eq_triangle_σ {σ : Perm (Fin 6)} (h1 : σ 1 = 2) (h3 : σ 3 = 4) (h5 : σ 5 = 0)
    (h01 : σ 0 ≠ 1) (h03 : σ 0 ≠ 3) (h23 : σ 2 ≠ 3) : σ = triangle.σ := by
  have hne {a b : Fin 6} (hab : a ≠ b) : σ a ≠ σ b := σ.injective.ne hab
  have h0 : σ 0 = 5 := by
    have := hne (show (0 : Fin 6) ≠ 1 by decide)
    have := hne (show (0 : Fin 6) ≠ 3 by decide)
    have := hne (show (0 : Fin 6) ≠ 5 by decide)
    omega
  have h2 : σ 2 = 1 := by
    have := hne (show (2 : Fin 6) ≠ 0 by decide)
    have := hne (show (2 : Fin 6) ≠ 1 by decide)
    have := hne (show (2 : Fin 6) ≠ 3 by decide)
    have := hne (show (2 : Fin 6) ≠ 5 by decide)
    omega
  have h4 : σ 4 = 3 := by
    have := hne (show (4 : Fin 6) ≠ 0 by decide)
    have := hne (show (4 : Fin 6) ≠ 1 by decide)
    have := hne (show (4 : Fin 6) ≠ 2 by decide)
    have := hne (show (4 : Fin 6) ≠ 3 by decide)
    have := hne (show (4 : Fin 6) ≠ 5 by decide)
    omega
  rw [triangle_σ]
  refine Equiv.ext fun d ↦ ?_
  fin_cases d
  exacts [h0.trans (by decide), h1.trans (by decide), h2.trans (by decide), h3.trans (by decide),
    h4.trans (by decide), h5.trans (by decide)]

/-- A map on six darts whose root face is a simple triangle is the triangle map up to a relabelling
that fixes the root. -/
public theorem exists_transport_eq_triangle {M : CombinatorialMap (Fin 6)}
    (hT : M.IsSimpleFace 0 3) :
    ∃ τ : Perm (Fin 6), τ 0 = 0 ∧ M.transport τ = triangle := by
  obtain ⟨τ, hτ, hA, hF0, hF2⟩ := exists_transport_triangle_labels hT
  refine ⟨τ, hτ, CombinatorialMap.ext ?_ hA⟩
  generalize hN : M.transport τ = N at hA hF0 hF2 ⊢
  have hTN : N.IsSimpleFace 0 3 := by
    rw [← hN, isSimpleFace_transport_iff, τ.symm_apply_eq.2 hτ.symm]
    exact hT
  have hF4 : N.facePerm 4 = 0 := by
    have hp : minimalPeriod N.facePerm 0 = 3 := (N.faceDegree_def 0).symm.trans hTN.faceDegree_eq
    simpa only [hp, iterate_succ_apply', iterate_zero, id_eq, hF0, hF2] using
      iterate_minimalPeriod (f := (N.facePerm : Fin 6 → Fin 6)) (x := 0)
  have h2 : N.faceOf 2 = N.faceOf 0 := by rw [← hF0, faceOf_facePerm]
  have h4 : N.faceOf 4 = N.faceOf 0 := by rw [← hF2, faceOf_facePerm, h2]
  have hσ1 : N.σ 1 = 2 := by
    rwa [facePerm_apply, show N.α 0 = 1 by rw [hA, triangle_α]; decide] at hF0
  have hσ3 : N.σ 3 = 4 := by
    rwa [facePerm_apply, show N.α 2 = 3 by rw [hA, triangle_α]; decide] at hF2
  have hσ5 : N.σ 5 = 0 := by
    rwa [facePerm_apply, show N.α 4 = 5 by rw [hA, triangle_α]; decide] at hF4
  -- The darts `0`, `2`, `4` of the root face start at different vertices, so the rotation does not
  -- send one of them to the dart that it sends to another one.
  have hne {a b c : Fin 6} (ha : N.faceOf a = N.faceOf 0) (hb : N.faceOf b = N.faceOf 0)
      (hcb : N.σ c = b) (hab : a ≠ b) : N.σ a ≠ c := fun h ↦
    hab (N.hasSimpleBoundary_iff.1 hTN.hasSimpleBoundary a b ha hb (by
      rw [← hcb, ← h, vertexOf_σ, vertexOf_σ]))
  exact eq_triangle_σ hσ1 hσ3 hσ5 (hne rfl h2 hσ1 (by decide)) (hne rfl h4 hσ3 (by decide))
    (hne h2 h4 hσ3 (by decide))

example : triangulationCount 0 3 = 1 := by
  rw [triangulationCount_eq_natCard (n := 0) (p := 3) (by decide), Nat.card_eq_one_iff_exists]
  refine ⟨RootedClass.mk _ ⟨triangle, isPlanar_triangle, isSimpleBoundaryTriangulation_triangle⟩,
    fun c ↦ ?_⟩
  obtain ⟨τ, hτ, hMap⟩ := exists_transport_eq_triangle
    (isSimpleBoundaryTriangulation_iff_isSimpleFace.1 c.out.property.2).1
  rw [← c.mk_out]
  exact RootedClass.mk_eq_mk_iff.2 ⟨τ, hτ, (smul_eq_transport _ _).trans hMap⟩

end TauCeti.Examples
