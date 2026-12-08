/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# Fano's theorem on the diagonal points of a complete quadrangle

For a division ring `K` and a `K`-module `V`, let `A, B, C, D` be four points of `ℙ K V`, no three
of them collinear: a complete quadrangle. Its diagonal points are the meets `X` of `AB` and `CD`,
`Y` of `AC` and `BD`, and `Z` of `AD` and `BC`. Fano's theorem says that the diagonal points are
collinear exactly when `2 = 0` in `K` (`Projectivization.isCollinear_diagonal_iff`).

As in `Projectivization.desargues`, a meet is not constructed: it is any point collinear with
each of the two pairs. The existence of `X` puts the four points in one plane; there is no
hypothesis on the dimension of `V`.

## Main results

* `Projectivization.exists_mk_eq_add_add_of_isCollinear`: the vertices of a complete quadrangle
  whose sides `AB` and `CD` meet have representatives `a, b, c` and `a + b + c`.
* `Projectivization.isCollinear_diagonal_iff`: Fano's theorem.

## References

* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem V.23.
* R. Hartshorne, *Foundations of Projective Geometry*, Theorem 6.11.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Four points `A, B, C, D`, no three collinear, such that some point `X` lies on both lines `AB`
and `CD`, have representatives `a`, `b`, `c` and `a + b + c`. -/
theorem exists_mk_eq_add_add_of_isCollinear {A B C D X : ℙ K V}
    (hABC : ¬ IsCollinear {A, B, C}) (hABD : ¬ IsCollinear {A, B, D})
    (hACD : ¬ IsCollinear {A, C, D}) (hBCD : ¬ IsCollinear {B, C, D})
    (hX : IsCollinear {A, B, X}) (hX' : IsCollinear {C, D, X}) :
    ∃ (a b c : V) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : a + b + c ≠ 0),
      mk K a ha = A ∧ mk K b hb = B ∧ mk K c hc = C ∧ mk K (a + b + c) hd = D := by
  have hCX : C ≠ X := by
    rintro rfl
    exact hABC hX
  have hDX : D ≠ X := by
    rintro rfl
    exact hABD hX
  -- Normalize the representatives of `X` and `D` so that the latter is `C.rep + w`.
  obtain ⟨w, hw, hcw, hwX, hcwD⟩ := exists_mk_eq_and_mk_rep_add_eq
    (by rwa [Set.pair_comm]) hCX (ne₂₃_of_not_isCollinear hACD) hDX.symm
  -- The representative `w` of `X` splits along the line `AB`.
  have hwAB : w ∈ A.submodule ⊔ B.submodule := by
    rw [← Submodule.span_singleton_le_iff_mem, ← submodule_mk w hw, hwX]
    exact (isCollinear_triple_iff_submodule_le_sup (ne₁₂_of_not_isCollinear hABC)).1 hX
  obtain ⟨a, haA, b, hbB, rfl⟩ := Submodule.mem_sup.1 hwAB
  -- If one summand vanishes, `D` lies on the line through `C` and the other vertex.
  have hcol {x : ℙ K V} {u : V} (hu : u ≠ 0) (hux : mk K u hu = x)
      (hc : C.rep + u ≠ 0) (hD : mk K (C.rep + u) hc = D) : IsCollinear {x, C, D} := by
    subst hux hD
    simpa only [mk_rep] using isCollinear_mk_of_mem_span (K := K) hu C.rep_ne_zero hc <|
      Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [zero_add] at hw hcw hcwD
    exact hBCD (hcol hw (mem_submodule_iff.1 hbB hw) hcw hcwD)
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [add_zero] at hw hcw hcwD
    exact hACD (hcol hw (mem_submodule_iff.1 haA hw) hcw hcwD)
  have hd : a + b + C.rep ≠ 0 := by rwa [add_comm]
  refine ⟨a, b, C.rep, ha, hb, C.rep_ne_zero, hd, mem_submodule_iff.1 haA ha,
    mem_submodule_iff.1 hbB hb, mk_rep C, ?_⟩
  rw [← hcwD]
  exact mk_eq_mk_of_eq (add_comm _ _)

/-- The point of `u + v` is the meet of the line through `[u]` and `[v]` with the line through
`[w]` and `[u + v + w]`, when these lines are distinct. -/
private theorem mk_add_eq_of_isCollinear {u v w : V} {x y z t p : ℙ K V} (huv : u + v ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (ht : u + v + w ≠ 0)
    (hx : mk K u hu = x) (hy : mk K v hv = y) (hz : mk K w hw = z)
    (ht' : mk K (u + v + w) ht = t) (hxy : x ≠ y) (hzt : z ≠ t)
    (h : ¬ IsCollinear {x, y, z, t}) (hp : IsCollinear {x, y, p})
    (hp' : IsCollinear {z, t, p}) : mk K (u + v) huv = p := by
  subst hx hy hz ht'
  refine meet_unique hxy hzt h (isCollinear_mk_of_mem_span _ _ _ ?_) ?_ hp hp'
  · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · rw [Set.insert_comm]
    simpa only [add_sub_cancel_right] using
      isCollinear_mk_sub (K := K) ht hw (by rwa [add_sub_cancel_right])

/-- The points `[a + b]`, `[a + c]`, `[b + c]` for linearly independent `a, b, c` are collinear
exactly when `2 = 0`. -/
private theorem isCollinear_mk_add_iff {a b c : V} (hab : a + b ≠ 0) (hac : a + c ≠ 0)
    (hbc : b + c ≠ 0)
    (hind : ∀ r s t : K, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0) :
    IsCollinear {mk K (a + b) hab, mk K (a + c) hac, mk K (b + c) hbc} ↔ (2 : K) = 0 := by
  constructor
  · intro h
    have hne : mk K (a + b) hab ≠ mk K (a + c) hac := by
      rw [ne_eq, mk_eq_mk_iff' K _ _ hab hac]
      rintro ⟨r, hr⟩
      have := hind (r - 1) (-1) r (by
        rw [sub_smul, one_smul, neg_smul, one_smul, ← sub_eq_zero.2 hr, smul_add]
        abel)
      exact one_ne_zero (neg_eq_zero.1 this.2.1)
    rw [isCollinear_triple_iff_submodule_le_sup hne, submodule_mk, submodule_mk, submodule_mk,
      ← Submodule.span_insert, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_pair] at h
    obtain ⟨r, s, hrs⟩ := h
    obtain ⟨h₀, h₁, h₂⟩ := hind (r + s) (r - 1) (s - 1) (by
      rw [add_smul, sub_smul, sub_smul, one_smul, one_smul, ← sub_eq_zero.2 hrs, smul_add,
        smul_add]
      abel)
    rw [sub_eq_zero] at h₁ h₂
    rwa [h₁, h₂, one_add_one_eq_two] at h₀
  · intro h2
    refine isCollinear_mk_of_mem_span _ _ _ ?_
    have : b + c = (a + b) + (a + c) := by
      rw [add_add_add_comm, ← two_smul K a, h2, zero_smul, zero_add]
    rw [this]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

/-- **Fano's theorem** in the projective space `ℙ K V` over a division ring `K`: the diagonal
points of a complete quadrangle `A, B, C, D` (no three of its vertices collinear) are collinear
exactly when `2 = 0` in `K`. Here `X`, `Y`, `Z` are meets of `AB` and `CD`, of `AC` and `BD`, of
`AD` and `BC`, and `V` may have any dimension. -/
theorem isCollinear_diagonal_iff {A B C D X Y Z : ℙ K V}
    (hABC : ¬ IsCollinear {A, B, C}) (hABD : ¬ IsCollinear {A, B, D})
    (hACD : ¬ IsCollinear {A, C, D}) (hBCD : ¬ IsCollinear {B, C, D})
    (hX : IsCollinear {A, B, X}) (hX' : IsCollinear {C, D, X})
    (hY : IsCollinear {A, C, Y}) (hY' : IsCollinear {B, D, Y})
    (hZ : IsCollinear {A, D, Z}) (hZ' : IsCollinear {B, C, Z}) :
    IsCollinear {X, Y, Z} ↔ (2 : K) = 0 := by
  have hnot {S : Set (ℙ K V)} (hS : {A, B, C} ⊆ S) : ¬ IsCollinear S :=
    fun h => hABC (isCollinear_subset _ _ hS h)
  have hAB := ne₁₂_of_not_isCollinear hABC
  have hAC := ne₁₃_of_not_isCollinear hABC
  have hBC := ne₂₃_of_not_isCollinear hABC
  have hAD := ne₁₃_of_not_isCollinear hABD
  have hBD := ne₂₃_of_not_isCollinear hABD
  have hCD := ne₂₃_of_not_isCollinear hACD
  -- Take representatives `a`, `b`, `c` and `a + b + c` of the vertices.
  obtain ⟨a, b, c, ha, hb, hc, hd, rfl, rfl, rfl, rfl⟩ :=
    exists_mk_eq_add_add_of_isCollinear hABC hABD hACD hBCD hX hX'
  have hind (r s t : K) (h : r • a + s • b + t • c = 0) : r = 0 ∧ s = 0 ∧ t = 0 := by
    have := Fintype.linearIndependent_iff.1 ((linearIndependent_iff_not_isCollinear_mk ha hb hc).2
      hABC) ![r, s, t] (by simpa [Fin.sum_univ_three] using h)
    exact ⟨this 0, this 1, this 2⟩
  have hab : a + b ≠ 0 := fun h => one_ne_zero (hind 1 1 0 (by simp [h])).1
  have hac : a + c ≠ 0 := fun h => one_ne_zero (hind 1 0 1 (by simp [h])).1
  have hbc : b + c ≠ 0 := fun h => one_ne_zero (hind 0 1 1 (by simp [h])).2.1
  -- The diagonal points are `[a + b]`, `[a + c]` and `[b + c]`.
  rw [← mk_add_eq_of_isCollinear hab ha hb hc hd rfl rfl rfl rfl hAB hCD
      (hnot (by simp [Set.insert_subset_iff])) hX hX',
    ← mk_add_eq_of_isCollinear hac ha hc hb (by rwa [add_right_comm]) rfl rfl rfl
      (mk_eq_mk_of_eq (add_right_comm _ _ _)) hAC hBD
      (hnot (by simp [Set.insert_subset_iff])) hY hY',
    ← mk_add_eq_of_isCollinear hbc hb hc ha (by rwa [add_comm, ← add_assoc]) rfl rfl rfl
      (mk_eq_mk_of_eq (by rw [add_comm, ← add_assoc])) hBC hAD
      (hnot (by simp [Set.insert_subset_iff])) hZ' hZ]
  exact isCollinear_mk_add_iff hab hac hbc hind

end Projectivization
