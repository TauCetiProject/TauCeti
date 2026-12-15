/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# Desargues' theorem in projective space

For a division ring `K` and a `K`-module `V`, two triangles `A, B, C` and `A', B', C'` of `ℙ K V`
in perspective from a point `O` (each of `{O, A, A'}`, `{O, B, B'}`, `{O, C, C'}` collinear),
whose corresponding sides lie on distinct lines, are in perspective from a line: the meets `X`
of `AB` and `A'B'`, `Y` of `AC` and `A'C'`, `Z` of `BC` and `B'C'` are collinear
(`Projectivization.desargues`).

A meet is not constructed: it is any point collinear with each of the two pairs, unique by
`Projectivization.meet_unique`. There is no hypothesis on the dimension of `V`, none keeping
`O` off the vertices, and none keeping a vertex from being fixed (`A = A'`).

## References

* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem IV.5 and Theorem V.18.
* R. Hartshorne, *Foundations of Projective Geometry*, Theorem 6.1.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The point of `u - v` is the meet of the line through `[u]` and `[v]` with the line through
`[o + u]` and `[o + v]`, when these lines are distinct. -/
private theorem mk_sub_eq_of_isCollinear {o u v : V} {x y x' y' p : ℙ K V} (huv : u - v ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hu' : o + u ≠ 0) (hv' : o + v ≠ 0)
    (hx : mk K u hu = x) (hy : mk K v hv = y) (hx' : mk K (o + u) hu' = x')
    (hy' : mk K (o + v) hv' = y') (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h : ¬ IsCollinear {x, y, x', y'}) (hp : IsCollinear {x, y, p})
    (hp' : IsCollinear {x', y', p}) : mk K (u - v) huv = p := by
  subst hx hy hx' hy'
  refine meet_unique hxy hxy' h (isCollinear_mk_sub hu hv huv) ?_ hp hp'
  simpa only [add_sub_add_left_eq_sub] using
    isCollinear_mk_sub (K := K) hu' hv' (by rwa [add_sub_add_left_eq_sub])

/-- Desargues' theorem when the centre `O` is none of the vertices and no vertex is fixed. -/
private theorem desargues_of_ne {O A B C A' B' C' X Y Z : ℙ K V}
    (hOA : IsCollinear {O, A, A'}) (hOB : IsCollinear {O, B, B'})
    (hOC : IsCollinear {O, C, C'})
    (hOA₁ : O ≠ A) (hOA₂ : O ≠ A') (hAA' : A ≠ A') (hOB₁ : O ≠ B) (hOB₂ : O ≠ B')
    (hBB' : B ≠ B') (hOC₁ : O ≠ C) (hOC₂ : O ≠ C') (hCC' : C ≠ C')
    (hAB₁ : A ≠ B) (hAC₁ : A ≠ C) (hBC₁ : B ≠ C)
    (hAB₂ : A' ≠ B') (hAC₂ : A' ≠ C') (hBC₂ : B' ≠ C')
    (hAB : ¬ IsCollinear {A, B, A', B'}) (hAC : ¬ IsCollinear {A, C, A', C'})
    (hBC : ¬ IsCollinear {B, C, B', C'})
    (hX : IsCollinear {A, B, X}) (hX' : IsCollinear {A', B', X})
    (hY : IsCollinear {A, C, Y}) (hY' : IsCollinear {A', C', Y})
    (hZ : IsCollinear {B, C, Z}) (hZ' : IsCollinear {B', C', Z}) :
    IsCollinear {X, Y, Z} := by
  -- Scale the representatives so that `a' = o + a`, `b' = o + b` and `c' = o + c`.
  obtain ⟨a, ha, ha', hA, hA'⟩ := exists_mk_eq_and_mk_rep_add_eq hOA hOA₁ hOA₂ hAA'
  obtain ⟨b, hb, hb', hB, hB'⟩ := exists_mk_eq_and_mk_rep_add_eq hOB hOB₁ hOB₂ hBB'
  obtain ⟨c, hc, hc', hC, hC'⟩ := exists_mk_eq_and_mk_rep_add_eq hOC hOC₁ hOC₂ hCC'
  have hsub {u v : V} {x y : ℙ K V} (hu : u ≠ 0) (hv : v ≠ 0) (hx : mk K u hu = x)
      (hy : mk K v hv = y) (hxy : x ≠ y) : u - v ≠ 0 :=
    sub_ne_zero.2 fun huv => hxy (hx ▸ hy ▸ mk_eq_mk_of_eq huv)
  have hab := hsub ha hb hA hB hAB₁
  have hac := hsub ha hc hA hC hAC₁
  have hbc := hsub hb hc hB hC hBC₁
  -- The meets are the points of `a - b`, `a - c` and `b - c`.
  rw [← mk_sub_eq_of_isCollinear hab ha hb ha' hb' hA hB hA' hB' hAB₁ hAB₂ hAB hX hX',
    ← mk_sub_eq_of_isCollinear hac ha hc ha' hc' hA hC hA' hC' hAC₁ hAC₂ hAC hY hY',
    ← mk_sub_eq_of_isCollinear hbc hb hc hb' hc' hB hC hB' hC' hBC₁ hBC₂ hBC hZ hZ']
  rw [Set.insert_comm]
  simpa only [sub_sub_sub_cancel_left] using
    isCollinear_mk_sub (K := K) hac hab (by rwa [sub_sub_sub_cancel_left])

/-- Desargues' theorem when a vertex is fixed: the fixed vertex is the meet of the two sides
through it, so two of the meets coincide. -/
private theorem desargues_of_fixed {A B C A' B' C' X Y Z : ℙ K V}
    (hfix : A = A' ∨ B = B' ∨ C = C')
    (hAB₁ : A ≠ B) (hAC₁ : A ≠ C) (hBC₁ : B ≠ C)
    (hAB₂ : A' ≠ B') (hAC₂ : A' ≠ C') (hBC₂ : B' ≠ C')
    (hAB : ¬ IsCollinear {A, B, A', B'}) (hAC : ¬ IsCollinear {A, C, A', C'})
    (hBC : ¬ IsCollinear {B, C, B', C'})
    (hX : IsCollinear {A, B, X}) (hX' : IsCollinear {A', B', X})
    (hY : IsCollinear {A, C, Y}) (hY' : IsCollinear {A', C', Y})
    (hZ : IsCollinear {B, C, Z}) (hZ' : IsCollinear {B', C', Z}) :
    IsCollinear {X, Y, Z} := by
  rcases hfix with rfl | rfl | rfl
  · obtain rfl : A = X := meet_unique hAB₁ hAB₂ hAB
      (isCollinear_triple_left_self _ _) (isCollinear_triple_left_self _ _) hX hX'
    obtain rfl : A = Y := meet_unique hAC₁ hAC₂ hAC
      (isCollinear_triple_left_self _ _) (isCollinear_triple_left_self _ _) hY hY'
    simp [isCollinear_pair]
  · obtain rfl : B = X := meet_unique hAB₁ hAB₂ hAB
      (isCollinear_triple_right_self _ _) (isCollinear_triple_right_self _ _) hX hX'
    obtain rfl : B = Z := meet_unique hBC₁ hBC₂ hBC
      (isCollinear_triple_left_self _ _) (isCollinear_triple_left_self _ _) hZ hZ'
    exact isCollinear_triple_left_self _ _
  · obtain rfl : C = Y := meet_unique hAC₁ hAC₂ hAC
      (isCollinear_triple_right_self _ _) (isCollinear_triple_right_self _ _) hY hY'
    obtain rfl : C = Z := meet_unique hBC₁ hBC₂ hBC
      (isCollinear_triple_right_self _ _) (isCollinear_triple_right_self _ _) hZ hZ'
    exact isCollinear_triple_right_self _ _

/-- Desargues' theorem when the centre `O` is a vertex: then the two other vertices of the other
triangle lie on the sides through `O`, and they are two of the meets. -/
private theorem desargues_of_centre {O A B C A' B' C' X Y Z : ℙ K V}
    (hO : O = A ∨ O = B ∨ O = C ∨ O = A' ∨ O = B' ∨ O = C')
    (hOA : IsCollinear {O, A, A'}) (hOB : IsCollinear {O, B, B'})
    (hOC : IsCollinear {O, C, C'})
    (hAB₁ : A ≠ B) (hAC₁ : A ≠ C) (hBC₁ : B ≠ C)
    (hAB₂ : A' ≠ B') (hAC₂ : A' ≠ C') (hBC₂ : B' ≠ C')
    (hAB : ¬ IsCollinear {A, B, A', B'}) (hAC : ¬ IsCollinear {A, C, A', C'})
    (hBC : ¬ IsCollinear {B, C, B', C'})
    (hX : IsCollinear {A, B, X}) (hX' : IsCollinear {A', B', X})
    (hY : IsCollinear {A, C, Y}) (hY' : IsCollinear {A', C', Y})
    (hZ : IsCollinear {B, C, Z}) (hZ' : IsCollinear {B', C', Z}) :
    IsCollinear {X, Y, Z} := by
  -- Each collinear triple through the centre is used with its points reordered.
  have hcomm {x y z : ℙ K V} (h : IsCollinear {x, y, z}) : IsCollinear {y, x, z} := by
    rwa [Set.insert_comm]
  have hswap {x y z : ℙ K V} (h : IsCollinear {x, y, z}) : IsCollinear {x, z, y} := by
    rwa [Set.pair_comm]
  rcases hO with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : B' = X := meet_unique hAB₁ hAB₂ hAB hOB (isCollinear_triple_right_self _ _) hX hX'
    obtain rfl : C' = Y := meet_unique hAC₁ hAC₂ hAC hOC (isCollinear_triple_right_self _ _) hY hY'
    exact hZ'
  · obtain rfl : A' = X := meet_unique hAB₁ hAB₂ hAB
      (hcomm hOA) (isCollinear_triple_left_self _ _) hX hX'
    obtain rfl : C' = Z := meet_unique hBC₁ hBC₂ hBC hOC (isCollinear_triple_right_self _ _) hZ hZ'
    exact hswap hY'
  · obtain rfl : A' = Y := meet_unique hAC₁ hAC₂ hAC
      (hcomm hOA) (isCollinear_triple_left_self _ _) hY hY'
    obtain rfl : B' = Z := meet_unique hBC₁ hBC₂ hBC
      (hcomm hOB) (isCollinear_triple_left_self _ _) hZ hZ'
    exact hcomm (hswap hX')
  · obtain rfl : B = X := meet_unique hAB₁ hAB₂ hAB
      (isCollinear_triple_right_self _ _) (hswap hOB) hX hX'
    obtain rfl : C = Y := meet_unique hAC₁ hAC₂ hAC
      (isCollinear_triple_right_self _ _) (hswap hOC) hY hY'
    exact hZ
  · obtain rfl : A = X := meet_unique hAB₁ hAB₂ hAB
      (isCollinear_triple_left_self _ _) (hcomm (hswap hOA)) hX hX'
    obtain rfl : C = Z := meet_unique hBC₁ hBC₂ hBC
      (isCollinear_triple_right_self _ _) (hswap hOC) hZ hZ'
    exact hswap hY
  · obtain rfl : A = Y := meet_unique hAC₁ hAC₂ hAC
      (isCollinear_triple_left_self _ _) (hcomm (hswap hOA)) hY hY'
    obtain rfl : B = Z := meet_unique hBC₁ hBC₂ hBC
      (isCollinear_triple_left_self _ _) (hcomm (hswap hOB)) hZ hZ'
    exact hcomm (hswap hX)

/-- **Desargues' theorem** in the projective space `ℙ K V` over a division ring `K`: two
triangles `A, B, C` and `A', B', C'` in perspective from a point `O`, whose corresponding sides
lie on distinct lines, are in perspective from a line. Here `X`, `Y`, `Z` are meets of `AB` and
`A'B'`, of `AC` and `A'C'`, of `BC` and `B'C'`. The centre may be a vertex and a vertex may be
fixed, and `V` may have any dimension. -/
theorem desargues {O A B C A' B' C' X Y Z : ℙ K V}
    (hABC : ¬ IsCollinear {A, B, C}) (hABC' : ¬ IsCollinear {A', B', C'})
    (hOA : IsCollinear {O, A, A'}) (hOB : IsCollinear {O, B, B'})
    (hOC : IsCollinear {O, C, C'})
    (hAB : ¬ IsCollinear {A, B, A', B'}) (hAC : ¬ IsCollinear {A, C, A', C'})
    (hBC : ¬ IsCollinear {B, C, B', C'})
    (hX : IsCollinear {A, B, X}) (hX' : IsCollinear {A', B', X})
    (hY : IsCollinear {A, C, Y}) (hY' : IsCollinear {A', C', Y})
    (hZ : IsCollinear {B, C, Z}) (hZ' : IsCollinear {B', C', Z}) :
    IsCollinear {X, Y, Z} := by
  have hAB₁ := ne₁₂_of_not_isCollinear hABC
  have hAC₁ := ne₁₃_of_not_isCollinear hABC
  have hBC₁ := ne₂₃_of_not_isCollinear hABC
  have hAB₂ := ne₁₂_of_not_isCollinear hABC'
  have hAC₂ := ne₁₃_of_not_isCollinear hABC'
  have hBC₂ := ne₂₃_of_not_isCollinear hABC'
  by_cases hfix : A = A' ∨ B = B' ∨ C = C'
  · exact desargues_of_fixed hfix hAB₁ hAC₁ hBC₁ hAB₂ hAC₂ hBC₂ hAB hAC hBC hX hX' hY hY' hZ hZ'
  by_cases hO : O = A ∨ O = B ∨ O = C ∨ O = A' ∨ O = B' ∨ O = C'
  · exact desargues_of_centre hO hOA hOB hOC hAB₁ hAC₁ hBC₁ hAB₂ hAC₂ hBC₂ hAB hAC hBC
      hX hX' hY hY' hZ hZ'
  simp only [not_or] at hfix hO
  obtain ⟨hAA', hBB', hCC'⟩ := hfix
  obtain ⟨hOA₁, hOB₁, hOC₁, hOA₂, hOB₂, hOC₂⟩ := hO
  exact desargues_of_ne hOA hOB hOC hOA₁ hOA₂ hAA' hOB₁ hOB₂ hBB' hOC₁ hOC₂ hCC' hAB₁ hAC₁
    hBC₁ hAB₂ hAC₂ hBC₂ hAB hAC hBC hX hX' hY hY' hZ hZ'

end Projectivization
