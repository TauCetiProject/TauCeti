/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Pascal
import TauCeti.LinearAlgebra.Projectivization.Collinear
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints
import TauCeti.LinearAlgebra.QuadraticForm.TangentHyperplane

/-!
# Brianchon's theorem

This file proves Brianchon's theorem over every field `K`: if the six sides of a hexagon in the
projective plane are tangent to a conic at points of which no three are collinear, then its three
diagonals pass through one point. The conic is the zero set of a quadratic form `Q` on `K³`, and the
line `t i` is tangent at `p i` if `p i` is its only point on the conic. Lines are given by their
normals, so the vertices of the hexagon are the points `cross (t i) (t (i + 1))`.

If the polar form of `Q` is nondegenerate, it maps the points `p i` to the normals `t i`, and
Pascal's theorem for these normals gives the result. Otherwise, in particular in characteristic two,
all six lines pass through one point, which is then every vertex, and the result is trivial.

## Main statements

* `Projectivization.brianchon`: Brianchon's theorem over every field.

## References

* R. Schultz, *Essential Concepts of Projective Geometry*, Theorem VII.25, p. 171, for a
  nonsingular conic over a field with `2 ≠ 0`.
-/

public section

open Matrix QuadraticMap
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K : Type*} [Field K] {Q : QuadraticForm K (Fin 3 → K)} {p t : Fin 6 → ℙ K (Fin 3 → K)}

/-- If `p 0, p 1, p 2` are not collinear and each `p i` is the only point of the line `t i` at which
`Q` vanishes, then no `p i` lies in the kernel of the polar form of `Q`. -/
private theorem polarBilin_rep_ne_zero (hQ : ∀ i, Q (p i).rep = 0)
    (hcol : ¬ IsCollinear {p 0, p 1, p 2}) (ht : ∀ i, (p i).orthogonal (t i))
    (htan : ∀ i (x : ℙ K (Fin 3 → K)), x.orthogonal (t i) → Q x.rep = 0 → x = p i) (i : Fin 6) :
    Q.polarBilin (p i).rep ≠ 0 := by
  classical
  intro hi
  -- If `polar Q (p j) ≠ 0`, then `p i` lies on `t j`, so `p i = p j`.
  have hB (j : Fin 6) : Q.polarBilin (p j).rep = 0 := by
    by_contra hj
    refine hj (htan j (p i) ?_ (hQ i) ▸ hi)
    rw [orthogonal_iff_polar_rep_eq_zero (ht j) (hQ j) (htan j) hj, polar_comm,
      ← polarBilin_apply_apply, hi, LinearMap.zero_apply]
  have hli := (linearIndependent_iff_not_isCollinear_mk (K := K) (p 0).rep_ne_zero
    (p 1).rep_ne_zero (p 2).rep_ne_zero).2 (by simpa only [mk_rep] using hcol)
  -- So `Q` vanishes on the span of the `p j`, that is, everywhere.
  have hQ₀ (v : Fin 3 → K) : Q v = 0 := by
    refine ((isTotallyIsotropic_span_iff (s := Set.range ![(p 0).rep, (p 1).rep, (p 2).rep])).2
      ⟨Set.forall_mem_range.2 fun j => ?_, Set.forall_mem_range.2 fun j w _ => ?_⟩).apply_eq_zero
      (hli.span_eq_top_of_card_eq_finrank (by simp) ▸ Submodule.mem_top)
    · fin_cases j <;> simp [hQ]
    · rw [← polarBilin_apply_apply]
      fin_cases j <;> simp [hB]
  have hp₀₁ : p 0 ≠ p 1 := ne₁₂_of_not_isCollinear hcol
  have h01 : t 0 ≠ t 1 := fun h => hp₀₁ (htan 1 _ (h ▸ ht 0) (hQ₀ _))
  exact hp₀₁ ((htan 0 _ (cross_orthogonal_left h01) (hQ₀ _)).symm.trans
    (htan 1 _ (cross_orthogonal_right h01) (hQ₀ _)))

/-- If no three of the points `p i` are collinear and each `p i` is the only point of the line `t i`
at which `Q` vanishes, then the normals `t i` satisfy the conclusion of Pascal's theorem. -/
private theorem isCollinear_cross_cross_of_tangent [DecidableEq K] (hQ : ∀ i, Q (p i).rep = 0)
    (hcol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ IsCollinear {p i, p j, p k})
    (ht : ∀ i, (p i).orthogonal (t i))
    (htan : ∀ i (x : ℙ K (Fin 3 → K)), x.orthogonal (t i) → Q x.rep = 0 → x = p i) :
    IsCollinear {cross (cross (t 0) (t 1)) (cross (t 3) (t 4)),
      cross (cross (t 1) (t 2)) (cross (t 4) (t 5)),
      cross (cross (t 2) (t 3)) (cross (t 5) (t 0))} := by
  have ht₀ : t.Injective := fun i j h => by
    by_contra hij
    obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 6, ∃ k, i ≠ k ∧ j ≠ k) i j
    exact ne₁₂_of_not_isCollinear (hcol i j k hij hjk hik) (htan j _ (h ▸ ht i) (hQ i))
  have hne := polarBilin_rep_ne_zero hQ (hcol 0 1 2 (by decide) (by decide) (by decide)) ht htan
  by_cases! hker : ∃ v, Q.polarBilin v = 0 ∧ v ≠ 0
  · -- The point `[v]` lies on every tangent, so all the meets are `[v]`.
    obtain ⟨v, hBv, hv⟩ := hker
    have hmem (i : Fin 6) : (mk K v hv).orthogonal (t i) := by
      rw [orthogonal_iff_polar_rep_eq_zero (ht i) (hQ i) (htan i) (hne i),
        polar_rep_mk_eq_zero_iff, polar_comm]
      rw [← polarBilin_apply_apply, hBv, LinearMap.zero_apply]
    have hmeet (i j : Fin 6) (hij : i ≠ j) : cross (t i) (t j) = mk K v hv :=
      (eq_cross_of_orthogonal (ht₀.ne hij) (hmem i) (hmem j)).symm
    simp [hmeet, Projectivization.cross_self]
  -- The polar form gives an automorphism `e` of `K³` with `t i = [e (p i)]`.
  let e : (Fin 3 → K) ≃ₗ[K] Fin 3 → K := .ofInjectiveEndo
    ((dotProductEquiv K (Fin 3)).symm.toLinearMap ∘ₗ Q.polarBilin)
    ((injective_iff_map_eq_zero _).2 fun v hv => hker v (by simpa using hv))
  have hte (i : Fin 6) : t i = mk K (e (p i).rep) (e.map_ne_zero_iff.2 (rep_ne_zero _)) := by
    simpa [e] using eq_mk_dotProductEquiv_symm_polarBilin (ht i) (hQ i) (htan i) (hne i)
  have hnc (i j k : Fin 6) {S : Set (ℙ K (Fin 3 → K))} (h : i ≠ j ∧ i ≠ k ∧ j ≠ k)
      (hS : t i ∈ S ∧ t j ∈ S ∧ t k ∈ S) : ¬ IsCollinear S := by
    rw [isCollinear_iff_exists_orthogonal]
    rintro ⟨w, hw⟩
    have hl (l : Fin 6) (hl : t l ∈ S) :
        (p l).orthogonal (mk K (e w.rep) (e.map_ne_zero_iff.2 w.rep_ne_zero)) := by
      rw [← mk_rep (p l), orthogonal_mk, dotProduct_comm, ← dotProductEquiv_apply_apply]
      simpa [e, polar_comm] using (orthogonal_iff_polar_rep_eq_zero (ht l) (hQ l) (htan l) (hne l)
        w).1 (orthogonal_comm.1 (hw _ hl))
    exact hcol i j k h.1 h.2.2 h.2.1 (isCollinear_iff_exists_orthogonal.2
      ⟨_, by simpa using ⟨hl i hS.1, hl j hS.2.1, hl k hS.2.2⟩⟩)
  -- The normals `t i` lie on the conic `Q ∘ e⁻¹`.
  refine (exists_quadraticForm_iff_isCollinear t (fun i => ht₀.ne (by decide +revert))
    (hnc 0 1 3 (by decide) (by simp)) (hnc 1 2 4 (by decide) (by simp))
    (hnc 2 3 5 (by decide) (by simp))).1 ⟨Q.comp e.symm.toLinearMap, fun h => hne 0 ?_, fun i => ?_⟩
  · have hQ₀ (v : Fin 3 → K) : Q v = 0 := by simpa using congr($h (e v))
    ext
    simp [polar, hQ₀]
  · rw [hte i, map_rep_mk_eq_zero_iff]
    simpa using hQ i

/-- **Brianchon's theorem**: let no three of the points `p 0, ..., p 5` of the conic `Q = 0` in
`ℙ K (Fin 3 → K)` be collinear, and let the line with normal `t i` pass through `p i` and meet the
conic at no other point. Then the diagonals of the hexagon with sides `t 0, ..., t 5`, which join
the opposite vertices `cross (t i) (t (i + 1))` and `cross (t (i + 3)) (t (i + 4))`, pass through
one point `O`. If the polar form of `Q` is degenerate, in particular in characteristic two, then all
six vertices coincide and the conclusion is trivial. -/
theorem brianchon [DecidableEq K] (Q : QuadraticForm K (Fin 3 → K)) (p t : Fin 6 → ℙ K (Fin 3 → K))
    (hQ : ∀ i, Q (p i).rep = 0)
    (hp : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ IsCollinear {p i, p j, p k})
    (ht : ∀ i, (p i).orthogonal (t i))
    (htan : ∀ i (x : ℙ K (Fin 3 → K)), x.orthogonal (t i) → Q x.rep = 0 → x = p i) :
    ∃ O : ℙ K (Fin 3 → K),
      IsCollinear {cross (t 0) (t 1), cross (t 3) (t 4), O} ∧
      IsCollinear {cross (t 1) (t 2), cross (t 4) (t 5), O} ∧
      IsCollinear {cross (t 2) (t 3), cross (t 5) (t 0), O} := by
  obtain ⟨O, hO⟩ := isCollinear_iff_exists_orthogonal.1 <|
    isCollinear_cross_cross_of_tangent hQ hp ht htan
  have hdiag {a b : ℙ K (Fin 3 → K)} (h : (cross a b).orthogonal O) : IsCollinear {a, b, O} := by
    rcases eq_or_ne a b with rfl | hab
    · simp [isCollinear_pair]
    · exact isCollinear_iff_exists_orthogonal.2 ⟨cross a b, by
        simp [orthogonal_cross_left hab, orthogonal_cross_right hab, orthogonal_comm.1 h]⟩
  exact ⟨O, hdiag (hO _ (by simp)), hdiag (hO _ (by simp)), hdiag (hO _ (by simp))⟩

end Projectivization
