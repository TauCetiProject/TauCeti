/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# Independence of projective points under injective linear maps and linear actions

A family of points `[v i]` of a projective space is independent exactly when the vectors `v i`
are linearly independent, whatever representatives are chosen
(`Projectivization.independent_mk_iff`). Consequently an injective linear map `f` preserves
and reflects independence of families of points (`Projectivization.independent_map_iff`): the
image family `[f (v i)]` is independent exactly when `[v i]` is. In particular a group acting
linearly on `V`, such as the general or special linear group, preserves and reflects independence
of families of points of `ℙ K V` (`Projectivization.independent_smul_iff`), so no such group can
carry an independent family to a dependent one. An independent family of points is injective
(`Projectivization.Independent.injective`). The converse fails: for linearly independent `u` and
`v`, the points `[u]`, `[v]`, `[u + v]` are pairwise distinct
(`Projectivization.injective_mk_pair_add`), though dependent.

For linearly independent `u` and `v`, the points `[u + a v]` for the scalars `a` are also pairwise
distinct (`Projectivization.injective_mk_add_smul`). On arbitrary nonzero representatives, an
injective map between projective spaces preserves and reflects linear independence of pairs
(`Projectivization.linearIndependent_pair_iff_of_injective`).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A family of points `[v i]` is independent exactly when the vectors `v i` are linearly
independent. -/
theorem independent_mk_iff {v : ι → V} (hv : ∀ i, v i ≠ 0) :
    Independent (fun i ↦ mk K (v i) (hv i)) ↔ LinearIndependent K v := by
  refine ⟨fun h ↦ ?_, Independent.mk v hv⟩
  rw [independent_iff] at h
  choose a ha using fun i ↦ exists_smul_eq_mk_rep K (v i) (hv i)
  have h' : LinearIndependent K (a • v) := by
    convert h using 1
    funext i
    exact ha i
  simpa using h'.units_smul a⁻¹

/-- The points of an independent family are pairwise distinct. -/
theorem Independent.injective {x : ι → ℙ K V} (hx : Independent x) : Function.Injective x :=
  (independent_iff.1 hx).injective.of_comp

/-- For linearly independent vectors `u` and `v`, the points `[u]`, `[v]` and `[u + v]` are pairwise
distinct. -/
theorem injective_mk_pair_add {u v : V} (h : LinearIndependent K ![u, v]) :
    Function.Injective ![mk K u (h.ne_zero 0), mk K v (h.ne_zero 1),
      mk K (u + v) ((LinearIndependent.pair_add_right_iff.2 h).ne_zero 1)] := by
  have hne {a b : V} (h : LinearIndependent K ![a, b]) :
      mk K a (h.ne_zero 0) ≠ mk K b (h.ne_zero 1) :=
    (independent_pair_iff_ne _ _).1 ((independent_mk_iff_LinearIndependent _ _).2 h)
  refine Fin.cons_injective_iff.2 ⟨?_, Matrix.injective_pair_iff_ne.2
    (hne (LinearIndependent.pair_add_left_iff.2 h)).symm⟩
  rw [Matrix.range_cons_cons_empty, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hne h, hne (LinearIndependent.pair_add_right_iff.2 h)⟩

/-- For linearly independent vectors `u` and `v`, the points `[u + a v]` for the scalars `a` are
pairwise distinct. -/
theorem injective_mk_add_smul {u v : V} (h : LinearIndependent K ![u, v]) :
    Function.Injective fun a : K ↦ mk K (u + a • v)
      fun h₀ ↦ one_ne_zero (LinearIndependent.pair_iff.1 h 1 a (by rwa [one_smul])).1 := by
  intro a b hab
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).1 hab
  rw [smul_add, smul_smul] at hc
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := c) (t := c * b) (s' := 1) (t' := a) (by rwa [one_smul])
  rw [← h₂, h₁, one_mul]

/-- On arbitrary nonzero representatives, an injective map between projective spaces preserves
and reflects linear independence of pairs. -/
theorem linearIndependent_pair_iff_of_injective {L W : Type*} [DivisionRing L]
    [AddCommGroup W] [Module L W] {f : ℙ K V → ℙ L W} (hf : Function.Injective f)
    {u v : V} {hu : u ≠ 0} {hv : v ≠ 0} {u' v' : W} {hu' : u' ≠ 0} {hv' : v' ≠ 0}
    (hfu : mk L u' hu' = f (mk K u hu)) (hfv : mk L v' hv' = f (mk K v hv)) :
    LinearIndependent L ![u', v'] ↔ LinearIndependent K ![u, v] := by
  rw [← independent_mk_iff_LinearIndependent hu' hv', independent_pair_iff_ne, hfu, hfv,
    hf.ne_iff, ← independent_pair_iff_ne, independent_mk_iff_LinearIndependent hu hv]

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- An injective linear map preserves and reflects independence of families of points of
projective spaces. -/
@[simp]
theorem independent_map_iff {f : V →ₗ[K] W} (hf : Function.Injective f) {x : ι → ℙ K V} :
    Independent (fun i ↦ (x i).map f hf) ↔ Independent x := by
  have hx : x = fun i ↦ mk K (x i).rep (x i).rep_ne_zero := funext fun i ↦ (mk_rep (x i)).symm
  have hfx : ∀ i, f (x i).rep ≠ 0 := fun i ↦ (map_ne_zero_iff f hf).2 (x i).rep_ne_zero
  rw [hx]
  simp only [map_mk]
  rw [independent_mk_iff hfx, independent_mk_iff fun i ↦ (x i).rep_ne_zero]
  exact f.linearIndependent_iff_of_injOn hf.injOn

/-- A group acting linearly on `V` preserves and reflects independence of families of points of
`ℙ K V`. -/
@[simp]
theorem independent_smul_iff {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G K V]
    (g : G) {x : ι → ℙ K V} : Independent (g • x) ↔ Independent x := by
  -- The action of `g` is the projective map of the linear equivalence `v ↦ g • v`.
  have hg : g • x = fun i ↦ (x i).map (DistribMulAction.toLinearEquiv K V g).toLinearMap
      (DistribMulAction.toLinearEquiv K V g).injective := by
    funext i
    rw [Pi.smul_apply]
    induction x i using Projectivization.ind with | h v hv =>
    simp only [smul_mk, map_mk, LinearEquiv.coe_toLinearMap, DistribMulAction.toLinearEquiv_apply]
  rw [hg, independent_map_iff]

end Projectivization
