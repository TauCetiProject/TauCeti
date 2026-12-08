/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Projectivization.PSL.Stabilizer
-- Non-public: `Matrix.GeneralLinearGroup.fin_two_smul` computes the action on `K²` entrywise.
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The unipotent radical at a point of the projective line, in `GL₂`

Mathlib's `Matrix.SpecialLinearGroup.lineStab L` is the unipotent radical attached to a subspace
`L ⊆ Kⁿ`: the matrices `A ∈ SL(n, K)` with `A w - w ∈ L` for every vector `w`. For a point `c` of
the projective line `ℙ¹(K) = ℙ K (Fin 2 → K)`, its image `(lineStab c.submodule).map toGL` in
`GL₂(K)` is the **translation subgroup** at `c`, the conjugate `σ N(K) σ⁻¹` of the upper unipotent
group `N(K)` by any `σ` with `σ ∞ = c`. For a discrete subgroup `Γ ≤ GL₂(K)` and a cusp `c` of `Γ`,
its intersection with `Γ` is the translation lattice of the cusp.

This file describes the translation subgroup inside `GL₂(K)`. An element lies in it iff it fixes a
vector spanning `c` and has determinant one; so it fixes `c`, at `∞ = [1 : 0]` it consists of the
translations `!![1, b; 0, 1]`, and moving `c` by any `g ∈ GL₂(K)` conjugates it by `g` (Mathlib's
`Matrix.SpecialLinearGroup.lineStab_smul` does this for `g ∈ SL₂(K)`).

## Main results

* `Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_span_singleton_iff`: for `v ≠ 0`, an element of
  `GL₂(K)` comes from `lineStab (K ∙ v)` iff it fixes `v` and has determinant one.
* `Matrix.SpecialLinearGroup.map_toGL_lineStab_le_stabilizer` and
  `Matrix.SpecialLinearGroup.map_toGL_lineStab_subgroupOf_le_stabilizer`: the translations at `c`
  fix `c`.
* `Matrix.SpecialLinearGroup.mem_map_toGL_lineStab_infty_iff`: at `∞ = [1 : 0]` the translation
  subgroup is the image of `Matrix.GeneralLinearGroup.upperRightHom`.
* `Matrix.SpecialLinearGroup.map_toGL_lineStab_smul`: the translation subgroup at `g • c` is the
  conjugate by `g ∈ GL₂(K)` of the translation subgroup at `c`.
-/

public section

open MulAction Projectivization
open scoped LinearAlgebra.Projectivization

namespace Matrix.SpecialLinearGroup

variable {K : Type*} [Field K]

/-- A vector `u ∈ K²` lies on the line through a nonzero `v` iff `u₀ v₁ = u₁ v₀`. -/
private theorem mem_span_singleton_iff_fin_two {u v : Fin 2 → K} (hv : v ≠ 0) :
    u ∈ K ∙ v ↔ u 0 * v 1 = u 1 * v 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ by rw [← ha]; simp only [Pi.smul_apply, smul_eq_mul]; ring, fun h ↦ ?_⟩
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
    have hu0 : u 0 = 0 := by simpa [h0, h1] using h
    exact ⟨u 1 / v 1, funext (Fin.forall_fin_two.2 ⟨by simp [h0, hu0], by simp [h1]⟩)⟩
  · refine ⟨u 0 / v 0, funext (Fin.forall_fin_two.2 ⟨by simp [h0], ?_⟩)⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff h0, h]

/-- **The translations at the line through `v`**: for a nonzero `v ∈ K²`, an element of `GL₂(K)`
comes from the unipotent radical `lineStab (K ∙ v)` iff it fixes `v` and has determinant one. -/
theorem mem_map_toGL_lineStab_span_singleton_iff {v : Fin 2 → K} (hv : v ≠ 0)
    {g : GL (Fin 2) K} :
    g ∈ (lineStab (K ∙ v)).map toGL ↔ g • v = v ∧ GeneralLinearGroup.det g = 1 := by
  -- A scalar killing both coordinates of `v` is zero.
  have hcancel {D : K} (hx : D * v 0 = 0) (hy : D * v 1 = 0) : D = 0 := by
    by_contra hD
    exact hv (funext (Fin.forall_fin_two.2
      ⟨(mul_eq_zero.1 hx).resolve_left hD, (mul_eq_zero.1 hy).resolve_left hD⟩))
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    -- The two columns of `A - 1` lie on the line `K ∙ v`.
    have h0 := (mem_span_singleton_iff_fin_two hv).1 (hA (Pi.single 0 1))
    have h1 := (mem_span_singleton_iff_fin_two hv).1 (hA (Pi.single 1 1))
    have hdet : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.prop
    simp only [SpecialLinearGroup.smul_def, smul_eq_mulVec, mulVec_single_one, Pi.sub_apply,
      col_apply, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
      sub_zero, one_ne_zero] at h0 h1
    rw [det_fin_two] at hdet
    -- `A - 1` has rank at most one, so its determinant vanishes and `tr A = 2`.
    have hD := hcancel
      (D := (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0)
      (by linear_combination (-(A 0 0 - 1)) * h1 + A 0 1 * h0)
      (by linear_combination (A 1 1 - 1) * h0 - A 1 0 * h1)
    refine ⟨funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), coeToGL_det A⟩ <;>
      simp only [GeneralLinearGroup.fin_two_smul, coe_GL_coe_matrix, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · linear_combination h1 + v 0 * hdet - v 0 * hD
    · linear_combination -h0 + v 1 * hdet - v 1 * hD
  · rintro ⟨hgv, hdet⟩
    obtain ⟨A, rfl⟩ : g ∈ toGL.range := by rw [range_toGL_eq_ker_det]; exact hdet
    refine ⟨A, (mem_lineStab_iff _ _).2 fun w ↦ ?_, rfl⟩
    have hdet' : (A : Matrix (Fin 2) (Fin 2) K).det = 1 := A.prop
    have e0 := congrFun hgv 0
    have e1 := congrFun hgv 1
    simp only [GeneralLinearGroup.fin_two_smul, coe_GL_coe_matrix, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    rw [det_fin_two] at hdet'
    -- `A - 1` kills `v ≠ 0`, so its determinant vanishes and `tr A = 2`.
    have hD := hcancel
      (D := (A 0 0 - 1) * (A 1 1 - 1) - A 0 1 * A 1 0)
      (by linear_combination (A 1 1 - 1) * e0 - A 0 1 * e1)
      (by linear_combination (A 0 0 - 1) * e1 - A 1 0 * e0)
    rw [SpecialLinearGroup.smul_def, smul_eq_mulVec, mem_span_singleton_iff_fin_two hv]
    simp only [mulVec_fin_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (w 0 * v 1 - w 1 * v 0) * (hdet' - hD) - w 0 * e1 + w 1 * e0

/-- The translations at `c` fix `c`. -/
theorem map_toGL_lineStab_le_stabilizer (c : ℙ K (Fin 2 → K)) :
    (lineStab c.submodule).map toGL ≤ stabilizer (GL (Fin 2) K) c := by
  induction c with | h v hv =>
  intro g hg
  rw [submodule_mk, mem_map_toGL_lineStab_span_singleton_iff hv] at hg
  rw [mem_stabilizer_iff, smul_mk]
  exact (mk_eq_mk_iff K _ _ _ hv).2 ⟨1, by rw [one_smul, hg.1]⟩

/-- The translations of a subgroup `Γ ≤ GL₂(K)` at `c` lie in the stabilizer of `c` in `Γ`. -/
theorem map_toGL_lineStab_subgroupOf_le_stabilizer (Γ : Subgroup (GL (Fin 2) K))
    (c : ℙ K (Fin 2 → K)) :
    ((lineStab c.submodule).map toGL).subgroupOf Γ ≤ stabilizer Γ c := by
  rw [← stabilizer_subgroupOf]
  exact Subgroup.subgroupOf_mono Γ (map_toGL_lineStab_le_stabilizer c)

/-- **The translations at `∞ = [1 : 0]`** are the matrices `!![1, b; 0, 1]`. -/
theorem mem_map_toGL_lineStab_infty_iff {g : GL (Fin 2) K} :
    g ∈ (lineStab (K ∙ ![(1 : K), 0])).map toGL ↔
      ∃ b : K, GeneralLinearGroup.upperRightHom b = g := by
  rw [mem_map_toGL_lineStab_span_singleton_iff (by simp), GeneralLinearGroup.fin_two_smul,
    Units.ext_iff, GeneralLinearGroup.val_det_apply, Units.val_one, det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
    Matrix.vecCons_inj, and_true]
  constructor
  · rintro ⟨⟨h00, h10⟩, hdet⟩
    rw [h00, h10, mul_zero, sub_zero, one_mul] at hdet
    refine ⟨(g : Matrix (Fin 2) (Fin 2) K) 0 1, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, hdet]
  · rintro ⟨b, rfl⟩
    simp

/-- **Conjugation moves the translations with the point**: for `g ∈ GL₂(K)`, the translation
subgroup at `g • c` is the conjugate by `g` of the translation subgroup at `c`. -/
theorem map_toGL_lineStab_smul (g : GL (Fin 2) K) (c : ℙ K (Fin 2 → K)) :
    (lineStab (g • c).submodule).map toGL =
      ((lineStab c.submodule).map toGL).map (MulAut.conj g).toMonoidHom := by
  induction c with | h v hv =>
  ext h
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, smul_mk, submodule_mk, submodule_mk,
    mem_map_toGL_lineStab_span_singleton_iff ((smul_ne_zero_iff_ne g).mpr hv),
    mem_map_toGL_lineStab_span_singleton_iff hv, mul_smul, mul_smul, inv_smul_eq_iff, map_mul,
    map_mul, map_inv, mul_comm, mul_inv_cancel_left]

end Matrix.SpecialLinearGroup
