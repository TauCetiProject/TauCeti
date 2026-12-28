/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.blockCongruenceSubgroup` and its diagonal blocks `BlockCongruenceSubgroup.diagBlocks`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Congruence
-- `Matrix.GeneralLinearGroup.center_eq_range_scalar`.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Line-stabilizer congruence subgroups and their normalized determinant

Let `R` be a commutative ring, `I` an ideal of `R`, and `i` an index of the square matrices of
size `n`. The **line congruence subgroup** `K₀(I) ⊆ GL_n(R)` consists of the invertible matrices
whose reduction modulo `I` stabilizes the coordinate line spanned by `eᵢ`: the entries of column
`i` off the diagonal lie in `I`. It is the block congruence subgroup
`TauCeti.blockCongruenceSubgroup` for the ranking that puts `i` before every other index. Over
the valuation ring `O_v` of a nonarchimedean local field, with `I` the maximal ideal and `i` the
first index, its image in `PGL_n(O_v)` is the Taylor–Wiles level `K₀(v)`, and for `n = 2` and
`I = (ϖ_v^c)` it is the level `Γ₀(v^c)`.

The reduction of `g ∈ K₀(I)` acts on the line `(R ⧸ I) eᵢ` through the unit `gᵢᵢ mod I`: this is
the **line character** `K₀(I) → (R ⧸ I)ˣ`. The **normalized determinant**
`det(g) · gᵢᵢ⁻ⁿ mod I` is the determinant of the representative normalized to have `(i, i)` entry
`1`; it is trivial on scalar matrices. For `n = 2` and `i = 0` it is the ratio `g₁₁ / g₀₀` of the
diagonal entries modulo `I`.

For a subgroup `H` of `(R ⧸ I)ˣ`, the matrices of `K₀(I)` whose normalized determinant lies in
`H` form a subgroup `K_H(I)`, which contains the scalar matrices. For `H = ⊥` this is the
Taylor–Wiles level `K₁(v)` (for `n = 2`, the level `Γ₁(v^c)`: the diagonal entries agree modulo
`I`), for `H = ⊤` it is `K₀(I)`, and for `H` the `p`-primary subgroup it is `Γ_p(v^c)`. When `I`
lies in the Jacobson radical and `n` has at least two indices, the normalized determinant is
surjective, so `K₀(I) ⧸ K₁(I) ≃* (R ⧸ I)ˣ` and `[K_H(I) : K₁(I)] = #H`.

## Main declarations

* `TauCeti.lineCongruenceSubgroup i I`: the subgroup `K₀(I)` of `GL_n(R)`.
* `TauCeti.mem_lineCongruenceSubgroup_iff`: membership through column `i`.
* `TauCeti.inv_mul_mem_lineCongruenceSubgroup_iff`: the left cosets of `K₀(I)`, through the
  reductions of the `i`-th columns.
* `TauCeti.lineCongruenceSubgroup_zero_eq_upperTriangularCongruenceSubgroup`: for `n = 2` and
  `i = 0`, `K₀(I)` is the upper-triangular congruence subgroup.
* `TauCeti.center_le_lineCongruenceSubgroup`: `K₀(I)` contains the scalar matrices.
* `TauCeti.LineCongruenceSubgroup.lineChar`, `TauCeti.LineCongruenceSubgroup.normalizedDet`: the
  line character and the normalized determinant `K₀(I) →* (R ⧸ I)ˣ`.
* `TauCeti.LineCongruenceSubgroup.normalizedDet_surjective`: surjectivity when `I` lies in the
  Jacobson radical and `n` is nontrivial.
* `TauCeti.lineCongruenceSubgroupOf i H`: the subgroup `K_H(I)` of `GL_n(R)`.
* `TauCeti.lineCongruenceSubgroupOf_le_lineCongruenceSubgroupOf_iff`: `K_H(I) ≤ K_{H'}(I)` exactly
  when `H ≤ H'`, when `I` lies in the Jacobson radical and `n` is nontrivial.
* `TauCeti.LineCongruenceSubgroup.val_normalizedDet_mul_mk_apply_zero_zero`: for `n = 2` and
  `i = 0`, the normalized determinant is the diagonal ratio `g₁₁ / g₀₀` modulo `I`.
* `TauCeti.mem_lineCongruenceSubgroupOf_fin_two_iff`: for `n = 2`, `K_H(I)` consists of the
  matrices with lower-left entry in `I` and diagonal ratio modulo `I` in `H`.
* `TauCeti.mem_lineCongruenceSubgroupOf_bot_fin_two_iff`: for `n = 2`, `K₁(I)` consists of the
  matrices with lower-left entry in `I` and diagonal entries congruent modulo `I`.
* `TauCeti.LineCongruenceSubgroup.quotientEquiv`: `K₀(I) ⧸ K₁(I) ≃* (R ⧸ I)ˣ`.
* `TauCeti.relIndex_lineCongruenceSubgroupOf_bot`: `[K_H(I) : K₁(I)] = #H`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §5.2.1 and §9.0.1.
-/

public section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {I : Ideal R}

/-- The **line congruence subgroup** of `GL_n(R)` modulo an ideal `I` for the index `i`: the
invertible matrices whose reduction modulo `I` stabilizes the line spanned by `eᵢ`, that is, whose
column `i` vanishes off the diagonal modulo `I`. It is the block congruence subgroup for the
ranking that puts `i` before every other index. -/
def lineCongruenceSubgroup (i : n) (I : Ideal R) : Subgroup (GL n R) :=
  blockCongruenceSubgroup (fun j ↦ decide (j ≠ i)) ⊤ I

/-- The line congruence subgroup is the block congruence subgroup `P(⊤, I)` for the ranking that
puts `i` before every other index. -/
theorem lineCongruenceSubgroup_def (i : n) (I : Ideal R) :
    lineCongruenceSubgroup i I = blockCongruenceSubgroup (fun j ↦ decide (j ≠ i)) ⊤ I :=
  (rfl)

/-- Membership in the line congruence subgroup modulo `I`: every entry of column `i` off the
diagonal lies in `I`. -/
@[simp]
theorem mem_lineCongruenceSubgroup_iff {i : n} {g : GL n R} :
    g ∈ lineCongruenceSubgroup i I ↔ ∀ j, j ≠ i → (g : Matrix n n R) j i ∈ I := by
  rw [lineCongruenceSubgroup_def, mem_blockCongruenceSubgroup_iff_of_le le_top]
  simp only [Submodule.mem_top, implies_true, and_true]
  refine ⟨fun h j hj ↦ h (by simp [hj]), fun h j k hjk ↦ ?_⟩
  have hk : k = i := by
    by_contra hk
    rw [decide_eq_true hk] at hjk
    exact absurd hjk (not_lt.mpr (Bool.le_true _))
  subst hk
  exact h j fun hj ↦ by simp [hj] at hjk

/-- **Cosets of the line congruence subgroup**: `g` and `g'` lie in the same left coset exactly
when, modulo `I`, the `i`-th column of `g'` is a multiple of that of `g`. -/
theorem inv_mul_mem_lineCongruenceSubgroup_iff {i : n} {g g' : GL n R} :
    g⁻¹ * g' ∈ lineCongruenceSubgroup i I ↔
      ∃ r : R, ∀ k, (g' : Matrix n n R) k i - r * (g : Matrix n n R) k i ∈ I := by
  rw [mem_lineCongruenceSubgroup_iff]
  refine ⟨fun h ↦ ⟨((g⁻¹ * g' : GL n R) : Matrix n n R) i i, fun k ↦ ?_⟩, fun ⟨r, hr⟩ k hk ↦ ?_⟩
  · have hk : (g' : Matrix n n R) k i =
        ∑ m, (g : Matrix n n R) k m * ((g⁻¹ * g' : GL n R) : Matrix n n R) m i := by
      rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel_left]
    rw [hk, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_comm, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun m hm ↦ I.mul_mem_left _ (h m (Finset.ne_of_mem_erase hm))
  · -- The `(k, i)` entry of `g⁻¹ g'` is that of `g⁻¹ (g' - r g)`, because `k ≠ i`.
    have h₁ : ∑ m, ((g⁻¹ : GL n R) : Matrix n n R) k m * (g : Matrix n n R) m i = 0 := by
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_apply_ne hk]
    have h₂ : ((g⁻¹ * g' : GL n R) : Matrix n n R) k i = ∑ m, ((g⁻¹ : GL n R) : Matrix n n R) k m *
        ((g' : Matrix n n R) m i - r * (g : Matrix n n R) m i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ r, ← Finset.mul_sum, h₁]
      rw [mul_zero, sub_zero, Units.val_mul, Matrix.mul_apply]
    rw [h₂]
    exact Ideal.sum_mem _ fun m _ ↦ I.mul_mem_left _ (hr m)

/-- The line congruence subgroup grows with the ideal. -/
theorem lineCongruenceSubgroup_mono {J : Ideal R} (h : I ≤ J) (i : n) :
    lineCongruenceSubgroup i I ≤ lineCongruenceSubgroup i J := fun _ hg ↦
  mem_lineCongruenceSubgroup_iff.mpr fun j hj ↦ h (mem_lineCongruenceSubgroup_iff.mp hg j hj)

/-- Modulo the unit ideal, every invertible matrix lies in the line congruence subgroup. -/
@[simp]
theorem lineCongruenceSubgroup_top (i : n) : lineCongruenceSubgroup i (⊤ : Ideal R) = ⊤ := by
  ext g
  simp

/-- For `2 × 2` matrices and the index `0`, the line congruence subgroup is the upper-triangular
congruence subgroup `Γ₀(I)`. -/
theorem lineCongruenceSubgroup_zero_eq_upperTriangularCongruenceSubgroup (I : Ideal R) :
    lineCongruenceSubgroup (0 : Fin 2) I = upperTriangularCongruenceSubgroup (Fin 2) I := by
  ext g
  simp [Fin.forall_fin_two]

/-- Every scalar matrix lies in the line congruence subgroup. -/
theorem scalar_mem_lineCongruenceSubgroup (i : n) (u : Rˣ) :
    GeneralLinearGroup.scalar n u ∈ lineCongruenceSubgroup i I :=
  mem_lineCongruenceSubgroup_iff.mpr fun j hj ↦ by
    simp [GeneralLinearGroup.coe_scalar, hj]

/-- The line congruence subgroup contains the center of `GL_n(R)`, the scalar matrices. -/
theorem center_le_lineCongruenceSubgroup (i : n) (I : Ideal R) :
    Subgroup.center (GL n R) ≤ lineCongruenceSubgroup i I := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  rintro _ ⟨u, rfl⟩
  exact scalar_mem_lineCongruenceSubgroup i u

namespace LineCongruenceSubgroup

/-- For the ranking that puts `i` before every other index, the `false` block consists of `i`
alone, so it is a subsingleton. -/
instance subsingleton_decide_ne_eq_false (i : n) : Subsingleton {j // decide (j ≠ i) = false} :=
  ⟨fun a b ↦ Subtype.ext <| by grind⟩

/-- The **line character** of the line congruence subgroup modulo `I`: the unit `gᵢᵢ mod I` by
which the reduction of `g` acts on the line spanned by `eᵢ`. It is the determinant of the
diagonal block `{i}` of the block congruence subgroup. -/
def lineChar (i : n) (I : Ideal R) : lineCongruenceSubgroup i I →* (R ⧸ I)ˣ :=
  GeneralLinearGroup.det.comp
    ((Pi.evalMonoidHom (fun b : Bool ↦ GL {j // decide (j ≠ i) = b} (R ⧸ I)) false).comp
      ((BlockCongruenceSubgroup.diagBlocks (fun j ↦ decide (j ≠ i)) le_rfl).comp
        (Subgroup.inclusion (lineCongruenceSubgroup_def i I).le)))

/-- The line character of `g` is the diagonal entry `gᵢᵢ` reduced modulo `I`. -/
@[simp]
theorem val_lineChar {i : n} (g : lineCongruenceSubgroup i I) :
    (lineChar i I g : R ⧸ I) = Ideal.Quotient.mk I ((g : GL n R) i i) := by
  simp [lineChar, det_eq_elem_of_subsingleton _ (⟨i, by simp⟩ : {j // decide (j ≠ i) = false}),
    toSquareBlock_def]

/-- The **normalized determinant** of the line congruence subgroup modulo `I`: `det(g) · gᵢᵢ⁻ⁿ`
modulo `I`: if `h` is the reduction of `g` modulo `I`, it is the determinant of the multiple
`hᵢᵢ⁻¹ • h` whose `(i, i)` entry is `1`. It is trivial on scalar matrices. -/
def normalizedDet (i : n) (I : Ideal R) : lineCongruenceSubgroup i I →* (R ⧸ I)ˣ :=
  GeneralLinearGroup.det.comp
      ((GeneralLinearGroup.map (Ideal.Quotient.mk I)).comp (lineCongruenceSubgroup i I).subtype) *
    (lineChar i I)⁻¹ ^ Fintype.card n

/-- The normalized determinant of `g` is `det(g) · gᵢᵢ⁻ⁿ` modulo `I`. -/
theorem val_normalizedDet {i : n} (g : lineCongruenceSubgroup i I) :
    (normalizedDet i I g : R ⧸ I) =
      Ideal.Quotient.mk I ((g : GL n R) : Matrix n n R).det *
        ((lineChar i I g)⁻¹ ^ Fintype.card n : (R ⧸ I)ˣ) := by
  simp [normalizedDet, GeneralLinearGroup.map_det]

/-- The normalized determinant of `g` is `1` exactly when `det(g) ≡ gᵢᵢⁿ` modulo `I`. -/
theorem normalizedDet_eq_one_iff {i : n} (g : lineCongruenceSubgroup i I) :
    normalizedDet i I g = 1 ↔
      Ideal.Quotient.mk I ((g : GL n R) : Matrix n n R).det =
        Ideal.Quotient.mk I ((g : GL n R) i i) ^ Fintype.card n := by
  rw [← Units.val_eq_one, val_normalizedDet, inv_pow, Units.mul_inv_eq_one,
    Units.val_pow_eq_pow_val, val_lineChar]

/-- For a representative whose `(i, i)` entry is `1`, the normalized determinant is the
determinant modulo `I`. -/
theorem val_normalizedDet_of_apply_self_eq_one {i : n} (g : lineCongruenceSubgroup i I)
    (hg : (g : GL n R) i i = 1) :
    (normalizedDet i I g : R ⧸ I) = Ideal.Quotient.mk I ((g : GL n R) : Matrix n n R).det := by
  have h1 : lineChar i I g = 1 := Units.ext <| by rw [val_lineChar, hg, map_one, Units.val_one]
  rw [val_normalizedDet, h1, inv_one, one_pow, Units.val_one, mul_one]

/-- The normalized determinant is trivial on the center of `GL_n(R)`. -/
theorem normalizedDet_eq_one_of_mem_center {i : n} (g : lineCongruenceSubgroup i I)
    (hg : (g : GL n R) ∈ Subgroup.center (GL n R)) : normalizedDet i I g = 1 := by
  rw [GeneralLinearGroup.center_eq_range_scalar] at hg
  obtain ⟨u, hu⟩ := hg
  rw [normalizedDet_eq_one_iff, ← hu, GeneralLinearGroup.coe_scalar]
  simp

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the normalized
determinant is surjective: `diag(1, …, u, …, 1)`, with a lift of `u` off the index `i`, has
normalized determinant `u`. -/
theorem normalizedDet_surjective [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (normalizedDet i I) := by
  have := isLocalHom_of_le_jacobson hI
  intro u
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : R ⧸ I)
  have hau : IsUnit a := isUnit_of_map_unit (Ideal.Quotient.mk I) a (ha ▸ u.isUnit)
  let d : n → Rˣ := Function.update 1 j hau.unit
  have hd : GeneralLinearGroup.diagonal d ∈ lineCongruenceSubgroup i I :=
      mem_lineCongruenceSubgroup_iff.mpr
    fun k hk ↦ by simp [hk]
  refine ⟨⟨GeneralLinearGroup.diagonal d, hd⟩, Units.ext ?_⟩
  have hdi : (GeneralLinearGroup.diagonal d : GL n R) i i = 1 := by simp [d, hj.symm]
  rw [val_normalizedDet_of_apply_self_eq_one _ hdi, GeneralLinearGroup.coe_diagonal_apply,
      det_diagonal,
    Finset.prod_eq_single j (fun k _ hk ↦ by simp [d, hk]) (by simp)]
  simp [d, ha]

end LineCongruenceSubgroup

open LineCongruenceSubgroup

/-- For a subgroup `H` of `(R ⧸ I)ˣ`, the subgroup `K_H(I)` of `GL_n(R)`: the matrices of the line
congruence subgroup modulo `I` whose normalized determinant lies in `H`. For `H = ⊥` this is
`K₁(I)`, and for `2 × 2` matrices and `i = 0` it is `Γ₁(I)`; for `H = ⊤` it is the line
congruence subgroup itself. -/
def lineCongruenceSubgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) : Subgroup (GL n R) :=
  (H.comap (normalizedDet i I)).map (lineCongruenceSubgroup i I).subtype

/-- `K_H(I)` is the image in `GL_n(R)` of the preimage of `H` under the normalized determinant on
the line congruence subgroup. -/
theorem lineCongruenceSubgroupOf_def (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    lineCongruenceSubgroupOf i H =
      (H.comap (normalizedDet i I)).map (lineCongruenceSubgroup i I).subtype :=
  (rfl)

/-- Membership in `K_H(I)`: lying in the line congruence subgroup, with normalized determinant in
`H`. -/
@[simp]
theorem mem_lineCongruenceSubgroupOf_iff {i : n} {H : Subgroup (R ⧸ I)ˣ} {g : GL n R} :
    g ∈ lineCongruenceSubgroupOf i H ↔
      ∃ hg : g ∈ lineCongruenceSubgroup i I, normalizedDet i I ⟨g, hg⟩ ∈ H := by
  simp [lineCongruenceSubgroupOf]

/-- `K_H(I)` lies in the line congruence subgroup. -/
theorem lineCongruenceSubgroupOf_le (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    lineCongruenceSubgroupOf i H ≤ lineCongruenceSubgroup i I :=
  Subgroup.map_subtype_le _

/-- `K_H(I)` grows with `H`. -/
theorem lineCongruenceSubgroupOf_mono (i : n) {H H' : Subgroup (R ⧸ I)ˣ} (h : H ≤ H') :
    lineCongruenceSubgroupOf i H ≤ lineCongruenceSubgroupOf i H' :=
  Subgroup.map_mono (Subgroup.comap_mono h)

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, `K_H(I) ≤ K_{H'}(I)`
exactly when `H ≤ H'`: the levels `K_H(I)` determine `H`. -/
theorem lineCongruenceSubgroupOf_le_lineCongruenceSubgroupOf_iff [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) {H H' : Subgroup (R ⧸ I)ˣ} :
    lineCongruenceSubgroupOf i H ≤ lineCongruenceSubgroupOf i H' ↔ H ≤ H' := by
  refine ⟨fun h u hu ↦ ?_, lineCongruenceSubgroupOf_mono i⟩
  obtain ⟨g, rfl⟩ := normalizedDet_surjective i hI u
  obtain ⟨_, hg⟩ := mem_lineCongruenceSubgroupOf_iff.mp
    (h (mem_lineCongruenceSubgroupOf_iff.mpr ⟨g.property, hu⟩))
  exact hg

/-- For `H = ⊤`, `K_H(I)` is the line congruence subgroup. -/
@[simp]
theorem lineCongruenceSubgroupOf_top (i : n) :
    lineCongruenceSubgroupOf i (⊤ : Subgroup (R ⧸ I)ˣ) = lineCongruenceSubgroup i I := by
  rw [lineCongruenceSubgroupOf, Subgroup.comap_top, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

/-- `K_H(I)` contains the center of `GL_n(R)`, the scalar matrices. -/
theorem center_le_lineCongruenceSubgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    Subgroup.center (GL n R) ≤ lineCongruenceSubgroupOf i H := fun g hg ↦
  mem_lineCongruenceSubgroupOf_iff.mpr ⟨center_le_lineCongruenceSubgroup i I hg,
    (normalizedDet_eq_one_of_mem_center ⟨g, _⟩ hg).symm ▸ H.one_mem⟩

/-- Inside the line congruence subgroup, `K_H(I)` is the preimage of `H` under the normalized
determinant. -/
theorem subgroupOf_lineCongruenceSubgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    (lineCongruenceSubgroupOf i H).subgroupOf (lineCongruenceSubgroup i I) =
      H.comap (normalizedDet i I) :=
  Subgroup.comap_map_eq_self_of_injective (lineCongruenceSubgroup i I).subtype_injective _

/-- `K_H(I)` is normal in the line congruence subgroup. -/
instance normal_lineCongruenceSubgroupOf_subgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    ((lineCongruenceSubgroupOf i H).subgroupOf (lineCongruenceSubgroup i I)).Normal :=
  subgroupOf_lineCongruenceSubgroupOf i H ▸ Subgroup.Normal.comap inferInstance _

/-- The kernel of the normalized determinant is `K₁(I) = K_⊥(I)`. -/
theorem LineCongruenceSubgroup.ker_normalizedDet (i : n) :
    (normalizedDet i I).ker =
      (lineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
        (lineCongruenceSubgroup i I) := by
  rw [subgroupOf_lineCongruenceSubgroupOf, MonoidHom.comap_bot]

/-- For `2 × 2` matrices and the index `0`, the normalized determinant is the ratio `g₁₁ / g₀₀` of
the diagonal entries modulo `I`: multiplied by `g₀₀ mod I` it gives `g₁₁ mod I`. -/
theorem LineCongruenceSubgroup.val_normalizedDet_mul_mk_apply_zero_zero
    (g : lineCongruenceSubgroup (0 : Fin 2) I) :
    (normalizedDet 0 I g : R ⧸ I) * Ideal.Quotient.mk I ((g : GL (Fin 2) R) 0 0) =
      Ideal.Quotient.mk I ((g : GL (Fin 2) R) 1 1) := by
  have h10 : (g : GL (Fin 2) R) 1 0 ∈ I :=
    mem_lineCongruenceSubgroup_iff.mp g.property 1 Fin.zero_ne_one.symm
  have hu : ((lineChar 0 I g : (R ⧸ I)ˣ) : R ⧸ I) * ((lineChar 0 I g)⁻¹ : (R ⧸ I)ˣ) = 1 :=
    Units.mul_inv _
  rw [val_lineChar] at hu
  rw [val_normalizedDet, det_fin_two, Fintype.card_fin, Units.val_pow_eq_pow_val]
  simp only [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr h10, mul_zero, sub_zero]
  linear_combination Ideal.Quotient.mk I ((g : GL (Fin 2) R) 1 1) *
    (Ideal.Quotient.mk I ((g : GL (Fin 2) R) 0 0) * ((lineChar 0 I g)⁻¹ : (R ⧸ I)ˣ) + 1) * hu

/-- **The level `Γ_H(I)`.** For `2 × 2` matrices and the index `0`, `K_H(I)` consists of the
invertible matrices whose lower-left entry lies in `I` and whose diagonal ratio `g₁₁ / g₀₀` modulo
`I` lies in `H`. -/
theorem mem_lineCongruenceSubgroupOf_fin_two_iff {H : Subgroup (R ⧸ I)ˣ} {g : GL (Fin 2) R} :
    g ∈ lineCongruenceSubgroupOf (0 : Fin 2) H ↔
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ I ∧
        ∃ u ∈ H, (u : R ⧸ I) * Ideal.Quotient.mk I ((g : Matrix (Fin 2) (Fin 2) R) 0 0) =
          Ideal.Quotient.mk I ((g : Matrix (Fin 2) (Fin 2) R) 1 1) := by
  rw [mem_lineCongruenceSubgroupOf_iff]
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨mem_lineCongruenceSubgroup_iff.mp hg 1 Fin.zero_ne_one.symm, _, h,
      val_normalizedDet_mul_mk_apply_zero_zero ⟨g, hg⟩⟩
  · rintro ⟨h10, u, huH, hu⟩
    have hg : g ∈ lineCongruenceSubgroup (0 : Fin 2) I := mem_lineCongruenceSubgroup_iff.mpr
      fun j hj ↦ by fin_cases j <;> simp_all
    refine ⟨hg, ?_⟩
    have hunit := (lineChar 0 I ⟨g, hg⟩).isUnit
    rw [val_lineChar] at hunit
    convert huH
    exact Units.ext <| hunit.mul_right_cancel <|
      (val_normalizedDet_mul_mk_apply_zero_zero ⟨g, hg⟩).trans hu.symm

/-- **The level `Γ₁(I)`.** For `2 × 2` matrices and the index `0`, `K₁(I)` consists of the
invertible matrices whose lower-left entry lies in `I` and whose diagonal entries are congruent
modulo `I`. -/
theorem mem_lineCongruenceSubgroupOf_bot_fin_two_iff {g : GL (Fin 2) R} :
    g ∈ lineCongruenceSubgroupOf (0 : Fin 2) (⊥ : Subgroup (R ⧸ I)ˣ) ↔
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ I ∧
        (g : Matrix (Fin 2) (Fin 2) R) 0 0 - (g : Matrix (Fin 2) (Fin 2) R) 1 1 ∈ I := by
  rw [mem_lineCongruenceSubgroupOf_fin_two_iff]
  simp [← Ideal.Quotient.eq]

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the normalized
determinant identifies the quotient of the line congruence subgroup by `K₁(I)` with
`(R ⧸ I)ˣ`. -/
noncomputable def LineCongruenceSubgroup.quotientEquiv [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) :
    lineCongruenceSubgroup i I ⧸
        (lineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
          (lineCongruenceSubgroup i I) ≃*
      (R ⧸ I)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_normalizedDet i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (normalizedDet_surjective i hI))

/-- The identification of the quotient sends a class to the normalized determinant of a
representative. -/
@[simp]
theorem LineCongruenceSubgroup.quotientEquiv_mk [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) (g : lineCongruenceSubgroup i I) :
    quotientEquiv i hI (g : lineCongruenceSubgroup i I ⧸
        (lineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
          (lineCongruenceSubgroup i I)) = normalizedDet i I g :=
  (rfl)

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the index of `K₁(I)` in
`K_H(I)` is the order of `H`. For `H` the `p`-primary subgroup of `(R ⧸ I)ˣ` this is the index of
`Γ₁` in `Γ_p`. -/
theorem relIndex_lineCongruenceSubgroupOf_bot [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R)
    (H : Subgroup (R ⧸ I)ˣ) :
    (lineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).relIndex
        (lineCongruenceSubgroupOf i H) = Nat.card H := by
  rw [lineCongruenceSubgroupOf, lineCongruenceSubgroupOf,
    Subgroup.relIndex_map_map_of_injective _ _ (lineCongruenceSubgroup i I).subtype_injective,
    Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective
      (normalizedDet_surjective i hI), Subgroup.relIndex_bot_left]

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the index of `K₁(I)` in
the line congruence subgroup is the order of `(R ⧸ I)ˣ`. -/
theorem relIndex_lineCongruenceSubgroupOf_bot_lineCongruenceSubgroup [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) :
    (lineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).relIndex (lineCongruenceSubgroup i I) =
      Nat.card (R ⧸ I)ˣ := by
  rw [← lineCongruenceSubgroupOf_top, relIndex_lineCongruenceSubgroupOf_bot i hI,
    Subgroup.card_top]

end TauCeti
