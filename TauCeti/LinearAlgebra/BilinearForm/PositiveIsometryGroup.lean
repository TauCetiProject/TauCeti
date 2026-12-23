/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Isometries preserving a positive cone

Let `B` be symmetric and negative semidefinite on the orthogonal complement of a
vector `h` of positive square. Among vectors of nonnegative square, the sign of
the pairing with `h` singles out a half-cone. Testing the image of `h` suffices
to recognize the subgroup preserving this half-cone, even for a degenerate form.
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] {B : LinearMap.BilinForm R M} {h : M} {g : M ≃ₗ[R] M}

/-- A vector of nonnegative square and positive height pairs strictly positively
with every vector of positive square and positive height. -/
theorem apply_pos_of_apply_self_pos (hB : B.IsSymm) (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) {x y : M} (hx : 0 ≤ B x x) (hy : 0 < B y y)
    (hxh : 0 < B x h) (hyh : 0 < B y h) : 0 < B x y := by
  have hneg' := fun d ↦ apply_self_nonpos_of_apply_eq_zero hB hneg hy (d := d)
  refine lt_of_le_of_ne (apply_nonneg_of_apply_self_nonneg hB hh hneg hx hy.le hxh.le hyh.le) ?_
  intro he
  exact hxh.ne' (apply_eq_zero_of_apply_self_eq_zero hB hy.ne' hneg' he.symm
    (le_antisymm (hneg' x he.symm) hx) h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- An isometry and its inverse give the same height to the reference vector. -/
theorem apply_symm_eq_apply_of_mem_isometryGroup (hB : B.IsSymm) (hg : g ∈ B.isometryGroup)
    (h : M) : B (g.symm h) h = B (g h) h := by
  rw [hB.eq, ← mem_isometryGroup_iff.mp hg h (g.symm h), g.apply_symm_apply]

/-- An isometry sending `h` to positive height preserves positive height on all
vectors of nonnegative square. -/
theorem apply_pos_of_mem_isometryGroup (hB : B.IsSymm) (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) (hg : g ∈ B.isometryGroup) (hp : 0 < B (g h) h)
    {x : M} (hx : 0 ≤ B x x) (hxh : 0 < B x h) : 0 < B (g x) h := by
  have hy : 0 < B (g.symm h) (g.symm h) := by
    rwa [← mem_isometryGroup_iff.mp hg, g.apply_symm_apply]
  have hyh : 0 < B (g.symm h) h := by
    rwa [apply_symm_eq_apply_of_mem_isometryGroup hB hg]
  rw [← g.apply_symm_apply h, mem_isometryGroup_iff.mp hg]
  exact apply_pos_of_apply_self_pos hB hh hneg hx hy hxh hyh

/-- The subgroup of isometries preserving the positive half-cone determined by `h`. -/
def positiveIsometryGroup (B : LinearMap.BilinForm R M) (h : M) (hB : B.IsSymm)
    (hh : 0 < B h h) (hneg : ∀ d, B d h = 0 → B d d ≤ 0) : Subgroup (M ≃ₗ[R] M) where
  carrier := {g | g ∈ B.isometryGroup ∧ 0 < B (g h) h}
  one_mem' := ⟨one_mem _, hh⟩
  mul_mem' := by
    rintro g f ⟨hg, hp⟩ ⟨hf, hq⟩
    exact ⟨mul_mem hg hf, apply_pos_of_mem_isometryGroup hB hh hneg hg hp (x := f h)
      (by rw [mem_isometryGroup_iff.mp hf]; exact hh.le) hq⟩
  inv_mem' := by
    rintro g ⟨hg, hp⟩
    exact ⟨inv_mem hg, (apply_symm_eq_apply_of_mem_isometryGroup hB hg h).symm ▸ hp⟩

/-- Membership is determined by preservation of the form and the height of the image of `h`. -/
theorem mem_positiveIsometryGroup_iff (hB : B.IsSymm) (hh : 0 < B h h)
    (hneg : ∀ d, B d h = 0 → B d d ≤ 0) :
    g ∈ B.positiveIsometryGroup h hB hh hneg ↔ g ∈ B.isometryGroup ∧ 0 < B (g h) h := Iff.rfl

end LinearMap.BilinForm
