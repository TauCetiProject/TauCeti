/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Topology.Covering.BalancedProduct.RightTranslation

import TauCeti.Geometry.Lie.Subgroup.Conjugate

/-!
# The points of `G ×_K Z` of orbit type `(K)`

Let `K` be a compact subgroup of a finite-dimensional real Lie group `G`, acting on a set `Z`. The
stabilizer of a class `[g, z]` of the balanced product `G ×_K Z` is `g K_z g⁻¹`
(`TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation`), a conjugate of a subgroup of `K`.
This file shows that it is conjugate to `K` itself exactly when `z` is fixed by `K`
(`TauCeti.BalancedProduct.exists_stabilizer_smul_eq_iff`): the points of `G ×_K Z` of orbit type
`(K)` are the classes `[g, z]` with `z ∈ Z^K`, the subbundle `G ×_K Z^K`. If `g K_z g⁻¹` is
conjugate to `K`, then `K` contains a conjugate of itself, namely `K_z`, and a compact subgroup of
a Lie group equals each of its conjugates that it contains
(`TauCeti.Lie.map_conj_eq_of_le_map_conj`).

Compactness is needed. In the group of affine maps `x ↦ a x + b` of the line, let `K` be the
translations by integers, acting on `Z = ℤ ⧸ 2ℤ` through the parity of the translation. Then
`K_z` is the group of translations by even integers for every `z`, and conjugating it by the
dilation `x ↦ x / 2` gives `K`, so every class `[g, z]` is of orbit type `(K)`, although `K` fixes
no point of `Z`.

## Main results

* `TauCeti.BalancedProduct.exists_stabilizer_smul_eq_iff`: for compact `K`, the points of
  `G ×_K Z` whose stabilizer is conjugate to `K` are the classes `[g, z]` with `z` fixed by `K`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Section II.2 (twisted products `G ×_K A` and their isotropy groups).
-/

public section

open MulAction
open scoped ContDiff

namespace TauCeti.BalancedProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} {Z : Type*} [MulAction K Z]

include I in
/-- **The points of orbit type `(K)` of `G ×_K Z`.** Let `K` be a compact subgroup of a
finite-dimensional real Lie group `G`, acting on `Z`. A point of `G ×_K Z` has a stabilizer
conjugate to `K` exactly when it is a class `[g, z]` with `z` fixed by `K`. -/
theorem exists_stabilizer_smul_eq_iff (hK : IsCompact (K : Set G))
    (y : BalancedProduct K K.RightTranslation Z) :
    (∃ h : G, stabilizer G (h • y) = K) ↔
      ∃ (g : G) (z : Z), z ∈ fixedPoints K Z ∧ y = mk K (K.toRightTranslation g) z := by
  constructor
  · rintro ⟨h, hh⟩
    induction y using induction_on_toRightTranslation with
    | h g z =>
      rw [smul_mk_toRightTranslation, stabilizer_mk_toRightTranslation] at hh
      -- `K = (h g) K_z (h g)⁻¹` lies in its own conjugate `(h g) K (h g)⁻¹`, so the two agree,
      -- and then `K_z = K`.
      have heq := Lie.map_conj_eq_of_le_map_conj (I := I) hK (h * g)
        (hh.symm.le.trans (Subgroup.map_mono (Subgroup.map_subtype_le _)))
      have hz : (stabilizer K z).map K.subtype = K :=
        Subgroup.map_injective (MulAut.conj (h * g)).injective (hh.trans heq.symm)
      refine ⟨g, z, fun k ↦ ?_, rfl⟩
      exact mem_stabilizer_iff.mp
        ((Subgroup.mem_map_iff_mem K.subtype_injective).mp (hz.ge k.property))
  · -- `K_z = K` for `z` fixed, so `[1, z]` has stabilizer `K`.
    rintro ⟨g, z, hz, rfl⟩
    have hKz : stabilizer K z = ⊤ := (Subgroup.eq_top_iff' _).2 fun k ↦ mem_stabilizer_iff.2 (hz k)
    refine ⟨g⁻¹, ?_⟩
    simp only [smul_mk_toRightTranslation, inv_mul_cancel, stabilizer_mk_toRightTranslation, hKz,
      Subgroup.map_top, Subgroup.range_subtype, map_one, MulAut.one_def,
      MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_refl, Subgroup.map_id]

end TauCeti.BalancedProduct
