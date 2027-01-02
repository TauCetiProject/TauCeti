/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Normalizer
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Checks for parabolic subgroups of the L-group

Let `B` be the upper-triangular subgroup of `GLₙ` over an algebraically closed field `k`.

* For `GL₂` with trivial action of `W`, a parabolic subgroup of the L-group is the whole L-group or
  a conjugate of `B(k) × W`.
* For a unitary group in three variables, where `W` acts on `GL₃` through the involution exchanging
  the two simple roots, a parabolic subgroup of the L-group is the whole L-group or a conjugate of
  `B(k) ⋊ W`. The two other standard parabolic subgroups of `GL₃` are not stable, and the
  normalizers of their groups of points in the L-group are not parabolic.
-/

public section

open CategoryTheory Pointwise SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.GeneralLinear

namespace TauCeti.Langlands.LGroup.ParabolicChecks

universe u v

variable {k : Type u} [Field k] {W : Type v} [Group W]

/-- If the only stable standard parabolic subgroups of `GLₙ₊₁` are the upper-triangular subgroup and
the whole group, then every parabolic subgroup of the L-group is the whole L-group or conjugate to
`B(k) ⋊ W`. -/
private theorem eq_top_or_exists_conj_eq {n : ℕ} {σ : W →* Aut (coordinateHopfAlgebra k (n + 1))}
    (hσ : (UpperTriangular.definingHopfIdeal k (n + 1)).IsStable σ)
    (h : ∀ J : Finset (Fin n),
      (weightParabolicDefiningHopfIdeal k (standardWeight J)).IsStable σ → J = ∅ ∨ J = Finset.univ)
    {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P) :
    P = ⊤ ∨ ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      MulAut.conj (inl g : LGroup σ k) • P = hσ.semidirectSubgroup k := by
  obtain ⟨J, hJ, g, hg⟩ := (existsUnique_conj_inl_smul_eq_standardWeight hσ hP).exists
  rcases h J hJ with rfl | rfl
  · right
    refine ⟨g, hg.trans ?_⟩
    ext x
    simp only [HopfIdeal.IsStable.mem_semidirectSubgroup,
      weightParabolicDefiningHopfIdeal_standardWeight_empty]
  · left
    have htop : MulAut.conj (inl g : LGroup σ k) • P = ⊤ := by
      rw [hg]
      ext x
      simp only [HopfIdeal.IsStable.mem_semidirectSubgroup,
        weightParabolicDefiningHopfIdeal_standardWeight_univ, quotientPointsSubgroup_bot,
        Subgroup.mem_top]
    rw [← inv_smul_smul (MulAut.conj (inl g : LGroup σ k)) P, htop, ← map_inv,
      Subgroup.Normal.conj_smul_eq_self]

/-- For `GL₂` with trivial action, a parabolic subgroup of the L-group is the whole L-group or a
conjugate of `B(k) × W`. -/
theorem eq_top_or_exists_conj_eq_of_trivial
    {P : Subgroup (LGroup (1 : W →* Aut (coordinateHopfAlgebra k 2)) k)}
    (hP : IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 2)) P) :
    P = ⊤ ∨ ∃ g : WithConv (coordinateHopfAlgebra k 2 →ₐ[k] k),
      MulAut.conj (inl g : LGroup (1 : W →* Aut (coordinateHopfAlgebra k 2)) k) • P =
        (HopfIdeal.isStable_one (UpperTriangular.definingHopfIdeal k 2)).semidirectSubgroup k :=
  eq_top_or_exists_conj_eq _ (fun J _ ↦
    (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = Finset.univ) J) hP

section Unitary

variable {σ : W →* Aut (coordinateHopfAlgebra k 3)}
  (hσ : ∀ w, σ w = 1 ∨ ∃ t : GL (Fin 3) k, t ∈ upperTriangularGroup (Fin 3) k ∧
    (σ w).asIso = conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k 2)
  (hne : σ ≠ 1)
include hσ hne

/-- For a unitary group in three variables the maximal parabolic subgroups `P_{α₁}` and `P_{α₂}` of
`GL₃` are not stable. -/
example (i : Fin 2) :
    ¬ (weightParabolicDefiningHopfIdeal k (standardWeight {i})).IsStable σ := by
  rw [isStable_standardWeight_iff_map_revPerm_eq _ hσ hne]
  decide +revert

/-- For a unitary group in three variables, the normalizers in the L-group of the points of the
maximal parabolic subgroups `P_{α₁}` and `P_{α₂}` of `GL₃` are not parabolic. -/
example [IsAlgClosed k] (i : Fin 2) :
    ¬ IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 3))
      (Subgroup.normalizer (((quotientPointsSubgroup (coordinateHopfAlgebra k 3)
        (weightParabolicDefiningHopfIdeal k (standardWeight {i})) (CommAlgCat.of k k)).map inl :
          Subgroup (LGroup σ k)) : Set (LGroup σ k))) := by
  refine (not_congr (isParabolic_normalizer_iff_isStable
    (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k 3)
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp)
    (isStable_upperTriangular_of_unitary hσ)
    (isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _)
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k _))).mpr ?_
  rw [isStable_standardWeight_iff_map_revPerm_eq _ hσ hne]
  decide +revert

/-- For a unitary group in three variables, a parabolic subgroup of the L-group is the whole L-group
or a conjugate of `B(k) ⋊ W`. -/
theorem eq_top_or_exists_conj_eq_of_unitary {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 3)) P) :
    P = ⊤ ∨ ∃ g : WithConv (coordinateHopfAlgebra k 3 →ₐ[k] k),
      MulAut.conj (inl g : LGroup σ k) • P =
        (isStable_upperTriangular_of_unitary hσ).semidirectSubgroup k :=
  eq_top_or_exists_conj_eq _ (fun J hJ ↦
    (by decide : ∀ J : Finset (Fin 2), J.map Fin.revPerm.toEmbedding = J → J = ∅ ∨ J = Finset.univ)
      J ((isStable_standardWeight_iff_map_revPerm_eq J hσ hne).mp hJ)) hP

end Unitary

/-- The group generated by the automorphism `θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹` of `GL₃` does not act trivially,
since `θ` exchanges `P_{α₁}` and `P_{α₂}`. -/
example : (Subgroup.zpowers
    (.of (reverseInverseTransposeCoordinateIso k 2) : Aut (coordinateHopfAlgebra k 3))).subtype ≠
      1 := by
  intro h
  have hθ : (.of (reverseInverseTransposeCoordinateIso k 2) :
      Aut (coordinateHopfAlgebra k 3)) = 1 := DFunLike.congr_fun h ⟨_, Subgroup.mem_zpowers _⟩
  have h1 := reverseInverseTransposeCoordinateIso_smul_standardWeight k (n := 2) {0}
  rw [hθ, one_smul] at h1
  exact absurd ((standardWeightParabolicOrderEmbedding k).injective (by simpa using h1))
    (by decide : ({0} : Finset (Fin 2)) ≠ Finset.map Fin.revPerm.toEmbedding {0})

/-- The pointwise assumption on the action for a unitary group in three variables is satisfied by
the action of the group generated by the automorphism `θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹` of `GL₃`. By the
preceding example this action is not trivial, so it satisfies both assumptions. -/
example (w : Subgroup.zpowers
      (.of (reverseInverseTransposeCoordinateIso k 2) : Aut (coordinateHopfAlgebra k 3))) :
    (Subgroup.zpowers _).subtype w = 1 ∨
      ∃ t : GL (Fin 3) k, t ∈ upperTriangularGroup (Fin 3) k ∧
        ((Subgroup.zpowers _).subtype w).asIso =
          conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k 2 := by
  have hθ := (pow_two _).trans (reverseInverseTransposeCoordinateIso_mul_self k 2)
  rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one hθ).mp w.property with h | h
  · exact .inl h
  · refine .inr ⟨1, one_mem _, ?_⟩
    rw [Subgroup.subtype_apply, h, conjCoordinateIso_eq_innerConjugationIso]
    ext x
    simp

end TauCeti.Langlands.LGroup.ParabolicChecks
