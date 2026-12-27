/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.GeneralLinear

/-!
# Checks for parabolic subgroups of the L-group

Let `B` be the upper-triangular subgroup of `GLₙ` over an algebraically closed field `k`.

* For `GL₂` with trivial action of `W`, a parabolic subgroup of the L-group is the whole L-group or
  a conjugate of `B(k) × W`.
* For a unitary group in three variables, where `W` acts on `GL₃` through the involution exchanging
  the two simple roots, a parabolic subgroup of the L-group is the whole L-group or a conjugate of
  `B(k) ⋊ W`. The two other standard parabolic subgroups of `GL₃` are not stable.
-/

public section

open CategoryTheory Pointwise SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.GeneralLinear

namespace TauCeti.Langlands.LGroup.ParabolicChecks

universe u v

variable {k : Type u} [Field k] {W : Type v} [Group W]

/-- If the only stable standard parabolic subgroups of `GLₙ₊₁` are the upper-triangular subgroup and
the whole group, then every parabolic subgroup of the L-group is the whole L-group or conjugate to
`B(k) ⋊ W`. -/
theorem eq_top_or_exists_conj_eq {n : ℕ} {σ : W →* Aut (coordinateHopfAlgebra k (n + 1))}
    (hσ : IsStable σ (UpperTriangular.definingHopfIdeal k (n + 1)))
    (h : ∀ J : Finset (Fin n),
      IsStable σ (weightParabolicDefiningHopfIdeal k (standardWeight J)) → J = ∅ ∨ J = Finset.univ)
    {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) P) :
    P = ⊤ ∨ ∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      MulAut.conj (inl g : LGroup σ k) • P = hσ.semidirectSubgroup k := by
  obtain ⟨J, hJ, g, hg⟩ := (existsUnique_conj_inl_smul_eq_standardWeight hσ hP).exists
  rcases h J hJ with rfl | rfl
  · right
    refine ⟨g, hg.trans ?_⟩
    ext x
    simp only [IsStable.mem_semidirectSubgroup,
      weightParabolicDefiningHopfIdeal_standardWeight_empty]
  · left
    have htop : MulAut.conj (inl g : LGroup σ k) • P = ⊤ := by
      rw [hg]
      ext x
      simp only [IsStable.mem_semidirectSubgroup,
        weightParabolicDefiningHopfIdeal_standardWeight_univ, quotientPointsSubgroup_bot,
        Subgroup.mem_top]
    rw [← inv_smul_smul (MulAut.conj (inl g : LGroup σ k)) P, htop, ← map_inv,
      Subgroup.Normal.conj_smul_eq_self]

/-- For `GL₂` with trivial action, a parabolic subgroup of the L-group is the whole L-group or a
conjugate of `B(k) × W`. -/
example {P : Subgroup (LGroup (1 : W →* Aut (coordinateHopfAlgebra k 2)) k)}
    (hP : IsParabolic (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 2)) P) :
    P = ⊤ ∨ ∃ g : WithConv (coordinateHopfAlgebra k 2 →ₐ[k] k),
      MulAut.conj (inl g : LGroup (1 : W →* Aut (coordinateHopfAlgebra k 2)) k) • P =
        (isStable_one (UpperTriangular.definingHopfIdeal k 2)).semidirectSubgroup k :=
  eq_top_or_exists_conj_eq _ (fun J _ ↦
    (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = Finset.univ) J) hP

section Unitary

variable {σ : W →* Aut (coordinateHopfAlgebra k 3)}
  (hσ : ∀ w, σ w = 1 ∨ ∃ t : GL (Fin 3) k, t ∈ upperTriangularGroup (Fin 3) k ∧
    (σ w).asIso = conjCoordinateIso t ≪≫ reverseInverseTransposeCoordinateIso k 2)
  (hne : σ ≠ 1)
include hσ hne

/-- For a unitary group in three variables the upper-triangular subgroup is stable. -/
theorem isStable_upperTriangular : IsStable σ (UpperTriangular.definingHopfIdeal k 3) := by
  rw [← weightParabolicDefiningHopfIdeal_standardWeight_empty,
    isStable_standardWeight_iff_map_revPerm_eq _ hσ hne, Finset.map_empty]

/-- For a unitary group in three variables the maximal parabolic subgroups `P_{α₁}` and `P_{α₂}` of
`GL₃` are not stable. -/
example (i : Fin 2) :
    ¬ IsStable σ (weightParabolicDefiningHopfIdeal k (standardWeight {i})) := by
  rw [isStable_standardWeight_iff_map_revPerm_eq _ hσ hne]
  decide +revert

/-- For a unitary group in three variables, a parabolic subgroup of the L-group is the whole L-group
or a conjugate of `B(k) ⋊ W`. -/
example {P : Subgroup (LGroup σ k)}
    (hP : IsParabolic (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k 3)) P) :
    P = ⊤ ∨ ∃ g : WithConv (coordinateHopfAlgebra k 3 →ₐ[k] k),
      MulAut.conj (inl g : LGroup σ k) • P =
        (isStable_upperTriangular hσ hne).semidirectSubgroup k :=
  eq_top_or_exists_conj_eq _ (fun J hJ ↦
    (by decide : ∀ J : Finset (Fin 2), J.map Fin.revPerm.toEmbedding = J → J = ∅ ∨ J = Finset.univ)
      J ((isStable_standardWeight_iff_map_revPerm_eq J hσ hne).mp hJ)) hP

end Unitary

end TauCeti.Langlands.LGroup.ParabolicChecks
