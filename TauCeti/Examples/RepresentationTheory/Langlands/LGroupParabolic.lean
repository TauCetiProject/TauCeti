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

/-!
# Checks for parabolic subgroups of the L-group

Let `B` be the upper triangular subgroup of `GLₙ` over an algebraically closed field `k`.

* If `W` acts trivially on `GL₂`, then up to conjugation the parabolic subgroups of `GL₂(k) × W` are
  `B(k) × W` and the whole group.
* If `W` acts on `GL₃` as for a quasi-split unitary group in three variables, then up to conjugation
  the parabolic subgroups of `GL₃(k) ⋊ W` are `B(k) ⋊ W` and the whole group. The two maximal
  standard parabolic subgroups of `GL₃` are exchanged by the action. The normalizer in the L-group
  of the points of one of them does not project onto `W`, so it is not parabolic.
-/

public section

open CategoryTheory

namespace TauCeti.Langlands.LGroup.ParabolicChecks

open SemidirectProduct WithConv TauCeti.CommHopfAlgCat TauCeti.GeneralLinear
open scoped Pointwise

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {W : Type*} [Group W]

/-- If the only stable subsets of the simple roots are `∅` and the full set, then up to conjugation
the parabolic subgroups of the L-group are `B(k) ⋊ W` and the whole group. -/
theorem isParabolic_iff_of_forall_eq {n : ℕ}
    {σ : W →* Aut (coordinateHopfAlgebra k (n + 1))}
    (hσ : ∀ w, σ w • UpperTriangular.definingHopfIdeal k (n + 1) =
      UpperTriangular.definingHopfIdeal k (n + 1))
    (hJ : ∀ J : Finset (Fin n), (∀ w, σ w • weightParabolicDefiningHopfIdeal k (standardWeight J) =
      weightParabolicDefiningHopfIdeal k (standardWeight J)) → J = ∅ ∨ J = Finset.univ)
    {P : Subgroup (LGroup σ k)} :
    IsParabolic P ↔ (∃ g : WithConv (coordinateHopfAlgebra k (n + 1) →ₐ[k] k),
      MulAut.conj (inl g : LGroup σ k) • P = semidirectSubgroup hσ k) ∨ P = ⊤ := by
  have h0 := weightParabolicDefiningHopfIdeal_standardWeight_empty k (n := n)
  have h1 := weightParabolicDefiningHopfIdeal_standardWeight_univ k (n := n)
  rw [isParabolic_iff_exists_standardWeight hσ]
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJσ, g, hg⟩
    rcases hJ J hJσ with rfl | rfl
    · simp only [h0] at hg
      exact .inl ⟨g, hg⟩
    · simp only [h1, semidirectSubgroup_bot] at hg
      exact .inr (top_unique fun x _ ↦ (Subgroup.smul_mem_pointwise_smul_iff
        (a := MulAut.conj (inl g : LGroup σ k))).mp (hg ▸ Subgroup.mem_top _))
  · rintro (⟨g, hg⟩ | rfl)
    · exact ⟨∅, by simpa only [h0] using hσ, g, by simpa only [h0] using hg⟩
    · refine ⟨Finset.univ, fun w ↦ by rw [h1, HopfIdeal.aut_smul_bot], 1, ?_⟩
      simp only [h1, semidirectSubgroup_bot, map_one, one_smul]

/-- For `GL₂` with trivial action, the parabolic subgroups of `GL₂(k) × W` are the conjugates of
`B(k) × W` and the whole group. -/
example {P : Subgroup (LGroup (1 : W →* Aut (coordinateHopfAlgebra k 2)) k)} :
    IsParabolic P ↔ (∃ g : WithConv (coordinateHopfAlgebra k 2 →ₐ[k] k),
      MulAut.conj (inl g : LGroup (1 : W →* Aut (coordinateHopfAlgebra k 2)) k) • P =
        semidirectSubgroup (I := UpperTriangular.definingHopfIdeal k 2)
          (fun _ ↦ one_smul (Aut (coordinateHopfAlgebra k 2)) _) k) ∨ P = ⊤ :=
  isParabolic_iff_of_forall_eq _ fun J _ ↦
    (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = Finset.univ) J

section Unitary

variable {σ : W →* Aut (coordinateHopfAlgebra k 3)}
  (hσ : ∀ w, ∃ t ∈ quotientPointsSubgroup (coordinateHopfAlgebra k 3)
      (UpperTriangular.definingHopfIdeal k 3) (CommAlgCat.of k k),
    σ w = (coordinateHopfAlgebra k 3).innerAut t ∨
      σ w = (coordinateHopfAlgebra k 3).innerAut t * .of (reverseInverseTransposeCoordinateIso k 2))
  (hθ : ∃ w, ∃ t ∈ quotientPointsSubgroup (coordinateHopfAlgebra k 3)
      (UpperTriangular.definingHopfIdeal k 3) (CommAlgCat.of k k),
    σ w = (coordinateHopfAlgebra k 3).innerAut t * .of (reverseInverseTransposeCoordinateIso k 2))

include hθ in
/-- For a quasi-split unitary group in three variables, the parabolic subgroups of the L-group
`GL₃(k) ⋊ W` are the conjugates of `B(k) ⋊ W` and the whole group. -/
example {P : Subgroup (LGroup σ k)} :
    IsParabolic P ↔ (∃ g : WithConv (coordinateHopfAlgebra k 3 →ₐ[k] k),
      MulAut.conj (inl g : LGroup σ k) • P =
        semidirectSubgroup (smul_upperTriangular_definingHopfIdeal_eq hσ) k) ∨ P = ⊤ :=
  isParabolic_iff_of_forall_eq _ fun J hJ ↦
    (by decide : ∀ J : Finset (Fin 2), J.map Fin.revPerm.toEmbedding = J →
      J = ∅ ∨ J = Finset.univ) J ((forall_smul_standardWeight_eq_iff_map_revPerm_eq hσ hθ).mp hJ)

include hσ hθ in
/-- For a quasi-split unitary group in three variables, the normalizer in the L-group of the points
of the maximal parabolic subgroup `P_{α₁}` of `GL₃` is not parabolic. -/
example : ¬ IsParabolic (Subgroup.normalizer (((quotientPointsSubgroup (coordinateHopfAlgebra k 3)
    (weightParabolicDefiningHopfIdeal k (standardWeight ({0} : Finset (Fin 2))))
    (CommAlgCat.of k k)).map (inl : _ →* LGroup σ k) : Subgroup (LGroup σ k)) :
      Set (LGroup σ k))) := by
  rw [isParabolic_normalizer_iff_forall_smul_eq
    (UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k 3)
    (fun g ↦ (UpperTriangular.conjugate_eq_self_iff _ le_rfl g).mp)
    (smul_upperTriangular_definingHopfIdeal_eq hσ)
    (isParabolicOverAlgClosed_weightParabolicDefiningHopfIdeal k _)
    (weightParabolicDefiningHopfIdeal_standardWeight_le_upperTriangular k _),
    forall_smul_standardWeight_eq_iff_map_revPerm_eq hσ hθ]
  decide

end Unitary

/-- The assumptions on the action for a unitary group are satisfied by the action of the group
generated by the automorphism `θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹` of `GL₃`. -/
example : ∃ σ : Subgroup.zpowers
      (.of (reverseInverseTransposeCoordinateIso k 2) : Aut (coordinateHopfAlgebra k 3)) →*
        Aut (coordinateHopfAlgebra k 3),
    (∀ w, ∃ t ∈ quotientPointsSubgroup (coordinateHopfAlgebra k 3)
        (UpperTriangular.definingHopfIdeal k 3) (CommAlgCat.of k k),
      σ w = (coordinateHopfAlgebra k 3).innerAut t ∨ σ w =
        (coordinateHopfAlgebra k 3).innerAut t * .of (reverseInverseTransposeCoordinateIso k 2)) ∧
    ∃ w, ∃ t ∈ quotientPointsSubgroup (coordinateHopfAlgebra k 3)
        (UpperTriangular.definingHopfIdeal k 3) (CommAlgCat.of k k),
      σ w = (coordinateHopfAlgebra k 3).innerAut t *
        .of (reverseInverseTransposeCoordinateIso k 2) := by
  set θ : Aut (coordinateHopfAlgebra k 3) := .of (reverseInverseTransposeCoordinateIso k 2)
  have hθ : θ ^ (2 : ℤ) = 1 :=
    (zpow_two θ).trans (reverseInverseTransposeCoordinateIso_mul_self k 2)
  refine ⟨(Subgroup.zpowers θ).subtype, ?_, ⟨θ, Subgroup.mem_zpowers θ⟩, 1, one_mem _, by simp⟩
  rintro ⟨_, m, rfl⟩
  refine ⟨1, one_mem _, ?_⟩
  rcases Int.even_or_odd' m with ⟨m, rfl | rfl⟩
  · exact .inl (by simp [zpow_mul, hθ])
  · exact .inr (by simp [zpow_add, zpow_mul, hθ])

end TauCeti.Langlands.LGroup.ParabolicChecks
