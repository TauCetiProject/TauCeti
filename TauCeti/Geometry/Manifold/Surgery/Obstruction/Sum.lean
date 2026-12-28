/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Surgery.Obstruction.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Orthogonal sums of surgery forms

To use the sum relation in either direction, one needs to realize products and orthogonal
summands as forms on coordinate lattices. We give the isometries explicitly up to the
choice of bases. The summands must be complementary over the integers, so that restriction
preserves unimodularity.
-/

public section

namespace TauCeti.EvenWallForm

variable {q : ℕ} (F G : EvenWallForm q)

/-- Unimodularity makes the intersection pairing perfect over the integers. -/
instance : F.pairing.IsPerfPair := .of_bijective _ F.unimodular

/-- Orthogonality for the signed intersection pairing is symmetric. -/
theorem isRefl_pairing : F.pairing.IsRefl := by
  intro x y h
  rw [F.pairing_symmetry y x, h, mul_zero]

/-- In odd middle dimension the integral pairing is alternating. -/
theorem isAlt_pairing (hq : Odd q) : F.pairing.IsAlt := by
  intro x
  have h := F.pairing_symmetry x x
  rw [hq.neg_one_pow] at h
  omega

/-- The refinement of a sum has the reduced integral pairing as cross term. -/
theorem quadratic_add (x y : WallLattice F.rank) :
    F.quadratic (x + y) = F.quadratic x + F.quadratic y + F.pairing x y := by
  rw [QuadraticMap.map_add F.quadratic, F.polar_eq]

/-- Every nonsingular surgery form on a finite free integral module has a representative
in coordinates, with both the pairing and the refinement transported along the same basis. -/
theorem exists_equiv {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) [B.IsPerfPair] (Q : QuadraticMap ℤ M (WallQuadraticValue q))
    (hs : ∀ x y, B x y = (-1 : ℤ) ^ q * B y x)
    (hp : ∀ x y, QuadraticMap.polar Q x y = (B x y : WallQuadraticValue q))
 :
    ∃ (K : EvenWallForm q) (e : WallLattice K.rank ≃ₗ[ℤ] M),
      (∀ x y, K.pairing x y = B (e x) (e y)) ∧ (∀ x, K.quadratic x = Q (e x)) := by
  let e := (Module.finBasis ℤ M).equivFun.symm
  refine ⟨⟨_, B.compl₁₂ e e, Q.comp e.toLinearMap, fun x y ↦ hs (e x) (e y), ?_,
    LinearMap.IsPerfPair.bijective_left _⟩, e, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  intro x y
  simpa [QuadraticMap.polar] using hp (e x) (e y)

/-- Any two forms have a representative of their orthogonal sum. -/
theorem exists_sumIsometry : ∃ K, Nonempty (F.SumIsometry G K) := by
  obtain ⟨K, e, he, he'⟩ := exists_equiv (q := q) (F.pairing.prod G.pairing)
    (F.quadratic.prod G.quadratic)
    (fun x y ↦ by
      simp only [LinearMap.BilinForm.prod_apply, mul_add]
      rw [F.pairing_symmetry x.1 y.1, G.pairing_symmetry x.2 y.2])
    (fun x y ↦ by simp [F.polar_eq, G.polar_eq])
  exact ⟨K, ⟨⟨e.symm, fun x y ↦ by simp [he], fun x ↦ by simp [he']⟩⟩⟩

private theorem exists_restriction (S : Submodule ℤ (WallLattice F.rank))
    (hc : IsCompl S (F.pairing.orthogonal S)) :
    ∃ (K : EvenWallForm q) (e : WallLattice K.rank ≃ₗ[ℤ] S),
      (∀ x y, K.pairing x y = F.pairing (e x) (e y)) ∧
      (∀ x, K.quadratic x = F.quadratic (e x)) := by
  have := F.pairing.isPerfPair_restrict_of_isCompl_orthogonal S hc
  exact exists_equiv (F.pairing.restrict S) (F.quadratic.comp S.subtype)
    (fun x y ↦ F.pairing_symmetry x y) (fun x y ↦ F.polar_eq x y)

/-- Splitting off a direct orthogonal summand gives an integral sum isometry, with the
identification of the first form with the prescribed summand. -/
theorem exists_sumIsometry_of_isCompl (S : Submodule ℤ (WallLattice F.rank))
    (hc : IsCompl S (F.pairing.orthogonal S)) :
    ∃ (H K : EvenWallForm q) (e : WallLattice H.rank ≃ₗ[ℤ] S),
      (∀ x y, H.pairing x y = F.pairing (e x) (e y)) ∧
      (∀ x, H.quadratic x = F.quadratic (e x)) ∧ Nonempty (H.SumIsometry K F) := by
  let T := F.pairing.orthogonal S
  have hc' : IsCompl T (F.pairing.orthogonal T) := by
    rw [F.pairing.orthogonal_orthogonal_of_sup_eq_top F.isRefl_pairing
      (LinearMap.IsPerfPair.separatingRight inferInstance) S hc.sup_eq_top]
    exact hc.symm
  obtain ⟨H, e, he, he'⟩ := F.exists_restriction S hc
  obtain ⟨K, d, hd, hd'⟩ := F.exists_restriction T hc'
  have h (s : S) (t : T) : F.pairing s t = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp t.property s s.property
  have h' (t : T) (s : S) : F.pairing t s = 0 := F.isRefl_pairing.eq_zero (h s t)
  refine ⟨H, K, e, he, he', ⟨⟨(e.prodCongr d).trans (S.prodEquivOfIsCompl T hc), ?_, ?_⟩⟩⟩
  · intro x y
    simp [he, hd, h, h']
  · intro x
    simp [F.quadratic_add, he', hd', h]

/-- The rank of an orthogonal sum is the sum of the ranks. -/
theorem SumIsometry.rank_eq {F G K : EvenWallForm q} (e : F.SumIsometry G K) :
    K.rank = F.rank + G.rank := by
  simpa [WallLattice, Module.finrank_prod] using e.toLinearEquiv.finrank_eq.symm

/-- A form on the zero lattice has trivial class. -/
theorem of_eq_zero_of_rank_eq_zero (h : F.rank = 0) : EvenWallGroup.of F = 0 := by
  have : Subsingleton (WallLattice F.rank) := by rw [h]; infer_instance
  let : Unique (WallLattice F.rank) := uniqueOfSubsingleton 0
  have e : F.SumIsometry F F :=
    ⟨LinearEquiv.prodUnique, fun x y ↦ by simp [Subsingleton.elim x.2 0],
      fun x ↦ by simp [Subsingleton.elim x.2 0]⟩
  exact (add_left_cancel (by rw [add_zero, ← EvenWallGroup.of_eq_add_of_sumIsometry e] :
    EvenWallGroup.of F + EvenWallGroup.of F = EvenWallGroup.of F + 0))

end TauCeti.EvenWallForm
