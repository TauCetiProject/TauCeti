/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Surgery.Obstruction.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.QuadraticForm.Basic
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

open TauCeti

variable {q : ℕ}

/-- Every nonsingular surgery form on a finitely generated integral module has a representative
in coordinates, with both the pairing and the refinement transported along the same basis. -/
theorem LinearMap.BilinForm.exists_evenWallForm_equiv {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) [B.IsPerfPair] (Q : QuadraticMap ℤ M (WallQuadraticValue q))
    (hs : ∀ x y, B x y = (-1 : ℤ) ^ q * B y x)
    (hp : ∀ x y, QuadraticMap.polar Q x y = (B x y : WallQuadraticValue q)) :
    ∃ (K : EvenWallForm q) (e : WallLattice K.rank ≃ₗ[ℤ] M),
      (∀ x y, K.pairing x y = B (e x) (e y)) ∧ (∀ x, K.quadratic x = Q (e x)) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair B
  let e := (Module.finBasis ℤ M).equivFun.symm
  refine ⟨⟨_, B.compl₁₂ e e, Q.comp e.toLinearMap, fun x y ↦ hs (e x) (e y), ?_,
    LinearMap.IsPerfPair.bijective_left _⟩, e, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  intro x y
  simpa [QuadraticMap.polar] using hp (e x) (e y)

namespace TauCeti.EvenWallForm

variable (F G : EvenWallForm q)

/-- Any two forms have a representative of their orthogonal sum. -/
theorem exists_sumIsometry : ∃ K, Nonempty (F.SumIsometry G K) := by
  obtain ⟨K, e, he, he'⟩ :=
    (F.pairing.prod G.pairing).exists_evenWallForm_equiv (q := q)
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
  exact (F.pairing.restrict S).exists_evenWallForm_equiv (F.quadratic.comp S.subtype)
    (fun x y ↦ F.pairing_symmetry x y) (fun x y ↦ F.polar_eq x y)

/-- Splitting off a direct orthogonal summand gives an integral sum isometry, with the
identification of the first form with the prescribed summand. -/
theorem exists_sumIsometry_of_isCompl (S : Submodule ℤ (WallLattice F.rank))
    (hc : IsCompl S (F.pairing.orthogonal S)) :
    ∃ (H K : EvenWallForm q) (e : WallLattice H.rank ≃ₗ[ℤ] S),
      (∀ x y, H.pairing x y = F.pairing (e x) (e y)) ∧
      (∀ x, H.quadratic x = F.quadratic (e x)) ∧
      ∃ s : H.SumIsometry K F, ∀ x, s.toLinearEquiv (x, 0) = ↑(e x) := by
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
  refine ⟨H, K, e, he, he', ⟨(e.prodCongr d).trans (S.prodEquivOfIsCompl T hc), ?_, ?_⟩, ?_⟩
  · intro x y
    simp [he, hd, h, h']
  · intro x
    simp [F.quadratic_add, he', hd', h]
  · intro x
    simp

/-- An integral hyperbolic pair splits off a hyperbolic plane whose coordinate vectors
map to the prescribed pair under the sum isometry. -/
theorem exists_sumIsometry_of_hyperbolicPair {u v : WallLattice F.rank}
    (huv : F.pairing u v = 1) (hu : F.quadratic u = 0) (hv : F.quadratic v = 0) :
    ∃ (H K : EvenWallForm q) (s : H.SumIsometry K F) (d : WallLattice 2 ≃ₗ[ℤ] WallLattice H.rank),
      (∀ x y, H.pairing (d x) (d y) = x 0 * y 1 + (-1 : ℤ) ^ q * x 1 * y 0) ∧
      (∀ x, H.quadratic (d x) = ((x 0 * x 1 : ℤ) : WallQuadraticValue q)) ∧
      ∀ x, s.toLinearEquiv (d x, 0) = x 0 • u + x 1 • v := by
  have huu := F.pairing_self_eq_zero_of_quadratic_eq_zero hu
  have hvv := F.pairing_self_eq_zero_of_quadratic_eq_zero hv
  have hvu : F.pairing v u = (-1 : ℤ) ^ q := by rw [F.pairing_symmetry, huv, mul_one]
  let A := !![(0 : ℤ), 1; (-1) ^ q, 0]
  have hA : ∀ i j, F.pairing (![u, v] i) (![u, v] j) = 1 * A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, huu, hvv, huv, hvu]
  have hd : IsUnit A.det := by
    simpa [A, Matrix.det_fin_two] using (isUnit_neg_one.pow q : IsUnit ((-1 : ℤ) ^ q))
  have li := LinearMap.BilinForm.linearIndependent_of_isUnit_det (one_mem _) hA hd
  let S := Submodule.span ℤ (Set.range ![u, v])
  have hc : IsCompl S (F.pairing.orthogonal S) :=
    (LinearMap.BilinForm.isModular_restrict_span_range (one_mem _) hA hd).isCompl_orthogonal
      (one_mem _) (fun _ _ ↦ one_dvd _)
  obtain ⟨H, K, e, he, he', s, hs⟩ := F.exists_sumIsometry_of_isCompl S hc
  let b := (Module.Basis.span li).equivFun.symm
  have hb (x : WallLattice 2) : (b x : WallLattice F.rank) = x 0 • u + x 1 • v := by
    simp [b, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, Module.Basis.span_apply]
  refine ⟨H, K, s, b.trans e.symm, ?_, ?_, ?_⟩
  · intro x y
    simp only [LinearEquiv.trans_apply, he, LinearEquiv.apply_symm_apply, hb, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huu, hvv, huv, hvu]
    ring
  · intro x
    simp only [LinearEquiv.trans_apply, he', LinearEquiv.apply_symm_apply, hb,
      QuadraticMap.apply_smul_add_smul, hu, hv, F.polar_eq, huv]
    simp [zsmul_eq_mul]
  · intro x
    simp [hs, hb]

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
