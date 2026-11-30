/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.RingTheory.VonNeumannRegular

/-!
# Symmetric linear systems over Boolean rings

Over a Boolean ring (`x * x = x`), every finite symmetric matrix equation `A *ᵥ u = A.diag` has a
solution (`Matrix.IsSymm.exists_mulVec_eq_diag`).

The proof reindexes to `Fin k`, observes that the cokernel of `A.mulVecLin` is finitely presented
over a von Neumann regular ring and hence projective, splits the quotient map, and tests linear
functionals vanishing on the range against `A.diag` via `dotProductEquiv` and
`Finset.sum_sum_erase_eq_zero`.
-/

public section

namespace Matrix

/-- **Symmetric linear systems over a Boolean ring.** Over a Boolean ring, any finite symmetric
matrix equation `A *ᵥ u = A.diag` has a solution. -/
theorem IsSymm.exists_mulVec_eq_diag {n S : Type*} [Fintype n] [BooleanRing S]
    {A : Matrix n n S} (hA : A.IsSymm) :
    ∃ u : n → S, A *ᵥ u = A.diag := by
  classical
  let e := Fintype.equivFin n
  let k := Fintype.card n
  let A' : Matrix (Fin k) (Fin k) S := A.reindex e e
  have hA' : A'.IsSymm := hA.submatrix e.symm
  let R := LinearMap.range A'.mulVecLin
  have hR : R.FG := by
    simpa only [R, Submodule.map_top] using Module.Finite.fg_top.map A'.mulVecLin
  have : Module.FinitePresentation S ((Fin k → S) ⧸ R) :=
    Module.finitePresentation_of_surjective R.mkQ (Submodule.mkQ_surjective R)
      (by simpa using hR)
  have : Module.Projective S ((Fin k → S) ⧸ R) :=
    (TauCeti.isVonNeumannRegularRing_iff_finitelyPresented_projective S).mp
      inferInstance _ inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property R.mkQ LinearMap.id
    (Submodule.mkQ_surjective R)
  have hvan (φ : Module.Dual S (Fin k → S)) (hφ : ∀ y ∈ R, φ y = 0) : φ A'.diag = 0 := by
    obtain ⟨z, rfl⟩ := (dotProductEquiv S (Fin k)).surjective φ
    have hmul : z ⬝ᵥ (A' *ᵥ z) = 0 := by
      simpa [dotProductEquiv_apply_apply] using hφ _ (LinearMap.mem_range_self _ z)
    have hdiag : (dotProductEquiv S (Fin k) z) A'.diag = ∑ i, z i * A' i i * z i := by
      rw [dotProductEquiv_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diag_apply, mul_right_comm, BooleanRing.mul_self]
    have hoff : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, z i * A' i j * z j = 0 :=
      Finset.sum_sum_erase_eq_zero Finset.univ fun i _ j _ _ ↦ by
        rw [show z j * A' j i * z i = z i * A' i j * z j by
          rw [hA'.apply j i, mul_right_comm (z j), mul_comm (z j), mul_right_comm (z i)],
          BooleanRing.add_self]
    have hexpand : z ⬝ᵥ (A' *ᵥ z) =
        (∑ i, z i * A' i i * z i) +
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, z i * A' i j * z j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← mul_assoc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ z i * A' i j * z j) (Finset.mem_univ i)]
    calc
      (dotProductEquiv S (Fin k) z) A'.diag
          = ∑ i, z i * A' i i * z i := hdiag
      _ = (∑ i, z i * A' i i * z i) +
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, z i * A' i j * z j := by rw [hoff, add_zero]
      _ = z ⬝ᵥ (A' *ᵥ z) := hexpand.symm
      _ = 0 := hmul
  have hs0 : s (R.mkQ A'.diag) = 0 := by
    ext i
    have hφ : ∀ y ∈ R, ((LinearMap.proj i).comp (s.comp R.mkQ)) y = 0 := fun y hy ↦ by
      simp [(Submodule.Quotient.mk_eq_zero R).mpr hy]
    simpa using hvan ((LinearMap.proj i).comp (s.comp R.mkQ)) hφ
  have hmk : R.mkQ A'.diag = 0 := by
    have h := congrArg R.mkQ hs0
    rwa [← LinearMap.comp_apply, hs, LinearMap.id_apply, map_zero] at h
  obtain ⟨u', hu'⟩ := (Submodule.Quotient.mk_eq_zero R).mp hmk
  refine ⟨u' ∘ e, funext fun j ↦ ?_⟩
  have hj := congrFun hu' (e j)
  simpa [A', mulVec, dotProduct, ← Equiv.sum_comp e.symm] using hj

end Matrix
