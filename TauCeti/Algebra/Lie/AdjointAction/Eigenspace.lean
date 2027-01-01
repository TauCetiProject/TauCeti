/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.LinearAlgebra.Eigenspace.Nonneg
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Eigenspaces of the adjoint action of an element

Let `x` be an element of a Lie algebra `L`. This file collects facts about the eigenspaces of
`ad x`. An isomorphism of Lie algebras carries `x` to an element whose adjoint action is
diagonalizable exactly when that of `x` is. The eigenspaces of eigenvalues `a` and `b` are
orthogonal for the Killing form unless `a + b = 0`, over a ring without zero divisors. So if the
Killing form is nondegenerate and `ad x` is diagonalizable over a linearly ordered ring, an element
orthogonal to every eigenvector of positive eigenvalue is a sum of eigenvectors of nonnegative
eigenvalue.

## Main results

* `LieEquiv.iSup_eigenspace_ad_apply_eq_top_iff`: an isomorphism of Lie algebras preserves
  diagonalizability of `ad x`.
* `LieAlgebra.killingForm_eq_zero_of_mem_eigenspace_ad`: the eigenspaces of `ad x` of eigenvalues
  `a` and `b` with `a + b ≠ 0` are orthogonal for the Killing form.
* `LieAlgebra.mem_nonnegEigenspaces_ad_of_forall_killingForm_eq_zero`: if the Killing form is
  nondegenerate and `ad x` is diagonalizable, the orthogonal of the eigenspaces of positive
  eigenvalue lies in the sum of those of nonnegative eigenvalue.
-/

public section

open LieAlgebra Module

/-- An isomorphism `e` of Lie algebras preserves and reflects the property that `ad x` is
diagonalizable, in the sense that its eigenspaces span. -/
@[simp]
theorem LieEquiv.iSup_eigenspace_ad_apply_eq_top_iff {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') {x : L} :
    ⨆ μ : R, (ad R L' (e x)).eigenspace μ = ⊤ ↔ ⨆ μ : R, (ad R L x).eigenspace μ = ⊤ := by
  simp only [TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv) (f := ad R L x)
    (g := ad R L' (e x)) (fun y ↦ by simp [e.map_lie]), Submodule.comap_equiv_eq_map_symm,
    ← Submodule.map_iSup, Submodule.map_eq_top_iff]

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Over a ring without zero divisors, the eigenspaces of `ad x` of eigenvalues `a` and `b` are
orthogonal for the Killing form unless `a + b = 0`. -/
theorem killingForm_eq_zero_of_mem_eigenspace_ad [NoZeroDivisors R] {x u v : L} {a b : R}
    (hab : a + b ≠ 0) (hu : u ∈ (ad R L x).eigenspace a) (hv : v ∈ (ad R L x).eigenspace b) :
    killingForm R L u v = 0 := by
  rw [ad_eq_toEnd] at hu hv
  exact LinearMap.IsSkewAdjoint.apply_eq_zero_of_mem_genEigenspace
    ((LieModule.traceForm_lieInvariant R L L).isSkewAdjoint_toEnd x) (.of_ne_zero hab) hu hv

/-- Let the Killing form be nondegenerate and `ad x` diagonalizable over a linearly ordered ring. An
element orthogonal to every eigenvector of `ad x` of positive eigenvalue is a sum of eigenvectors of
nonnegative eigenvalue. -/
theorem mem_nonnegEigenspaces_ad_of_forall_killingForm_eq_zero [LinearOrder R]
    [IsStrictOrderedRing R] [IsKilling R L] {x y : L}
    (hx : ⨆ c : R, (ad R L x).eigenspace c = ⊤)
    (hy : ∀ c > 0, ∀ u ∈ (ad R L x).eigenspace c, killingForm R L u y = 0) :
    y ∈ (ad R L x).nonnegEigenspaces := by
  have htop : (ad R L x).nonnegEigenspaces ⊔ ⨆ (c : R) (_ : c < 0), (ad R L x).eigenspace c = ⊤ :=
    eq_top_iff.mpr <| hx.symm.le.trans <| iSup_le fun c ↦ (le_or_gt 0 c).elim
      (fun h ↦ le_sup_of_le_left (End.eigenspace_le_nonnegEigenspaces _ h))
      fun h ↦ le_sup_of_le_right (le_iSup₂_of_le c h le_rfl)
  obtain ⟨q, hq, m, hm, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := y))
  -- The negative part `m` is orthogonal to every eigenvector of `ad x`, so it vanishes.
  suffices hle : ⨆ c : R, (ad R L x).eigenspace c ≤ LinearMap.ker (killingForm R L m) by
    have hm0 : m = 0 := (LinearMap.ker_eq_bot'.mp
      (IsKilling.ker_killingForm_eq_bot R L)) m (LinearMap.ker_eq_top.mp (top_le_iff.mp (hx ▸ hle)))
    rwa [hm0, add_zero]
  refine iSup_le fun c u hu ↦ ?_
  rw [LinearMap.mem_ker, LieModule.traceForm_comm]
  rcases le_or_gt c 0 with hc | hc
  · have hneg : ⨆ (d : R) (_ : d < 0), (ad R L x).eigenspace d ≤
        LinearMap.ker (killingForm R L u) := iSup₂_le fun d hd w hw ↦ LinearMap.mem_ker.mpr
      (killingForm_eq_zero_of_mem_eigenspace_ad (add_neg_of_nonpos_of_neg hc hd).ne hu hw)
    exact LinearMap.mem_ker.mp (hneg hm)
  · have hnonneg : (ad R L x).nonnegEigenspaces ≤ LinearMap.ker (killingForm R L u) :=
      End.nonnegEigenspaces_le_iff.mpr fun d hd w hw ↦ LinearMap.mem_ker.mpr
        (killingForm_eq_zero_of_mem_eigenspace_ad (add_pos_of_pos_of_nonneg hc hd).ne' hu hw)
    have h := hy c hc u hu
    rwa [map_add, LinearMap.mem_ker.mp (hnonneg hq), zero_add] at h

end LieAlgebra
