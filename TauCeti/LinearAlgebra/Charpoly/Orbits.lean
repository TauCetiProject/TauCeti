/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.CyclicBlock
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.LinearAlgebra.Charpoly.Semiconj
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Characteristic polynomials from first returns on cycles

Consider a linear operator on a finite product of modules whose coordinates are grouped
into cycles. Each output coordinate depends only on its predecessor in its cycle. The
characteristic polynomial is the product over cycles of the characteristic polynomial of
the first return on one coordinate, evaluated at `X` to the length of the cycle.

This is the form of the cyclic block determinant needed for induction of representations,
where the cycles are the orbits on the coset space. The first return can be read off
directly from a power of the operator without computing the individual transition maps.
-/

public section

open Module Polynomial

namespace LinearMap

variable {R : Type*} [CommRing R]

/-- An operator on a cycle of copies of a finite free module, with each output depending
only on the preceding input, has characteristic polynomial `P(X ^ n)` if its `n`-th
power acts on coordinate `a` by an operator with characteristic polynomial `P`. -/
theorem charpoly_eq_expand_of_cyclic {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V] (F : End R (ZMod n → V))
    (hF : ∀ x i, x i = 0 → F x (i + 1) = 0) (a : ZMod n) (A : End R V)
    (hA : ∀ x, (F ^ n) x a = A (x a)) :
    F.charpoly = expand R n A.charpoly := by
  let S := single R (fun _ : ZMod n ↦ V)
  let e (i : ZMod n) := LinearEquiv.ofLeftInverse (f := S i)
    (g := (proj i : (ZMod n → V) →ₗ[R] V)) (fun v ↦ by simp [S])
  have (i : ZMod n) : Module.Free R (range (S i)) := Free.of_equiv (e i)
  have (i : ZMod n) : Module.Finite R (range (S i)) := Module.Finite.equiv (e i)
  have hS : DirectSum.IsInternal (fun i ↦ range (S i)) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (iSup_range_single ..)
    intro i
    simpa [S] using disjoint_single_single R (fun _ : ZMod n ↦ V) {i} _ disjoint_compl_right
  have hstep (i : ZMod n) : Set.MapsTo F (range (S i)) (range (S (i + 1))) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨F (S i v) (i + 1), ?_⟩
    funext j
    obtain ⟨j, rfl⟩ := (Equiv.addRight (1 : ZMod n)).surjective j
    by_cases hj : j = i
    · simp [S, hj]
    · simpa [S, hj] using (hF (S i v) j (by simp [S, hj])).symm
  rw [charpoly_eq_expand_charpoly_restrict_pow hS hstep
    (fun i j ↦ ((e i).symm.trans (e j)).finrank_eq) a]
  congr 1
  apply LinearEquiv.charpoly_eq_of_semiconj (e a).symm
  intro x
  simp only [e, LinearEquiv.ofLeftInverse_symm_apply, proj_apply]
  exact (congrFun (coe_restrict_apply (mapsTo_pow_self hstep a) x) a).trans (hA x.val)

/-- **Product over cycles.** If `F` sends each coordinate to its successor in the
same cycle, each cycle contributes the polynomial of its first return `A i` with
`X ^ (d i)` substituted for `X`. The cycles may have different lengths and ranks. -/
theorem charpoly_eq_prod_expand_of_cyclic {ι : Type*} [Fintype ι] {d : ι → ℕ}
    [∀ i, NeZero (d i)] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Free R (V i)] [∀ i, Module.Finite R (V i)]
    (F : End R (∀ i, ZMod (d i) → V i))
    (hF : ∀ x i j, x i j = 0 → F x i (j + 1) = 0)
    (a : ∀ i, ZMod (d i)) (A : ∀ i, End R (V i))
    (hA : ∀ x i, (F ^ d i) x i (a i) = A i (x i (a i))) :
    F.charpoly = ∏ i, expand R (d i) (A i).charpoly := by
  classical
  let W i := ZMod (d i) → V i
  let B (i : ι) : End R (W i) := proj i ∘ₗ F ∘ₗ single R W i
  have hB : F = piMap B := by
    apply LinearMap.ext
    intro x
    funext i j
    obtain ⟨j, rfl⟩ := (Equiv.addRight (1 : ZMod (d i))).surjective j
    have h := hF (x - Pi.single i (x i)) i j (by simp)
    simpa [B, sub_eq_zero] using h
  rw [hB, charpoly_piMap]
  refine Fintype.prod_congr _ _ fun i ↦ charpoly_eq_expand_of_cyclic _ ?_ (a i) _ ?_
  · intro x j hx
    simpa only [B, comp_apply, proj_apply, single_apply] using
      hF (Pi.single i x) i j (by simpa using hx)
  · intro x
    have h := hA (Pi.single i x) i
    rw [hB, piMap_pow] at h
    simpa using h

end LinearMap
