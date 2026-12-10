/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Supersingular

/-!
# Supersingular j-invariants

The supersingular j-invariants over a field are the j-invariants of its elliptic
Weierstrass curves that are supersingular. In characteristics two and three this
set is a singleton. In odd prime characteristic, a root of the Legendre Hasse polynomial
gives a j-invariant in the set over any algebraically closed field.

* `TauCeti.supersingularJInvariants` is the set of supersingular j-invariants.
* `TauCeti.supersingularJInvariants_eq_singleton_of_char_two` and
  `TauCeti.supersingularJInvariants_eq_singleton_of_char_three` compute the set in
  characteristics two and three.
* `TauCeti.supersingularJInvariants_nonempty` proves nonemptiness over an
  algebraically closed field of prime characteristic.
-/

public section

open WeierstrassCurve

namespace TauCeti

variable (K : Type*) [Field K]

/-- The j-invariants of elliptic curves over `K` with trivial geometric `p`-torsion. This is the
supersingular j-locus when `p` is the positive characteristic of `K`. At `p = 0` the set is empty,
and at `p = 1` every elliptic curve over `K` contributes its j-invariant. -/
def supersingularJInvariants (p : ℕ) : Set K :=
  {j | ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.IsSupersingular p ∧ W.j = j}

variable {K} in
/-- A j-invariant belongs to the locus at `p` exactly when it is realized by an elliptic
curve over `K` that is supersingular at `p`. -/
@[simp]
theorem mem_supersingularJInvariants {p : ℕ} {j : K} :
    j ∈ supersingularJInvariants K p ↔
      ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.IsSupersingular p ∧ W.j = j :=
  Iff.rfl

variable {K} in
/-- The j-invariant of an elliptic curve supersingular at `p` belongs to the locus at `p`. -/
theorem _root_.WeierstrassCurve.IsSupersingular.j_mem_supersingularJInvariants
    {W : WeierstrassCurve K} {p : ℕ} [W.IsElliptic] (h : W.IsSupersingular p) :
    W.j ∈ supersingularJInvariants K p :=
  mem_supersingularJInvariants.mpr ⟨W, inferInstance, h, rfl⟩

private theorem supersingularJInvariants_eq_singleton_of_criterion {p : ℕ}
    (h : ∀ (W : WeierstrassCurve K) [W.IsElliptic], W.IsSupersingular p ↔ W.j = 0) :
    supersingularJInvariants K p = {0} := by
  classical
  ext j
  rw [mem_supersingularJInvariants, Set.mem_singleton_iff]
  constructor
  · rintro ⟨W, hW, hss, rfl⟩
    exact (h W).mp hss
  · rintro rfl
    have hj : (ofJ (0 : K)).j = 0 := ofJ_j 0
    exact ⟨ofJ 0, inferInstance, (h (ofJ 0)).mpr hj, hj⟩

/-- In characteristic two, the supersingular j-locus is the singleton `{0}`. -/
theorem supersingularJInvariants_eq_singleton_of_char_two [CharP K 2] :
    supersingularJInvariants K 2 = {0} :=
  supersingularJInvariants_eq_singleton_of_criterion K
    fun W _ ↦ W.isSupersingular_iff_j_eq_zero_of_char_two

/-- In characteristic three, the supersingular j-locus is the singleton `{0}`. -/
theorem supersingularJInvariants_eq_singleton_of_char_three [CharP K 3] :
    supersingularJInvariants K 3 = {0} :=
  supersingularJInvariants_eq_singleton_of_criterion K
    fun W _ ↦ W.isSupersingular_iff_j_eq_zero_of_char_three

/-- Over any algebraically closed field of prime characteristic there is a
supersingular j-invariant. -/
theorem supersingularJInvariants_nonempty {p : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K] :
    (supersingularJInvariants K p).Nonempty := by
  by_cases hp : p = 2
  · subst p
    rw [supersingularJInvariants_eq_singleton_of_char_two]
    exact Set.singleton_nonempty _
  · obtain ⟨l, hl, hss⟩ := exists_isSupersingular_legendre (K := K) hp
    exact ⟨(legendre l).j, hss.j_mem_supersingularJInvariants⟩

end TauCeti
