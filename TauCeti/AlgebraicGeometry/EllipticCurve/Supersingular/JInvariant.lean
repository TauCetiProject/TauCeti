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
Weierstrass curves that are supersingular. In characteristic two this set is a
singleton. In odd prime characteristic, a root of the Legendre Hasse polynomial
gives a j-invariant in the set over any algebraically closed field.

* `WeierstrassCurve.supersingularJInvariants` is the set of supersingular j-invariants.
* `WeierstrassCurve.supersingularJInvariants_eq_singleton_of_char_two` computes the
  set in characteristic two.
* `WeierstrassCurve.supersingularJInvariants_nonempty` proves nonemptiness over an
  algebraically closed field of prime characteristic.
-/

public section

namespace WeierstrassCurve

variable (K : Type*) [Field K]

/-- The j-invariants realized by supersingular elliptic curves defined over `K`. -/
def supersingularJInvariants (p : ℕ) : Set K :=
  {j | ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.IsSupersingular p ∧ W.j = j}

/-- A j-invariant belongs to the supersingular locus if and only if a supersingular
elliptic curve over the given field realizes it. -/
theorem mem_supersingularJInvariants {p : ℕ} {j : K} :
    j ∈ supersingularJInvariants K p ↔
      ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.IsSupersingular p ∧ W.j = j :=
  Iff.rfl

/-- In characteristic two, the supersingular j-locus is the singleton `{0}`. -/
theorem supersingularJInvariants_eq_singleton_of_char_two [CharP K 2] :
    supersingularJInvariants K 2 = {0} := by
  classical
  ext j
  rw [mem_supersingularJInvariants, Set.mem_singleton_iff]
  constructor
  · rintro ⟨W, hW, hss, rfl⟩
    exact (W.isSupersingular_iff_j_eq_zero_of_char_two).mp hss
  · rintro rfl
    have hj : (ofJ (0 : K)).j = 0 := ofJ_j 0
    have hss := ((ofJ (0 : K)).isSupersingular_iff_j_eq_zero_of_char_two).mpr hj
    exact ⟨ofJ 0, inferInstance, hss, hj⟩

/-- Over any algebraically closed field of prime characteristic there is a
supersingular j-invariant. -/
theorem supersingularJInvariants_nonempty {p : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K] :
    (supersingularJInvariants K p).Nonempty := by
  by_cases hp : p = 2
  · subst p
    rw [supersingularJInvariants_eq_singleton_of_char_two]
    exact Set.singleton_nonempty _
  · obtain ⟨l, hl, hss⟩ := TauCeti.exists_isSupersingular_legendre (K := K) hp
    exact ⟨(TauCeti.legendre l).j, (mem_supersingularJInvariants K).mpr
      ⟨TauCeti.legendre l, hl, hss, rfl⟩⟩

end WeierstrassCurve
