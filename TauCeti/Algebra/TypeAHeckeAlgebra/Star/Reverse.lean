/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse
public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange

/-!
# Word reversal and the Hecke involution

On Hecke elements with self-adjoint coefficients, the involution agrees with word reversal.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {r : Rˣ} {n : ℕ}

/-- On elements extended from self-adjoint scalars, the involution is word reversal. -/
theorem star_map_eq_map_reverse {S : Type*} [CommRing S] [StarRing S] [Algebra R S]
    {q : Sˣ} [Fact (IsSelfAdjoint (q : S))] (h : algebraMap R S r = q)
    (hstar : ∀ a : R, IsSelfAdjoint (algebraMap R S a)) (x : TypeAHeckeAlgebra R r n) :
    star (map n h x) = map n h (reverse r x) := by
  classical
  rw [← (basisTw r (permCoxeterSystem n)).sum_repr x, map_sum, star_sum, map_sum, map_sum]
  simp only [map_smul, coe_basisTw, map_Tw, reverse_Tw]
  apply Finset.sum_congr rfl
  intro w _
  rw [← IsScalarTower.algebraMap_smul S, star_smul, (hstar _).star_eq, star_Tw,
    IsScalarTower.algebraMap_smul S]

/-- For trivial coefficient star, the involution is word reversal. -/
theorem star_eq_reverse [StarRing R] [TrivialStar R] [Fact (IsSelfAdjoint (r : R))]
    (x : TypeAHeckeAlgebra R r n) : star x = reverse r x := by
  simpa only [map_id, AlgHom.id_apply] using
    star_map_eq_map_reverse (S := R) (q := r) (Algebra.algebraMap_self_apply (r : R))
      (fun a => IsSelfAdjoint.all (algebraMap R R a)) x

end TauCeti.TypeAHeckeAlgebra
