/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Finite
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse

/-!
# Reversal on the additive Jucys–Murphy algebra

Word reversal fixes every additive Jucys–Murphy element and hence their commutative generated
algebra. This identifies left and right spectral projections by inversion of PBW indices.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- Word reversal fixes the additive Jucys–Murphy elements over every coefficient ring. -/
@[simp]
theorem reverse_additiveJucysMurphy (i : Fin n) :
    reverse q (additiveJucysMurphy q i) = additiveJucysMurphy q i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    let : NeZero n := ⟨by omega⟩
    simp
  | succ i ih =>
    simp [additiveJucysMurphy_succ i hi, ih, mul_assoc]

/-- Reversal is the identity on the commutative additive Jucys–Murphy algebra. -/
theorem reverse_eq_self_of_mem_adjoin_additiveJucysMurphy
    {x : TypeAHeckeAlgebra R q n}
    (hx : x ∈ Algebra.adjoin R (Set.range (additiveJucysMurphy (n := n) q))) :
    reverse q x = x := by
  let S := Algebra.adjoin R (Set.range (additiveJucysMurphy (n := n) q))
  have hc : (Set.range (additiveJucysMurphy (n := n) q)).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact commute_additiveJucysMurphy i j
  let : IsMulCommutative S := Algebra.isMulCommutative_adjoin R hc
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; simp
  | algebraMap r => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | mul y z hy hz ihy ihz =>
    simpa [ihy, ihz] using (setLike_mul_comm (s := S) hz hy)

end TauCeti.TypeAHeckeAlgebra
