/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic

/-!
# Parabolic weighted sums under the tower maps

The tower map `TauCeti.TypeAHeckeAlgebra.strandIncl` from the Hecke algebra on `n` strands to the
one on `n + 1` strands adds an uncrossed last strand. It sends `T_w` to `T_w`
(`TauCeti.TypeAHeckeAlgebra.strandIncl_Tw`), and the inclusion of Coxeter groups carries the
standard parabolic subgroup of a set `J` of generator indices bijectively and length-preservingly
onto that of the same indices read among the generators on `n + 1` strands. Hence the parabolic
weighted sum `C_J(a) = ∑ w ∈ W_J, a ^ length w • T_w`, in particular every row symmetrizer,
is carried to the parabolic weighted sum of the same indices. This holds over every commutative
ring, for every unit parameter and every weight `a`.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open CoxeterSystem

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W W' : Type*} [Group W] [Group W'] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (cs' : CoxeterSystem (CoxeterMatrix.A (n + 1 - 1)) W') (J : Set (Fin (n - 1)))

/-- **Parabolic weighted sums under the tower map.** Adding a strand sends the parabolic weighted
sum `C_J(a)` on `n` strands to the parabolic weighted sum on `n + 1` strands of the same generator
indices. -/
theorem strandIncl_parabolicEigenSum [Finite (cs.parabolic J)]
    [Finite (cs'.parabolic (Fin.castLE (by omega) '' J))] (a : R) :
    strandIncl R q n (parabolicEigenSum (q := q) cs J a) =
      parabolicEigenSum cs' (Fin.castLE (by omega) '' J) a := by
  classical
  have hle : n - 1 ≤ n + 1 - 1 := by omega
  have hf := coxeterMatrixA_castLE hle
  let := Fintype.ofFinite (cs.parabolic J)
  let := Fintype.ofFinite (cs'.parabolic (Fin.castLE hle '' J))
  -- The inclusion of Coxeter groups identifies the two parabolic subgroups.
  let e : cs.parabolic J ≃ cs'.parabolic (Fin.castLE hle '' J) :=
    ((Subgroup.equivMapOfInjective _ _ (parabolicHom_injective cs hf)).trans
      (MulEquiv.subgroupCongr (map_parabolic_parabolicHom cs hf J))).toEquiv
  rw [parabolicEigenSum_eq_sum, parabolicEigenSum_eq_sum, map_sum]
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  have he : ((e w : W')) = cs.parabolicHom cs' hf w := by
    simp only [e, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.trans_apply,
      MulEquiv.subgroupCongr_apply, Subgroup.coe_equivMapOfInjective_apply]
  rw [map_smul, strandIncl_Tw cs cs', he, length_parabolicHom]

end TauCeti.TypeAHeckeAlgebra
