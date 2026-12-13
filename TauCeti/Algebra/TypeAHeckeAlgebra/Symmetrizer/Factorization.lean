/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule

/-!
# Factoring parabolic Hecke symmetrizers

For nested sets of simple reflections `J ⊆ K`, let `D` consist of the minimal representatives
of the left cosets of `W_J` lying in `W_K`. Multiplication identifies `D × W_J` with `W_K`,
and lengths add. Consequently the weighted sums satisfy

`C_K(a) = (∑ d ∈ D, a ^ length d • T_d) * C_J(a)`.

This identity holds for any weight `a` over every commutative coefficient ring. It requires
neither the Hecke quadratic equation for `a` nor division by a quantum factorial. Reversal
gives the corresponding right factorization. At `a = q`, these are the shuffle factorizations
of row symmetrizers used to form Garnir relations in Young permutation modules. In particular,
the larger parabolic's permutation module is contained in the smaller parabolic's module,
including at singular parameters.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open CoxeterSystem

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J K : Set (Fin (n - 1))) [Finite (cs.parabolic K)]

/-- The weighted sum of minimal representatives for `W_J` that lie in `W_K`.
For `J ⊆ K`, multiplication by `C_J(a)` turns this into `C_K(a)`. -/
noncomputable def parabolicCosetSum (a : R) : TypeAHeckeAlgebra R q n := by
  classical
  let := Fintype.ofFinite (cs.parabolic K)
  exact ∑ d : {d : cs.parabolic K // cs.IsMinimalCosetRep J (d : W)},
    a ^ cs.length (d.val : W) • Tw q cs (d.val : W)

open scoped Classical in
/-- The defining sum, with any enumeration of the larger parabolic subgroup. -/
theorem parabolicCosetSum_eq_sum [Fintype (cs.parabolic K)] (a : R) :
    parabolicCosetSum (q := q) cs J K a =
      ∑ d : {d : cs.parabolic K // cs.IsMinimalCosetRep J (d : W)},
        a ^ cs.length (d.val : W) • Tw q cs (d.val : W) := by
  rw [parabolicCosetSum, Subsingleton.elim (Fintype.ofFinite (cs.parabolic K))
    (inferInstance : Fintype (cs.parabolic K))]

/-- The relative coset sum lies in the larger parabolic Hecke subalgebra. -/
theorem parabolicCosetSum_mem_parabolic (a : R) :
    parabolicCosetSum (q := q) cs J K a ∈ parabolic q K := by
  classical
  let := Fintype.ofFinite (cs.parabolic K)
  rw [parabolicCosetSum_eq_sum]
  exact Subalgebra.sum_mem _ fun d _ ↦
    Subalgebra.smul_mem _ (Tw_mem_parabolic cs d.val.property) _

open scoped Classical in
/-- The PBW coefficients of the relative coset sum: the weight on minimal representatives
in the larger subgroup, and zero elsewhere. -/
@[simp]
theorem basisTw_repr_parabolicCosetSum (a : R) (w : W) :
    (basisTw q cs).repr (parabolicCosetSum cs J K a) w =
      if w ∈ cs.parabolic K ∧ cs.IsMinimalCosetRep J w then a ^ cs.length w else 0 := by
  classical
  let := Fintype.ofFinite (cs.parabolic K)
  have hrepr (v : W) : (basisTw q cs).repr (Tw q cs v) w = if v = w then 1 else 0 := by
    rw [← coe_basisTw, Module.Basis.repr_self_apply]
  rw [parabolicCosetSum_eq_sum]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, hrepr, smul_eq_mul]
  by_cases hw : w ∈ cs.parabolic K ∧ cs.IsMinimalCosetRep J w
  · rw [ite_eq_left hw, Finset.sum_eq_single
      (⟨⟨w, hw.1⟩, hw.2⟩ : {d : cs.parabolic K // cs.IsMinimalCosetRep J (d : W)})]
    · simp
    · intro d _ hd
      have hne : (d.val : W) ≠ w := fun h ↦ hd (Subtype.ext (Subtype.ext h))
      simp [hne]
    · simp
  · rw [ite_eq_right hw]
    apply Finset.sum_eq_zero
    intro d _
    have hne : (d.val : W) ≠ w := fun h ↦ hw (h ▸ ⟨d.val.property, d.property⟩)
    simp [hne]

/-- The identity coefficient of the relative coset sum is one, so the sum never vanishes
over a nontrivial ring, even when a quantum factorial vanishes. -/
theorem parabolicCosetSum_ne_zero [Nontrivial R] (a : R) :
    parabolicCosetSum (q := q) cs J K a ≠ 0 := by
  intro h
  have hc := basisTw_repr_parabolicCosetSum (q := q) cs J K a 1
  exact zero_ne_one <| by
    simpa only [h, map_zero, Finsupp.zero_apply, Subgroup.one_mem,
      cs.isMinimalCosetRep_one J, and_self, ite_true, cs.length_one, pow_zero] using hc

variable [Finite (cs.parabolic J)]

/-- **Integral shuffle factorization.** A weighted parabolic sum factors as its relative
minimal-coset sum times the weighted sum for the smaller parabolic subgroup. -/
theorem parabolicCosetSum_mul_parabolicEigenSum (hJK : J ⊆ K) (a : R) :
    parabolicCosetSum (q := q) cs J K a * parabolicEigenSum cs J a =
      parabolicEigenSum cs K a := by
  classical
  let := Fintype.ofFinite (cs.parabolic J)
  let := Fintype.ofFinite (cs.parabolic K)
  rw [parabolicCosetSum_eq_sum, parabolicEigenSum_eq_sum, parabolicEigenSum_eq_sum,
    Finset.sum_mul]
  simp_rw [smul_mul_assoc, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (cs.minimalCosetRepProdParabolicEquivOfSubset hJK)
  intro p
  rw [minimalCosetRepProdParabolicEquivOfSubset_apply,
    cs.length_mul_of_isMinimalCosetRep p.1.property p.2.property, pow_add,
    Tw_mul_Tw cs (cs.length_mul_of_isMinimalCosetRep p.1.property p.2.property)]

/-- The right-handed shuffle factorization is obtained by reversing the minimal-coset sum. -/
theorem parabolicEigenSum_mul_reverse_parabolicCosetSum (hJK : J ⊆ K) (a : R) :
    parabolicEigenSum (q := q) cs J a * reverse q (parabolicCosetSum cs J K a) =
      parabolicEigenSum cs K a := by
  have h := congrArg (reverse q) (parabolicCosetSum_mul_parabolicEigenSum cs J K hJK a)
  simpa only [reverse_mul, reverse_parabolicEigenSum] using h

/-- Enlarging the parabolic subgroup makes its Hecke permutation module smaller.
The inclusion is valid without normalizing either symmetrizer. -/
theorem permutationModule_le_of_subset (hJK : J ⊆ K) :
    permutationModule (q := q) cs K ≤ permutationModule cs J := by
  rw [permutationModule_def, Ideal.span_le, Set.singleton_subset_iff]
  exact (mem_permutationModule_iff cs J _).2 ⟨parabolicCosetSum cs J K (q : R),
    parabolicCosetSum_mul_parabolicEigenSum cs J K hJK (q : R)⟩

end TauCeti.TypeAHeckeAlgebra
