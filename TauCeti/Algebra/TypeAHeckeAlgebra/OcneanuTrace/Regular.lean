/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace.Tower
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.TraceRadical
public import TauCeti.GroupTheory.Perm.Finitary
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# The zero-parameter Ocneanu trace

The canonical symmetrizing traces form a Markov family with parameter zero. Thus the
Ocneanu trace at zero has trivial finite radicals, even on nonsemisimple fibres.
When `q = q⁻¹`, its restriction to each symmetric group algebra is the coefficient of the
identity. These restrictions describe the regular character of the union of the finite
symmetric groups, with the generators sent to adjacent transpositions for either sign of `q`.

That union is the group `S_∞` of finitely supported permutations of `ℕ`. For `q = q⁻¹` the map
`T i ↦ (i i+1)` sends the whole infinite algebra to the group algebra of `S_∞`, and the coefficient
of the identity pulls back to the Ocneanu trace with parameter `0`, the **regular trace**.
Everything here holds over an arbitrary commutative ring.

## Main declarations

* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_zero_toInfinite`: the zero-parameter trace
  restricts to the canonical trace on every finite stage.
* `TauCeti.InfiniteTypeAHeckeAlgebra.finiteRadical_ocneanuTrace_zero`: its finite radicals vanish.
* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_zero_toInfinite_eq_coeff_groupAlgebraEquiv`: for
  `q = q⁻¹` its restriction to a finite stage is the coefficient of the identity.
* `TauCeti.InfiniteTypeAHeckeAlgebra.toFinitaryGroupAlgebra`: the map `T i ↦ (i i+1)`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.coeff_toFinitaryGroupAlgebra_eq_zero`: the image of the stage
  of the first `n` strands is supported on the permutations fixing every `i ≥ n`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.coeff_one_toFinitaryGroupAlgebra`: the regular trace is the
  Ocneanu trace with parameter `0`.

## References

* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

namespace InfiniteTypeAHeckeAlgebra

open TypeAHeckeAlgebra

/-- At Markov parameter zero the Ocneanu trace restricts to the canonical trace on every
finite Hecke algebra. -/
@[simp↓]
theorem ocneanuTrace_zero_toInfinite (x : TypeAHeckeAlgebra R q n) :
    ocneanuTrace R q 0 (toInfinite R q n x) = canonicalTrace (permCoxeterSystem n) x := by
  symm
  exact eq_ocneanuTrace_toInfinite (fun m ↦ canonicalTrace (permCoxeterSystem m))
    (by simp) (fun _ ↦ canonicalTrace_strandIncl) (fun _ ↦ canonicalTrace_mul_comm _)
    (fun _ _ ↦ by simp) n x

/-- The zero-parameter trace has no finite trace radical, with no restriction on `q`. -/
@[simp]
theorem finiteRadical_ocneanuTrace_zero (q : Rˣ) (n : ℕ) :
    finiteRadical (isMarkovTrace_ocneanuTrace (q := q) 0).map_mul_comm n = ⊥ := by
  ext x
  simp only [mem_finiteRadical, ocneanuTrace_zero_toInfinite,
    forall_canonicalTrace_mul_eq_zero_iff, Ideal.mem_bot]

/-- On a group-algebra fibre the zero-parameter trace is the regular character,
normalized to take value one on the identity. -/
theorem ocneanuTrace_zero_toInfinite_eq_coeff_groupAlgebraEquiv (hq : q = q⁻¹)
    (x : TypeAHeckeAlgebra R q n) :
    ocneanuTrace R q 0 (toInfinite R q n x) =
      (groupAlgebraEquiv (permCoxeterSystem n) hq x).coeff 1 := by
  rw [ocneanuTrace_zero_toInfinite, canonicalTrace_apply,
    CoxeterSystem.basisTw_repr_eq_coeff_groupAlgebraEquiv _ hq]

section FinitaryGroupAlgebra

open MulAction Equiv.Perm

variable (hq : q = q⁻¹)

/-- For `q = q⁻¹`, the algebra map from the infinite type-A Hecke algebra to the group algebra of
the finitary symmetric group of `ℕ` that sends `T i` to the transposition `(i i+1)`. -/
noncomputable def toFinitaryGroupAlgebra :
    InfiniteTypeAHeckeAlgebra R q →ₐ[R] MonoidAlgebra R (finitary ℕ) :=
  lift (fun i ↦ MonoidAlgebra.single (finitarySwap i (i + 1)) 1)
    (fun i ↦ by
      rw [← congrArg Units.val hq, sub_self, zero_smul, zero_add, MonoidAlgebra.single_mul_single,
        finitarySwap_mul_self, mul_one, MonoidAlgebra.one_def])
    (fun i ↦ by
      simp only [MonoidAlgebra.single_mul_single, mul_one]
      rw [finitarySwap_braid (by omega) (by omega)])
    (fun {i j} hij ↦ by
      simp only [MonoidAlgebra.single_mul_single, mul_one]
      rw [finitarySwap_mul_comm (by simp; omega)])

@[simp]
theorem toFinitaryGroupAlgebra_T (i : ℕ) :
    toFinitaryGroupAlgebra hq (T q i) = MonoidAlgebra.single (finitarySwap i (i + 1)) 1 :=
  lift_T _ _ _ _ i

/-- The image of the stage of the first `n` strands is supported on the permutations fixing every
`i ≥ n`. -/
theorem coeff_toFinitaryGroupAlgebra_eq_zero {x : InfiniteTypeAHeckeAlgebra R q}
    (hx : x ∈ stage R q n) {g : finitary ℕ} (hg : g ∉ fixingSubgroup (finitary ℕ) (Set.Ici n)) :
    (toFinitaryGroupAlgebra hq x).coeff g = 0 := by
  let K := fixingSubgroup (finitary ℕ) (Set.Ici n)
  have hle : stage R q n ≤
      (MonoidAlgebra.mapDomainAlgHom R R K.subtype).range.comap (toFinitaryGroupAlgebra hq) :=
    stage_le_iff.2 fun i hi ↦ (Subalgebra.mem_comap _ _ _).2 <| (AlgHom.mem_range _).2
      ⟨.single ⟨finitarySwap i (i + 1), finitarySwap_mem_fixingSubgroup
        (by simp; omega) (by simpa using hi)⟩ 1, by simp⟩
  obtain ⟨y, hy⟩ := (AlgHom.mem_range _).1 ((Subalgebra.mem_comap _ _ _).1 (hle hx))
  rw [← hy, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa [K] using hg)

/-- The coefficient of the identity in the group algebra of the finitary symmetric group pulls back
to a Markov trace with parameter `0`. -/
theorem isMarkovTrace_coeff_one_toFinitaryGroupAlgebra :
    IsMarkovTrace 0 (FunLike.evalLinearMap R (finitary ℕ →₀ R) 1 ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ
        (toFinitaryGroupAlgebra hq).toLinearMap) where
  map_one := by simp [MonoidAlgebra.one_def]
  map_mul_comm x y := by
    simpa using MonoidAlgebra.coeff_one_mul_comm (toFinitaryGroupAlgebra hq x) _
  map_mul_T {n x} hx := by
    have hg : (1 : finitary ℕ) * (finitarySwap n (n + 1))⁻¹ ∉
        fixingSubgroup (finitary ℕ) (Set.Ici (n + 1)) := fun h ↦ by
      simpa using mem_fixingSubgroup_finitary_iff.1 (inv_mem h) (n + 1) (Set.mem_Ici.2 le_rfl)
    simpa using coeff_toFinitaryGroupAlgebra_eq_zero hq hx hg

/-- **The regular trace.** The coefficient of the identity permutation in the image of `x` in the
group algebra of the finitary symmetric group is the value at `x` of the Ocneanu trace with
parameter `0`. -/
@[simp]
theorem coeff_one_toFinitaryGroupAlgebra (x : InfiniteTypeAHeckeAlgebra R q) :
    (toFinitaryGroupAlgebra hq x).coeff 1 = ocneanuTrace R q 0 x := by
  simpa using
    DFunLike.congr_fun (isMarkovTrace_coeff_one_toFinitaryGroupAlgebra hq).eq_ocneanuTrace x

end FinitaryGroupAlgebra

end InfiniteTypeAHeckeAlgebra

end TauCeti
