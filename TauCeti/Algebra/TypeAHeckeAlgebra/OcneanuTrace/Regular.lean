/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.TraceRadical
public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# The zero-parameter Ocneanu trace

The canonical symmetrizing traces form a Markov family with parameter zero. Thus the
Ocneanu trace at zero has trivial finite radicals, even on nonsemisimple fibres.
When `q = q⁻¹`, its restriction to each symmetric group algebra is the coefficient of the
identity. These restrictions describe the regular character of the union of the finite
symmetric groups, with the generators sent to adjacent transpositions for either sign of `q`.
-/

public section

namespace TauCeti

open Equiv.Perm

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

namespace TypeAHeckeAlgebra

/-- Adding the last strand extends the permutation indexing a basis element by a fixed point. -/
@[simp]
theorem strandIncl_Tw (w : Equiv.Perm (Fin n)) :
    strandIncl R q n (Tw q (permCoxeterSystem n) w) =
      Tw q (permCoxeterSystem (n + 1)) (finSumPerm w 1) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  have hnil : (permCoxeterSystem 1).IsReduced [] := by simp [CoxeterSystem.IsReduced]
  have hw := permCoxeterSystem_wordProd_append_map (k := n) (l := 1) ω []
  simp only [CoxeterSystem.wordProd_nil] at hw
  rw [← hw, Tw_wordProd _ (hω.append_map_finSumPerm hnil), Tw_wordProd _ hω, map_list_prod]
  simp [List.map_map, Function.comp_def, strandIncl_T, Fin.castLE]

/-- The canonical symmetrizing traces agree along the tower. -/
@[simp]
theorem canonicalTrace_strandIncl (x : TypeAHeckeAlgebra R q n) :
    canonicalTrace (permCoxeterSystem (n + 1)) (strandIncl R q n x) =
      canonicalTrace (permCoxeterSystem n) x := by
  have h : (canonicalTrace (permCoxeterSystem (n + 1))).comp (strandIncl R q n).toLinearMap =
      canonicalTrace (permCoxeterSystem n) := by
    apply (basisTw q (permCoxeterSystem n)).ext
    intro w
    have hw : finSumPerm w (1 : Equiv.Perm (Fin 1)) = 1 ↔ w = 1 := by
      rw [← (permCoxeterSystem (n + 1)).length_eq_zero_iff,
        permCoxeterSystem_length_finSumPerm]
      simp
    simp [coe_basisTw, hw]
  exact DFunLike.congr_fun h x

/-- The last crossing pairs to zero with the entire preceding algebra. -/
@[simp]
theorem canonicalTrace_strandIncl_mul_T_last (x : TypeAHeckeAlgebra R q (n + 1)) :
    canonicalTrace (permCoxeterSystem (n + 2))
      (strandIncl R q (n + 1) x * T q (Fin.last n)) = 0 := by
  have h : ((canonicalTrace (permCoxeterSystem (n + 2))).comp
      (LinearMap.mulRight R (T q (Fin.last n)))).comp
        (strandIncl R q (n + 1)).toLinearMap = 0 := by
    apply (basisTw q (permCoxeterSystem (n + 1))).ext
    intro w
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      coe_basisTw, strandIncl_Tw, LinearMap.zero_apply]
    rw [← Tw_simple (permCoxeterSystem (n + 2)), canonicalTrace_Tw_mul_Tw]
    apply ite_eq_right
    intro he
    have hl := DFunLike.congr_fun he (Fin.last n).castSucc
    rw [Equiv.Perm.mul_apply, permCoxeterSystem_simple,
      BraidGroup.transposition_eq_swap_castSucc_succ, Fin.succ_last, Equiv.swap_apply_left,
      Equiv.Perm.one_apply] at hl
    have hf := finSumPerm_apply_natAdd w (1 : Equiv.Perm (Fin 1)) 0
    rw [Equiv.Perm.one_apply] at hf
    exact Fin.castSucc_ne_last _ (hl.symm.trans hf)
  exact DFunLike.congr_fun h x

end TypeAHeckeAlgebra

namespace InfiniteTypeAHeckeAlgebra

open TypeAHeckeAlgebra

/-- At Markov parameter zero the Ocneanu trace restricts to the canonical trace on every
finite Hecke algebra. -/
@[simp]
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

end InfiniteTypeAHeckeAlgebra

end TauCeti
