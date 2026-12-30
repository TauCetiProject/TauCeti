/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import TauCeti.GroupTheory.Coxeter.Hecke.Basis

/-!
# The group algebra at zero Hecke parameter

For any Coxeter system and commutative coefficient semiring, the normalized quadratic
relation at `c = 0` is `T i * T i = 1`. The comparison with the group algebra identifies
the reduced-word basis with the group basis. This is the Coxeter factor at parameter one
in the Iwahori–Matsumoto presentation.

## Main results

* `CoxeterSystem.groupAlgebraEquiv` identifies the two algebras when `c = 0`.
* `CoxeterSystem.groupAlgebraEquiv_T` and
  `CoxeterSystem.groupAlgebraEquiv_Tw` give its values on generators and
  reduced-word basis elements.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke
  rings of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §3, pp. 44–47.
* The construction generalizes the original proof of
  `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv` in
  `TauCeti/Algebra/TypeAHeckeAlgebra/GroupAlgebra.lean` on main at `66a97bea0446`.
-/

public section

namespace CoxeterSystem

open CoxeterMatrix.HeckeAlgebra

variable {B : Type*} {M : CoxeterMatrix B} {R : Type*} [CommSemiring R] {c : R}
variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

private noncomputable def toGroupAlgebra (hc : c = 0) :
    M.HeckeAlgebra c →ₐ[R] MonoidAlgebra R W :=
  CoxeterMatrix.HeckeAlgebra.lift (fun i ↦ MonoidAlgebra.single (cs.simple i) 1)
    (fun i ↦ by
      rw [hc, zero_smul, zero_add, MonoidAlgebra.single_mul_single, cs.simple_mul_simple_self,
        one_mul, MonoidAlgebra.one_def])
    (fun i j ↦ by
      have h := congrArg (MonoidAlgebra.of R W) (cs.wordProd_braidWord_eq i j)
      simpa only [wordProd, map_list_prod, List.map_map, Function.comp_def,
        MonoidAlgebra.of_apply] using h)

private theorem toGroupAlgebra_T (hc : c = 0) (i : B) :
    toGroupAlgebra cs hc (T M c i) = MonoidAlgebra.single (cs.simple i) 1 :=
  CoxeterMatrix.HeckeAlgebra.lift_T _ _ _ i

private theorem toGroupAlgebra_Tw (hc : c = 0) (w : W) :
    toGroupAlgebra cs hc (Tw c cs w) = MonoidAlgebra.single w 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd hω, map_list_prod, List.map_map]
  simp only [Function.comp_def, toGroupAlgebra_T]
  simpa only [List.map_map, Function.comp_def, MonoidAlgebra.of_apply, wordProd] using
    ((MonoidAlgebra.of R W).map_list_prod (ω.map cs.simple)).symm

/-- At zero normalized parameter the Hecke algebra is the group algebra of the Coxeter
system, over any commutative semiring. -/
noncomputable def groupAlgebraEquiv (hc : c = 0) :
    M.HeckeAlgebra c ≃ₐ[R] MonoidAlgebra R W := by
  let e := (basisTw c cs).equiv (MonoidAlgebra.basis W R) (Equiv.refl W)
  have he : (toGroupAlgebra cs hc).toLinearMap = e.toLinearMap := by
    apply (basisTw c cs).ext
    intro w
    calc
      _ = MonoidAlgebra.single w 1 := by
        rw [AlgHom.toLinearMap_apply, coe_basisTw, toGroupAlgebra_Tw]
      _ = e ((basisTw c cs) w) := by
        simpa only [MonoidAlgebra.basis_apply, Equiv.refl_apply] using
          (Module.Basis.equiv_apply (basisTw c cs) w (MonoidAlgebra.basis W R)
            (Equiv.refl W)).symm
  have hf : ⇑(toGroupAlgebra cs hc) = ⇑e := congrArg DFunLike.coe he
  refine AlgEquiv.ofBijective (toGroupAlgebra cs hc) ?_
  rw [hf]
  exact e.bijective

/-- The comparison sends a generator to its simple reflection. -/
@[simp]
theorem groupAlgebraEquiv_T (hc : c = 0) (i : B) :
    groupAlgebraEquiv cs hc (T M c i) = MonoidAlgebra.single (cs.simple i) 1 :=
  toGroupAlgebra_T cs hc i

/-- The comparison sends each reduced-word element to the corresponding group basis vector. -/
@[simp]
theorem groupAlgebraEquiv_Tw (hc : c = 0) (w : W) :
    groupAlgebraEquiv cs hc (Tw c cs w) = MonoidAlgebra.single w 1 :=
  toGroupAlgebra_Tw cs hc w

-- A product of two reflections over a semiring without subtraction, in the given order.
example (i j : B) :
    groupAlgebraEquiv cs (rfl : (0 : ℕ) = 0) (T M 0 i * T M 0 j) =
      MonoidAlgebra.single (cs.simple i * cs.simple j) 1 := by
  rw [map_mul, groupAlgebraEquiv_T, groupAlgebraEquiv_T,
    MonoidAlgebra.single_mul_single, one_mul]

end CoxeterSystem
