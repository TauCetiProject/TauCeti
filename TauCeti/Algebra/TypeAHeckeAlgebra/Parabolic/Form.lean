/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The integral form on parabolic Hecke permutation modules

The standard coset vectors `T_d C_J(q)` are orthonormal for a symmetric bilinear form.
Each simple generator is self-adjoint, so the adjoint of an arbitrary Hecke element is
its reversal. The form is defined over every commutative ring: in particular, it does
not divide by the Poincaré polynomial of the parabolic subgroup. This is the ambient
permutation-module form used to compute forms on Specht submodules at singular parameters.

The underlying pairing is Mathlib's `Module.Basis.toDual`; the content here is its
compatibility with the Hecke action.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J : Set (Fin (n - 1)))

section

variable [Finite (cs.parabolic J)]

open Classical in
/-- The integral permutation-module form, declaring the minimal-coset basis orthonormal.
It is not obtained by dividing the restricted canonical trace by a parabolic normalization. -/
noncomputable abbrev permutationModuleForm :
    LinearMap.BilinForm R (permutationModule (q := q) cs J) :=
  (permutationModuleBasis (q := q) cs J).toDual

/-- The integral permutation-module form is symmetric. -/
theorem permutationModuleForm_isSymm :
    (permutationModuleForm (q := q) cs J).IsSymm := by
  classical
  apply (LinearMap.BilinForm.isSymm_iff_basis (permutationModuleBasis cs J)).mpr
  intro d e
  simp only [Module.Basis.toDual_apply]
  split_ifs <;> simp_all

/-- The integral permutation-module form is nondegenerate at every unit parameter,
even when the restricted canonical trace is zero. -/
theorem permutationModuleForm_nondegenerate :
    (permutationModuleForm (q := q) cs J).Nondegenerate := by
  classical
  have hleft : (permutationModuleForm (q := q) cs J).SeparatingLeft := by
    intro x hx
    exact (permutationModuleBasis cs J).toDual_inj x (LinearMap.ext hx)
  refine ⟨hleft, fun x hx => hleft x fun y => ?_⟩
  rw [(permutationModuleForm_isSymm cs J).eq]
  exact hx y

open Classical in
/-- The coefficient matrix of a simple generator in the coset basis. Its off-diagonal
entries are the symmetric adjacency relation `s_i d = e`. -/
theorem permutationModuleBasis_repr_T_smul
    (d e : {d : W // cs.IsMinimalCosetRep J d}) (i : Fin (n - 1)) :
    (permutationModuleBasis (q := q) cs J).repr (T q i • permutationModuleBasis (q := q) cs J d) e =
      (if cs.simple i * d.val = e.val then 1 else 0) +
        if d = e then
          if cs.IsLeftDescent d i then (q : R) - ↑q⁻¹
          else if cs.IsMinimalCosetRep J (cs.simple i * d.val) then 0 else (q : R)
        else 0 := by
  classical
  by_cases hd : cs.IsLeftDescent d i
  · rw [T_smul_permutationModuleBasis_of_descent cs J d i hd]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Module.Basis.repr_self_apply, hd, ite_true, smul_eq_mul]
    have heq : (⟨cs.simple i * d.val, d.property.simple_mul_of_isLeftDescent cs hd⟩ :
        {d : W // cs.IsMinimalCosetRep J d}) = e ↔ cs.simple i * d.val = e.val :=
      Subtype.ext_iff
    simp only [heq]
    split_ifs <;> ring
  · by_cases hm : cs.IsMinimalCosetRep J (cs.simple i * d.val)
    · rw [T_smul_permutationModuleBasis_of_ascent cs J d i hd hm]
      simp only [Module.Basis.repr_self_apply, hd, hm, ite_false, ite_true, ite_self,
        add_zero, Subtype.ext_iff]
    · have he : cs.simple i * d.val ≠ e.val := fun h => hm (h ▸ e.property)
      rw [T_smul_permutationModuleBasis_of_not_minimal cs J d i hm]
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, he, hd, hm,
        ite_false, smul_eq_mul, zero_add]
      split_ifs <;> simp

private theorem permutationModuleBasis_repr_T_smul_symm
    (d e : {d : W // cs.IsMinimalCosetRep J d}) (i : Fin (n - 1)) :
    (permutationModuleBasis (q := q) cs J).repr (T q i • permutationModuleBasis (q := q) cs J d) e =
      (permutationModuleBasis (q := q) cs J).repr
        (T q i • permutationModuleBasis cs J e) d := by
  classical
  rw [permutationModuleBasis_repr_T_smul, permutationModuleBasis_repr_T_smul]
  have h : cs.simple i * d.val = e.val ↔ cs.simple i * e.val = d.val := by
    constructor <;> intro h <;> rw [← h, cs.simple_mul_simple_cancel_left]
  by_cases he : d = e
  · subst e; rfl
  · simp only [he, Ne.symm he, ite_false, add_zero, h]

/-- Each Hecke generator is self-adjoint for the integral permutation-module form. -/
theorem permutationModuleForm_T_smul (i : Fin (n - 1))
    (x y : permutationModule (q := q) cs J) :
    permutationModuleForm (q := q) cs J (T q i • x) y =
      permutationModuleForm (q := q) cs J x (T q i • y) := by
  classical
  let b := permutationModuleBasis (q := q) cs J
  have h : (permutationModuleForm (q := q) cs J).compLeft
        ((Algebra.lsmul R R (permutationModule (q := q) cs J)) (T q i)) =
      (permutationModuleForm (q := q) cs J).compRight
        ((Algebra.lsmul R R (permutationModule (q := q) cs J)) (T q i)) := by
    apply b.ext
    intro d
    apply b.ext
    intro e
    dsimp only [b]
    simp only [LinearMap.BilinForm.compLeft_apply, LinearMap.BilinForm.compRight_apply,
      Algebra.lsmul_apply, permutationModuleForm, Module.Basis.toDual_apply_left,
      Module.Basis.toDual_apply_right]
    exact permutationModuleBasis_repr_T_smul_symm (q := q) cs J d e i
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The adjoint of the Hecke action is the reversal anti-involution. This identity holds
integrally, including when the two Hecke roots coincide. -/
theorem permutationModuleForm_smul (a : TypeAHeckeAlgebra R q n)
    (x y : permutationModule (q := q) cs J) :
    permutationModuleForm (q := q) cs J (a • x) y =
      permutationModuleForm (q := q) cs J x (reverse q a • y) := by
  have ha : a ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction ha using Algebra.adjoin_induction generalizing x y with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    simpa using permutationModuleForm_T_smul cs J i x y
  | algebraMap r => simp
  | add a b _ _ ha hb => simp [add_smul, ha, hb]
  | mul a b _ _ ha hb =>
    rw [mul_smul, ha, hb, reverse_mul, mul_smul]

/-- At a minimal representative, the ambient PBW coordinate of a permutation-module
vector is its standard coset coordinate. -/
@[simp]
theorem basisTw_repr_coe_permutationModule
    (x : permutationModule (q := q) cs J) (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (basisTw q cs).repr (x : TypeAHeckeAlgebra R q n) d =
      (permutationModuleBasis cs J).repr x d := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  have h : ((basisTw q cs).coord d).comp
        ((permutationModule (q := q) cs J).subtype.restrictScalars R) =
      (permutationModuleBasis cs J).coord d := by
    apply (permutationModuleBasis cs J).ext
    intro e
    have heq (v : cs.parabolic J) : e.val * v.val = d.val ↔ e = d ∧ v = 1 := by
      constructor
      · intro hv
        have hprod : cs.minimalCosetRepProdParabolicEquiv J (e, v) =
            cs.minimalCosetRepProdParabolicEquiv J (d, 1) := by
          simpa only [CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply,
            OneMemClass.coe_one, mul_one] using hv
        exact Prod.mk.inj ((cs.minimalCosetRepProdParabolicEquiv J).injective hprod)
      · rintro ⟨rfl, rfl⟩; simp
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, Module.Basis.coord_apply, coe_permutationModuleBasis,
      parabolicEigenSum_eq_sum, Finset.mul_sum, mul_smul_comm]
    simp_rw [Tw_mul_Tw cs (cs.length_mul_of_isMinimalCosetRep e.property (Subtype.mem _))]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, ← coe_basisTw, Module.Basis.repr_self_apply, heq, smul_eq_mul]
    by_cases hed : e = d <;> simp [hed]
  exact LinearMap.congr_fun h x

/-- The canonical trace paired with a minimal PBW vector recovers the integral form.
This coefficient formula requires no division by the parabolic Poincaré polynomial. -/
theorem canonicalTrace_Tw_inv_mul_permutationModule
    (d : {d : W // cs.IsMinimalCosetRep J d}) (y : permutationModule (q := q) cs J) :
    canonicalTrace cs (Tw q cs d.val⁻¹ * (y : TypeAHeckeAlgebra R q n)) =
      permutationModuleForm cs J (permutationModuleBasis cs J d) y := by
  classical
  rw [canonicalTrace_Tw_inv_mul, basisTw_repr_coe_permutationModule,
    Module.Basis.toDual_apply_right]

end

/-- The restricted canonical trace is the integral permutation-module form multiplied
by the parabolic Poincaré polynomial. The equality remains valid when that scalar vanishes. -/
theorem canonicalTrace_reverse_mul_permutationModule [Fintype (cs.parabolic J)]
    (x y : permutationModule (q := q) cs J) :
    canonicalTrace cs (reverse q (x : TypeAHeckeAlgebra R q n) * (y : TypeAHeckeAlgebra R q n)) =
      (∑ v : cs.parabolic J, (q : R) ^ (2 * cs.length v)) *
        permutationModuleForm cs J x y := by
  classical
  let C := parabolicEigenSum (q := q) cs J (q : R)
  let P := ∑ v : cs.parabolic J, (q : R) ^ (2 * cs.length v)
  have hy : (y : TypeAHeckeAlgebra R q n) * C = P • (y : TypeAHeckeAlgebra R q n) := by
    obtain ⟨a, ha⟩ := (mem_permutationModule_iff (q := q) cs J
      (y : TypeAHeckeAlgebra R q n)).mp y.property
    rw [← ha, mul_assoc, parabolicEigenSum_q_mul_self, mul_smul_comm]
  let f : permutationModule (q := q) cs J →ₗ[R] R :=
    { toFun := fun x => canonicalTrace cs
        (reverse q (x : TypeAHeckeAlgebra R q n) * (y : TypeAHeckeAlgebra R q n))
      map_add' := by simp [add_mul]
      map_smul' := by simp }
  have h : f = P • (permutationModuleForm cs J).flip y := by
    apply (permutationModuleBasis cs J).ext
    intro d
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, coe_permutationModuleBasis,
      reverse_mul, reverse_parabolicEigenSum, reverse_Tw, LinearMap.smul_apply,
      smul_eq_mul]
    rw [LinearMap.BilinForm.flip_apply]
    rw [mul_assoc, canonicalTrace_mul_comm cs C, mul_assoc, hy,
      mul_smul_comm, map_smul, canonicalTrace_Tw_inv_mul_permutationModule, smul_eq_mul]
  exact LinearMap.congr_fun h x

end TauCeti.TypeAHeckeAlgebra
