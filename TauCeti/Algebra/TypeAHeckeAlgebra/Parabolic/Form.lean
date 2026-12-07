/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
public import TauCeti.LinearAlgebra.BilinearForm.BasisToDual

/-!
# The integral form on parabolic Hecke permutation modules

The standard coset vectors `T_d C_J(q)` are orthonormal for a symmetric bilinear form.
Each simple generator is self-adjoint, so the adjoint of an arbitrary Hecke element is
its reversal. The form is defined over every commutative ring: in particular, it does
not divide by the Poincaré polynomial of the parabolic subgroup. This is the ambient
permutation-module form used to compute forms on Specht submodules at singular parameters.

The underlying pairing is Mathlib's `Module.Basis.toDual`; the content here is its
compatibility with the Hecke action. The restricted canonical trace
`τ(reverse(x) * y)` is the form multiplied by the parabolic Poincaré polynomial at `q²`.
Pairing the trace with `T_{d⁻¹}` reads off the minimal-coset coordinate.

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
    refine LinearMap.BilinForm.ext_basis b fun d e => ?_
    dsimp only [b]
    simp only [LinearMap.BilinForm.compLeft_apply, LinearMap.BilinForm.compRight_apply,
      Algebra.lsmul_apply, permutationModuleForm, Module.Basis.toDual_apply_left,
      Module.Basis.toDual_apply_right]
    exact permutationModuleBasis_repr_T_smul_symm (q := q) cs J d e i
  exact LinearMap.congr_fun₂ h x y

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
by the parabolic Poincaré polynomial evaluated at `q²`. The equality remains valid when
that scalar vanishes. -/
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
