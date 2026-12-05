/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of parabolic Hecke permutation modules

The principal parabolic ideal commutes with arbitrary coefficient change: its minimal-coset
basis specializes to the same basis. The equivalence identifies the actual ideals inside
the specialized Hecke algebras and intertwines their Hecke actions, without flatness or
inverting the parabolic Poincaré sum. It supplies the ambient module identification when
specializing integral presentations of Specht modules by Garnir relations.

The construction uses Mathlib's `Module.Basis.baseChange` and `Module.Basis.equiv`, applied
to `permutationModuleBasis`.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

open scoped TensorProduct

namespace TauCeti.TypeAHeckeAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} {n : ℕ} {W : Type*} [Group W]
variable (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
variable (h : algebraMap R S q = q')

/-- Coefficient change restricts to the integral parabolic permutation ideal. -/
def permutationModuleMap :
    permutationModule (q := q) cs J →ₗ[R] permutationModule (q := q') cs J where
  toFun x := ⟨map n h x, by
    obtain ⟨a, ha⟩ := (mem_permutationModule_iff (q := q) cs J x).mp x.property
    exact (mem_permutationModule_iff (q := q') cs J _).mpr
      ⟨map n h a, by rw [← h, ← map_parabolicEigenSum cs J h, ← map_mul, ha]⟩⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (map_smul _ _ _)

/-- The restricted coefficient map agrees with coefficient change in the ambient algebra. -/
@[simp]
theorem coe_permutationModuleMap (x : permutationModule (q := q) cs J) :
    (permutationModuleMap cs J h x : TypeAHeckeAlgebra S q' n) = map n h x :=
  (rfl)

/-- The minimal-coset basis specializes with its permutation index unchanged. -/
@[simp]
theorem permutationModuleMap_basis (d : {d : W // cs.IsMinimalCosetRep J d}) :
    permutationModuleMap cs J h (permutationModuleBasis (q := q) cs J d) =
      permutationModuleBasis (q := q') cs J d := by
  apply Subtype.ext
  simp [h]

/-- Coefficient change intertwines the action on the actual parabolic ideals. -/
@[simp]
theorem permutationModuleMap_smul (a : TypeAHeckeAlgebra R q n)
    (x : permutationModule (q := q) cs J) :
    permutationModuleMap cs J h (a • x) = map n h a • permutationModuleMap cs J h x := by
  apply Subtype.ext
  simp [smul_eq_mul]

/-- Parabolic permutation ideals commute with arbitrary scalar extension. No flatness of `S`
over `R` is required, even when a parabolic Poincaré sum vanishes after specialization. -/
noncomputable def permutationModuleBaseChangeEquiv :
    S ⊗[R] permutationModule (q := q) cs J ≃ₗ[S] permutationModule (q := q') cs J := by
  let e := ((permutationModuleBasis (q := q) cs J).baseChange S).equiv
    (permutationModuleBasis (q := q') cs J) (Equiv.refl _)
  have he : (permutationModuleMap cs J h).liftBaseChange S = e.toLinearMap := by
    apply ((permutationModuleBasis (q := q) cs J).baseChange S).ext
    intro d
    dsimp only [e, LinearEquiv.coe_toLinearMap]
    rw [Module.Basis.equiv_apply]
    simp
  exact LinearEquiv.ofBijective ((permutationModuleMap cs J h).liftBaseChange S)
    (by rw [he]; exact e.bijective)

/-- The scalar extension equivalence on pure tensors is the restricted coefficient map. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_tmul (s : S) (x : permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h (s ⊗ₜ[R] x) =
      s • permutationModuleMap cs J h x := by
  rfl

/-- The inverse equivalence on a specialized minimal-coset basis vector. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_symm_basis (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (permutationModuleBaseChangeEquiv cs J h).symm
        (permutationModuleBasis (q := q') cs J d) =
      1 ⊗ₜ[R] permutationModuleBasis (q := q) cs J d := by
  apply (permutationModuleBaseChangeEquiv cs J h).injective
  simp

end TauCeti.TypeAHeckeAlgebra
