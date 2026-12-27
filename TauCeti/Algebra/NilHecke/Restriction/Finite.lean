/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.GradedSimple
public import TauCeti.Algebra.NilHecke.Restriction.Quotient

/-!
# Finiteness of graded simple parabolic nilHecke modules

Every graded simple module over two nilHecke blocks is annihilated by their parabolic
coinvariant ideal. Thus its action factors through the full endomorphism algebra of the
outer coinvariant module. A nonzero homogeneous vector generates the module, so the finite
rank of this central reduction makes the module finite over the coefficient ring.

These statements hold over every commutative ring and include empty blocks. They supply
the finiteness input for classifying the graded simples as shifts of the outer coinvariants.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for simple modules and parabolic restriction.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open CategoryTheory
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] {n m : ℕ}

/-- The parabolic coinvariant ideal annihilates every graded simple module over the two
nilHecke blocks, without any finiteness hypothesis on the module. -/
theorem parabolicCoinvariantIdeal_le_annihilator
    (M : GradedModuleCat.{u} (tensorProductGrading R n m).piece) [Simple M] :
    parabolicCoinvariantIdeal R n m ≤
      Module.annihilator (NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m) M := by
  have h := (parabolicCoinvariantIdeal_le_iff (J := TwoSidedIdeal.ker
    (Algebra.lsmul R R M (A := NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m)))).2
    ⟨fun p hp hzero ↦ by
      apply (TwoSidedIdeal.mem_ker _).mpr
      exact LinearMap.ext (polynomialMap_tmul_one_smul_eq_zero_of_simple M hp hzero),
    fun p hp hzero ↦ by
      apply (TwoSidedIdeal.mem_ker _).mpr
      exact LinearMap.ext (one_tmul_polynomialMap_smul_eq_zero_of_simple M hp hzero)⟩
  intro a ha
  exact Module.mem_annihilator.mpr fun x ↦
    LinearMap.congr_fun ((TwoSidedIdeal.mem_ker _).mp (h ha)) x

/-- Every graded simple module over two nilHecke blocks is finite over the coefficient
ring. In particular it is finite-dimensional over a field. -/
theorem finite_of_simple_tensorProduct
    (M : GradedModuleCat.{u} (tensorProductGrading R n m).piece) [Simple M] :
    Module.Finite R M := by
  classical
  rcases subsingleton_or_nontrivial M with hM | hM
  · infer_instance
  obtain ⟨d, x, hx, hne⟩ := GradedModuleCat.exists_ne_zero_mem_piece M
  have hspan := GradedModuleCat.span_singleton_eq_top hx hne
  let f := (LinearMap.toSpanSingleton
    (NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m) M x).restrictScalars R
  let g := (parabolicCoinvariantIdeal R n m).restrictScalars R |>.liftQ f (by
    intro a ha
    exact Module.mem_annihilator.mp (parabolicCoinvariantIdeal_le_annihilator M ha) x)
  have hg : Function.Surjective g := by
    intro y
    have hy : y ∈ Submodule.span (NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m) {x} := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨Submodule.Quotient.mk a, ha⟩
  have : Module.Finite R
      ((NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m) ⧸
        parabolicCoinvariantIdeal R n m) :=
    Module.Finite.equiv (parabolicCoinvariantQuotientEquivEnd R n m).symm.toLinearEquiv
  have : Module.Finite R
      ((NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R m) ⧸
        (parabolicCoinvariantIdeal R n m).restrictScalars R) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv R
      (parabolicCoinvariantIdeal R n m)).symm
  exact Module.Finite.of_surjective g hg

end TauCeti.NilHeckeAlgebra
