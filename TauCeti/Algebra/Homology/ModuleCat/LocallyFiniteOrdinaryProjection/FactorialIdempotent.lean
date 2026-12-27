/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import TauCeti.Algebra.Homology.ModuleCat.LocallyFiniteOrdinaryProjection
public import TauCeti.RingTheory.AdicCompletion.FactorialPower
import TauCeti.Algebra.Homology.ModuleCat.FiniteHom
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Finiteness.Cardinality

/-!
# The degreewise ordinary projector as a factorial idempotent

Let `R` be a noetherian ring, `I` an ideal of `R` with `R` `I`-adically complete and every
`R ⧸ I ^ n` finite, and let `C` be a complex of finite `R`-modules, for any complex shape, with
only finitely many nonzero terms. Its algebras of chain endomorphisms and of endomorphisms in the
homotopy category are then finite `R`-algebras, so every endomorphism `t` in either algebra has a
factorial idempotent `e_t = lim_n t ^ n !` (`Ideal.factorialIdempotent`).

For a chain endomorphism `T` of `C`, this file shows that the degreewise ordinary projector `e_T`
(`HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection`), whose component in degree `i` is
the pointwise limit of the factorial powers of `T_i`, is already the factorial idempotent of `T`
among chain endomorphisms: the factorial powers converge to it in `End C`, not only pointwise in
each degree. Its class in the homotopy category is therefore the factorial idempotent of the class
of `T`, so the latter is computed from any chain representative.

## Main results

* `HomologicalComplex.Hom.IsLocallyFinite.factorialIdempotent_eq_ordinaryProjection`: the
  degreewise ordinary projector of a chain endomorphism is its factorial idempotent among chain
  endomorphisms.
* `HomologicalComplex.Hom.IsLocallyFinite.quotient_map_ordinaryProjection`: its class in the
  homotopy category is the factorial idempotent of the class of `T`.

## References

* C. Khare and J. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139
  (2017), §2.4.
-/

public section

open CategoryTheory Filter Limits

universe v u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R} [IsAdicComplete I R]
  {ι : Type*} {c : ComplexShape ι}

namespace HomologicalComplex.Hom.IsLocallyFinite

variable [∀ n, Finite (R ⧸ I ^ n)] {C : HomologicalComplex (ModuleCat.{v} R) c}
  [∀ i, Module.Finite R (C.X i)] [∀ i, IsAdicComplete I (C.X i)] {T : C ⟶ C}
  (hT : T.IsLocallyFinite I)

/-- On a complex of finite modules over an `I`-adically complete noetherian ring, with finitely
many nonzero terms, the degreewise ordinary projector of a chain endomorphism `T` is the factorial
idempotent of `T` in the finite algebra of chain endomorphisms: the factorial powers `T ^ m !`
converge to it `I`-adically in `End C`, not only pointwise in each degree. -/
theorem factorialIdempotent_eq_ordinaryProjection (hC : {i | ¬IsZero (C.X i)}.Finite) :
    I.factorialIdempotent (End.of T) = End.of hT.ordinaryProjection := by
  have := isNoetherian_hom (D := C) hC
  have : Module.Finite R (End C) := .equiv End.linearEquiv.symm
  have : IsAdicComplete I (End C) := .of_finite I _
  refine End.ext (hom_ext _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  dsimp only
  rw [ordinaryProjection_f]
  -- In degree `i`, both sides are the `I`-adic limit of `T_i ^ m ! x`.
  refine ((hT.isLocallyFinite_f i).ordinaryProjection_apply_eq_of_eventually_sub_mem
    fun n ↦ ?_).symm
  filter_upwards
    [Ideal.eventually_pow_factorial_sub_factorialIdempotent_mem (I := I) (End.of T) n] with m hm
  -- Evaluation at `x` in degree `i` is `R`-linear on chain endomorphisms.
  let ev : End C →ₗ[R] C.X i :=
    { toFun e := (e.asHom.f i).hom x
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  simpa [ev, moduleCat_pow_f] using Submodule.smul_top_le_comap_smul_top (I ^ n) ev hm

/-- On a complex of finite modules over an `I`-adically complete noetherian ring, with finitely
many nonzero terms, the class in the homotopy category of the degreewise ordinary projector of a
chain endomorphism `T` is the factorial idempotent `lim_m t ^ m !` of the class `t` of `T`. -/
theorem quotient_map_ordinaryProjection (hC : {i | ¬IsZero (C.X i)}.Finite) :
    (HomotopyCategory.quotient (ModuleCat.{v} R) c).map hT.ordinaryProjection =
      (I.factorialIdempotent
        (End.of ((HomotopyCategory.quotient (ModuleCat.{v} R) c).map T))).asHom := by
  let K := HomotopyCategory.quotient (ModuleCat.{v} R) c
  have := isNoetherian_hom (D := C) hC
  have : Module.Finite R (End C) := .equiv End.linearEquiv.symm
  have : IsAdicComplete I (End C) := .of_finite I _
  have := HomotopyCategory.isNoetherian_hom (D := C) hC
  have : Module.Finite R (End (K.obj C)) := .equiv End.linearEquiv.symm
  have : IsAdicComplete I (End (K.obj C)) := .of_finite I _
  have hK : K.mapEndAlgHom R C (End.of T) = End.of (K.map T) :=
    End.ext (K.mapEndAlgHom_asHom R C _)
  rw [← hK, ← (K.mapEndAlgHom R C).map_factorialIdempotent,
    hT.factorialIdempotent_eq_ordinaryProjection hC, Functor.mapEndAlgHom_asHom]

end HomologicalComplex.Hom.IsLocallyFinite
