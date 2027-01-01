/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.RingTheory.PiTensorProduct.Equiv
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LocallyConstant
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Tuples in the semidirect product with a finite constant group

Let a finite group `Q` act on a commutative Hopf algebra `H` over a commutative ring `R` by
`ρ : Q →* Aut H`, and let `J = Spec H ⋊ Q_R` be the semidirect product. The coordinate algebra of
`J^ι` is the product over `s : ι → Q` of the coordinate algebras of `(Spec H)^ι`. The value of a
function at a tuple of pairs in `H(A) ⋊ Q` is a value of one component.

A pair in `H(A) ⋊ Q` gives a point of `J` in `A`, but not each point of `J` has this form if the
spectrum of `A` is not connected. The invariance of a function on `Jⁿ` under conjugation by `Spec H`
can still be tested on tuples of pairs: it is sufficient to compare values in local rings, and there
each point of `J` comes from a pair.

## Main definitions

* `TauCeti.ConstantGroup.tupleCoordinateAlgEquiv`: the coordinate algebra of `J^ι` as a product.

## Main results

* `TauCeti.ConstantGroup.tupleEval_semidirectPoint`: the value of a function at a tuple of pairs.
* `TauCeti.ConstantGroup.mem_tupleInvariantsAlong_coordinateInl_iff`: the invariance of a function
  on `Jⁿ` can be tested on tuples of pairs.
-/

public section

noncomputable section

open CategoryTheory PiTensorProduct TensorProduct WithConv
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

universe u

namespace TauCeti.ConstantGroup

variable {R : Type u} [CommRing R] {Q : Type u} [Finite Q] [Group Q]
  {H : _root_.CommHopfAlgCat.{u} R} (ρ : Q →* Aut H)

section Evaluation

variable (ι : Type*) [Finite ι]

/-- The coordinate algebra of `(Spec H ⋊ Q_R)^ι` is the product over `s : ι → Q` of the coordinate
algebras of `(Spec H)^ι`. The component at `s` is the restriction to the part of `(Spec H ⋊ Q_R)^ι`
over `s`. -/
def tupleCoordinateAlgEquiv :
    (⨂[R] _ : ι, (action ρ).coordinateHopfAlgebra) ≃ₐ[R] ((ι → Q) → ⨂[R] _ : ι, H) :=
  (congrAlgEquiv fun _ ↦ semidirectProductAlgEquiv ρ).trans (piAlgEquiv R fun _ _ ↦ H)

/-- The component at `s` of a pure tensor is the pure tensor of the components at `s i`. -/
theorem tupleCoordinateAlgEquiv_tprod (f : ι → (action ρ).coordinateHopfAlgebra) (s : ι → Q) :
    tupleCoordinateAlgEquiv ρ ι (tprod R f) s =
      tprod R fun i ↦ semidirectProductAlgEquiv ρ (f i) (s i) := by
  simp [tupleCoordinateAlgEquiv]

variable {ι : Type*} [Fintype ι] {A : Type u} [CommRing A] [Algebra R A]

/-- The value of a function on `(Spec H ⋊ Q_R)^ι` at a tuple of pairs in `H(A) ⋊ Q` is the value of
its component at the tuple of the coordinates in `Q`. -/
theorem tupleEval_semidirectPoint (x : ι → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q)
    (f : ⨂[R] _ : ι, (action ρ).coordinateHopfAlgebra) :
    tupleEval (fun i ↦ semidirectPoint ρ A (x i)) f =
      tupleEval (fun i ↦ (x i).left) (tupleCoordinateAlgEquiv ρ ι f fun i ↦ (x i).right) := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    rw [map_smul, map_smul, Pi.smul_apply, map_smul, tupleCoordinateAlgEquiv_tprod, tupleEval_tprod,
      tupleEval_tprod]
    simp only [ofConv_semidirectPoint_apply]
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]

end Evaluation

section Invariance

variable {n : ℕ} {f : ⨂[R] _ : Fin n, (action ρ).coordinateHopfAlgebra}

private theorem tupleEval_conj_of_forall
    (hf : ∀ (A : Type u) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
      (x : Fin n → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q),
      tupleEval (fun i ↦ semidirectPoint ρ A (MulAut.conj (SemidirectProduct.inl g) (x i))) f =
        tupleEval (fun i ↦ semidirectPoint ρ A (x i)) f)
    {S : Type u} [CommRing S] [Algebra R S] (g : WithConv (H →ₐ[R] S))
    (x : Fin n → WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] S)) :
    tupleEval (fun i ↦ BialgHom.mapDomain (action ρ).coordinateInl.hom g * x i *
      (BialgHom.mapDomain (action ρ).coordinateInl.hom g)⁻¹) f = tupleEval x f := by
  refine MaximalSpectrum.toPiLocalization_injective S (funext fun P ↦ ?_)
  rw [MaximalSpectrum.toPiLocalization_apply_apply, MaximalSpectrum.toPiLocalization_apply_apply,
    ← IsScalarTower.toAlgHom_apply R S, ← IsScalarTower.toAlgHom_apply R S]
  choose y hy using fun i ↦ semidirectPoint_surjective ρ
    (AlgHom.mapValue (IsScalarTower.toAlgHom R S (Localization.AtPrime P.asIdeal)) (x i))
  simp only [map_tupleEval, map_mul, map_inv, ← BialgHom.mapDomain_mapValue_apply, ← hy,
    ← semidirectPoint_conj_inl]
  exact hf _ _ y

/-- A function on `(Spec H ⋊ Q_R)ⁿ` is invariant under conjugation by `Spec H` exactly when, for
each commutative `R`-algebra `A`, its values at the tuples of points that come from pairs in
`H(A) ⋊ Q` do not change under conjugation by `H(A)`. -/
theorem mem_tupleInvariantsAlong_coordinateInl_iff :
    f ∈ (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n) ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
        (x : Fin n → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q),
        tupleEval (fun i ↦ semidirectPoint ρ A (MulAut.conj (SemidirectProduct.inl g) (x i))) f =
          tupleEval (fun i ↦ semidirectPoint ρ A (x i)) f := by
  refine ⟨fun hf A _ _ g x ↦ ?_, fun hf ↦ mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ ?_⟩
  · simpa only [semidirectPoint_conj_inl] using tupleEval_conj_mapDomain hf g _
  · -- A commutative semiring that is an algebra over the ring `R` is a ring.
    let _ : CommRing S := (algebraMap R S).commSemiringToCommRing
    exact tupleEval_conj_of_forall ρ hf g x

end Invariance

end TauCeti.ConstantGroup
