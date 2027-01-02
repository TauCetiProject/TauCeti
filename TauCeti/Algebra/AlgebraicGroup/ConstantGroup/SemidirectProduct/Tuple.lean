/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Coaction
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.RingTheory.PiTensorProduct.Equiv
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LocallyConstant
import TauCeti.GroupTheory.SemidirectProduct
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
* `MonoidHom.tupleCoordinateAlgEquiv_symm_single_mem_tupleInvariantsAlong`: a function on
  `(Spec H)ⁿ` that is invariant under simultaneous conjugation, extended by zero to `Jⁿ`, is
  invariant under conjugation by `Spec H`.
* `MonoidHom.tprod_semidirectProductAlgEquiv_symm_single_mem_tupleInvariantsAlong`: the case of one
  conjugation-invariant function on `Spec H`.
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

/-- A function `F` on `(Spec H)ⁿ` that is invariant under simultaneous conjugation, extended by
zero to the other components of `(Spec H ⋊ Q_R)ⁿ`, is invariant under conjugation by the normal
factor. -/
theorem _root_.MonoidHom.tupleCoordinateAlgEquiv_symm_single_mem_tupleInvariantsAlong
    [DecidableEq Q] {F : ⨂[R] _ : Fin n, H} (hF : F ∈ tupleInvariants R H (Fin n)) :
    (tupleCoordinateAlgEquiv ρ (Fin n)).symm (Pi.single 1 F) ∈
      (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n) := by
  refine (mem_tupleInvariantsAlong_coordinateInl_iff ρ).mpr fun A _ _ g x ↦ ?_
  simp only [tupleEval_semidirectPoint, AlgEquiv.apply_symm_apply,
    SemidirectProduct.conj_inl_right]
  obtain hx | hx := eq_or_ne (fun i ↦ (x i).right) 1
  · have h : ∀ i, (x i).right = 1 := congrFun hx
    rw [hx, Pi.single_eq_same]
    simp only [SemidirectProduct.conj_inl_left, h, map_one, MulAut.one_apply]
    exact tupleEval_conj hF g _
  · simp only [Pi.single_eq_of_ne hx, map_zero]

/-- A conjugation-invariant function `f` on the normal factor, extended by zero to the other
components, is invariant under conjugation by the normal factor. -/
theorem _root_.MonoidHom.tprod_semidirectProductAlgEquiv_symm_single_mem_tupleInvariantsAlong
    [DecidableEq Q] {f : H} (hf : f ∈ conjugationInvariants R H) :
    (tprod R fun _ : Fin 1 ↦ (semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) ∈
      (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin 1) := by
  have hF : (tprod R fun _ : Fin 1 ↦ f) ∈ tupleInvariants R H (Fin 1) :=
    mem_tupleInvariants_iff.mpr fun S _ _ g x ↦ by
      simpa only [tupleEval_tprod, Fin.prod_univ_one] using
        conjugationInvariants_apply_conj hf g (x 0)
  have h : (tprod R fun _ : Fin 1 ↦ (semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) =
      (tupleCoordinateAlgEquiv ρ (Fin 1)).symm (Pi.single 1 (tprod R fun _ ↦ f)) := by
    refine (AlgEquiv.eq_symm_apply _).mpr (funext fun s ↦ ?_)
    rw [tupleCoordinateAlgEquiv_tprod]
    simp only [AlgEquiv.apply_symm_apply]
    obtain hs | hs := eq_or_ne s 1
    · simp only [hs, Pi.one_apply, Pi.single_eq_same]
    · have h0 : s 0 ≠ 1 := fun h0 ↦
        hs (funext fun i ↦ by rw [Subsingleton.elim i 0, h0, Pi.one_apply])
      rw [Pi.single_eq_of_ne hs]
      exact (PiTensorProduct.tprod R).map_coord_zero 0 (Pi.single_eq_of_ne h0 _)
  rw [h]
  exact ρ.tupleCoordinateAlgEquiv_symm_single_mem_tupleInvariantsAlong hF

variable {A : Type u} [CommRing A] [Algebra R A]

/-- At each point `y` of `Spec H ⋊ Q_R`, conjugation by the normal factor does not change the value
of a conjugation-invariant function `f` on the normal factor, extended by zero. -/
theorem _root_.MonoidHom.ofConv_conj_semidirectProductAlgEquiv_symm_single_of_mem
    [DecidableEq Q] {f : H} (hf : f ∈ conjugationInvariants R H) (h : WithConv (H →ₐ[R] A))
    (y : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)) :
    (BialgHom.mapDomain (action ρ).coordinateInl.hom h * y *
        (BialgHom.mapDomain (action ρ).coordinateInl.hom h)⁻¹).ofConv
          ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) =
      y.ofConv ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) := by
  simpa only [tupleEval_tprod, Fin.prod_univ_one] using tupleEval_conj_mapDomain
    (ρ.tprod_semidirectProductAlgEquiv_symm_single_mem_tupleInvariantsAlong hf) h fun _ ↦ y

/-- If `H` is cocommutative, conjugation by the normal factor does not change the value of any
function `f` on the normal factor, extended by zero to the other components. -/
@[simp↓]
theorem _root_.MonoidHom.ofConv_conj_semidirectProductAlgEquiv_symm_single
    [DecidableEq Q] [Coalgebra.IsCocomm R H] (h : WithConv (H →ₐ[R] A))
    (y : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)) (f : H) :
    (BialgHom.mapDomain (action ρ).coordinateInl.hom h * y *
        (BialgHom.mapDomain (action ρ).coordinateInl.hom h)⁻¹).ofConv
          ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) =
      y.ofConv ((semidirectProductAlgEquiv ρ).symm (Pi.single 1 f)) :=
  ρ.ofConv_conj_semidirectProductAlgEquiv_symm_single_of_mem
    (by rw [conjugationInvariants_eq_classFunctions, classFunctions_eq_top]; trivial) h y

end Invariance

end TauCeti.ConstantGroup
