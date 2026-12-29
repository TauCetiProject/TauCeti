/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Lid

/-!
# Weil restriction of representations

Let `B` be a commutative `A`-algebra that is finitely generated and projective as an `A`-module,
`G = Spec H` an affine group scheme over `B`, and `M` a representation of `G`, that is, an
`H`-comodule over `B`. Regarding `M` as an `A`-module gives a representation of the Weil
restriction `Res_{B/A} G = Spec (WeilRestriction A B H)` over `A`
(`TauCeti.Algebra.WeilRestriction.comodule`): a point of `Res_{B/A} G` over an `A`-algebra `T` is a
point of `G` over `B ⊗[A] T` (`TauCeti.Algebra.WeilRestriction.homEquiv`), and it acts on
`T ⊗[A] M`, identified with `(B ⊗[A] T) ⊗[B] M` by `(b ⊗ t) ⊗ m ↦ t ⊗ b • m`
(`TensorProduct.cancelBaseChangeLeft`), as that point of `G` acts on `M`.

The comodule is built by corestricting the coaction of `M` along the universal point
`H → B ⊗[A] WeilRestriction A B H`, which is a bialgebra map over `B`
(`TauCeti.Algebra.WeilRestriction.universalPointBialgHom`), and then restricting scalars from the
`B`-coalgebra `B ⊗[A] WeilRestriction A B H` to the `A`-coalgebra `WeilRestriction A B H`
(`TauCeti.Comodule.restrictScalars`).

For a number field `F` and the standard representation `F⁴` of `GSp₄` over `F`, this is the
representation of `Res_{F/ℚ} GSp₄` on the underlying `ℚ`-vector space of `F⁴` in which Boxer,
Calegari, Gee and Pilloni test adelic neatness of levels of `GSp₄` over `F`.

## Main definitions

* `TauCeti.Algebra.WeilRestriction.comodule`: the Weil restriction of a representation.
* `TauCeti.Algebra.WeilRestriction.lsmulHom`: multiplication by an element of `B`, as an
  endomorphism of the Weil restriction of a representation.

## Main results

* `TauCeti.Algebra.WeilRestriction.comodule_coact_apply`: its coaction is the coaction of `M`
  pushed through the universal point, with the extended coefficients cancelled.
* `TauCeti.Algebra.WeilRestriction.cancelBaseChangeLeft_endOfPoint`: a point `g` of
  `Res_{B/A} G` over `T` acts on `T ⊗[A] M ≃ (B ⊗[A] T) ⊗[B] M` as the point
  `WeilRestriction.homEquiv A B H T g` of `G` over `B ⊗[A] T` acts on `M`.
* `TauCeti.Algebra.WeilRestriction.basePointsRepresentation_comodule`: a rational point of
  `Res_{B/A} G`, that is, a point of `G(B)` (`WeilRestriction.basePointsMulEquiv`), acts on `M` by
  the original action.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §A.5.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS 134 (2021), Definition 3.2.1 and Lemma 7.8.3.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {A B H : Type*} [CommRing A] [CommRing B] [CommRing H] [Algebra A B]
  [Module.Finite A B] [Module.Projective A B]

section Bialgebra

variable [Bialgebra B H]

section Comodule

variable (M : Type*) [AddCommMonoid M] [Module A M] [Module B M] [IsScalarTower A B M]
  [Comodule B H M]

variable (A B H) in
/-- **The Weil restriction of a representation.** A representation `M` of `G = Spec H` over `B`,
regarded as an `A`-module, is a representation of `Res_{B/A} G`: a point of `Res_{B/A} G` over
`T` is a point of `G` over `B ⊗[A] T`, and it acts on `T ⊗[A] M ≃ (B ⊗[A] T) ⊗[B] M`
(`WeilRestriction.cancelBaseChangeLeft_endOfPoint`). The coaction corestricts the coaction of `M`
along the universal point `H → B ⊗[A] WeilRestriction A B H` and cancels the extended
coefficients (`WeilRestriction.comodule_coact_apply`). For a number field `F` and the standard
representation `F⁴` of `GSp₄`, this is the representation of `Res_{F/ℚ} GSp₄` on the underlying
`ℚ`-vector space of `F⁴`. -/
@[instance_reducible]
noncomputable def comodule : Comodule A (WeilRestriction A B H) M :=
  letI := Comodule.Corestrict (R := B) (C := H) (M := M) (universalPointBialgHom A B H).toCoalgHom
  Comodule.restrictScalars (R := A) (A := B) (C := WeilRestriction A B H) (M := M)

/-- The coaction of the Weil restriction of `M` pushes the coaction of `M` through the universal
point and cancels the extended coefficients along
`M ⊗[B] (B ⊗[A] WeilRestriction A B H) ≃ M ⊗[A] WeilRestriction A B H`. -/
theorem comodule_coact_apply (m : M) :
    (comodule A B H M).coact m =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B B M (WeilRestriction A B H)
        (LinearMap.lTensor M (universalPoint A B H).toLinearMap
          (Comodule.coact (R := B) (C := H) m)) := by
  let _ := Comodule.Corestrict (R := B) (C := H) (M := M) (universalPointBialgHom A B H).toCoalgHom
  rw [comodule, Comodule.restrictScalars_coact, Comodule.restrictScalarsCoact_apply,
    Comodule.corestrict_coact_apply, universalPointBialgHom_toLinearMap, LinearMap.lTensor_def]

variable (A H) in
/-- Multiplication by `b : B` is an endomorphism of the Weil restriction of `M`: the points of
`Res_{B/A} G` act `B`-linearly on `M`. -/
noncomputable def lsmulHom (b : B) :
    letI := comodule A B H M
    Comodule.Hom A (WeilRestriction A B H) M M :=
  letI := comodule A B H M
  { Algebra.lsmul A A M b with
    map_coact := LinearMap.ext fun m ↦ by
      have h (z : M ⊗[A] WeilRestriction A B H) :
          TensorProduct.map (Algebra.lsmul A A M b) LinearMap.id z = b • z :=
        (TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor b z).symm
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h, comodule_coact_apply, Algebra.lsmul_coe,
        comodule_coact_apply, map_smul, map_smul, map_smul] }

variable (A H) in
/-- The linear map underlying `lsmulHom A H M b` is multiplication by `b`. -/
@[simp]
theorem lsmulHom_toLinearMap (b : B) :
    letI := comodule A B H M
    (lsmulHom A H M b).toLinearMap = Algebra.lsmul A A M b :=
  (rfl)

variable (A H) in
/-- `lsmulHom A H M b` sends `m` to `b • m`. -/
@[simp]
theorem lsmulHom_apply (b : B) (m : M) :
    letI := comodule A B H M
    lsmulHom A H M b m = b • m :=
  (rfl)

variable {M} {T : Type*} [CommRing T] [Algebra A T]

omit [Comodule B H M] in
/-- The pure-tensor computation behind `WeilRestriction.cancelBaseChangeLeft_endOfPoint`, with an
arbitrary element `z` of `M ⊗[B] H` in place of the coaction of a vector. -/
private theorem smul_comm_lTensor_cancelBaseChange (g : WeilRestriction A B H →ₐ[A] T) (t : T)
    (z : M ⊗[B] H) :
    t • TensorProduct.comm A M T (LinearMap.lTensor M g.toLinearMap
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B M (WeilRestriction A B H)
          (LinearMap.lTensor M (universalPoint A B H).toLinearMap z))) =
      TensorProduct.cancelBaseChangeLeft A B T M (((1 : B) ⊗ₜ[A] t) •
        TensorProduct.comm B M (B ⊗[A] T)
          (LinearMap.lTensor M (homEquiv A B H T g).toLinearMap z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul m h =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, homEquiv_apply,
      AlgHom.comp_apply, TensorProduct.comm_tmul]
    induction universalPoint A B H h using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
        smul_add, hx, hy]
    | tmul b w =>
      simp [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

/-- **Points of the Weil restriction act through the original representation.** Under the
comparison `(B ⊗[A] T) ⊗[B] M ≃ T ⊗[A] M`, `(b ⊗ t) ⊗ m ↦ t ⊗ b • m`
(`TensorProduct.cancelBaseChangeLeft`), a point `g` of `Res_{B/A} G` over `T` acts on the Weil
restriction of `M` as the point `WeilRestriction.homEquiv A B H T g` of `G` over `B ⊗[A] T` acts
on `M`. -/
theorem cancelBaseChangeLeft_endOfPoint (g : WeilRestriction A B H →ₐ[A] T)
    (x : (B ⊗[A] T) ⊗[B] M) :
    letI := comodule A B H M
    TensorProduct.cancelBaseChangeLeft A B T M (Comodule.endOfPoint M (homEquiv A B H T g) x) =
      Comodule.endOfPoint M g (TensorProduct.cancelBaseChangeLeft A B T M x) := by
  let _ := comodule A B H M
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y m =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
    | tmul b t =>
      -- move the scalar `b` onto the vector
      have hb : (b ⊗ₜ[A] t) ⊗ₜ[B] m = ((1 : B) ⊗ₜ[A] t) ⊗ₜ[B] (b • m) := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, TensorProduct.cancelBaseChangeLeft_tmul, one_smul, Comodule.endOfPoint_tmul,
        Comodule.endOfPoint_tmul, comodule_coact_apply, smul_comm_lTensor_cancelBaseChange]

end Comodule

end Bialgebra

section HopfAlgebra

variable [HopfAlgebra B H] (M : Type*) [AddCommMonoid M] [Module A M] [Module B M]
  [IsScalarTower A B M] [Comodule B H M]

/-- **Rational points of the Weil restriction act by the original action.** A point `g` of
`Res_{B/A} G` with values in `A` acts on the Weil restriction of `M` as the corresponding point
`WeilRestriction.basePointsMulEquiv A B H g ∈ G(B)` acts on `M`. -/
theorem basePointsRepresentation_comodule (g : WithConv (WeilRestriction A B H →ₐ[A] A))
    (m : M) :
    letI := comodule A B H M
    Comodule.basePointsRepresentation M g m =
      Comodule.basePointsRepresentation M (basePointsMulEquiv A B H g) m := by
  let _ := comodule A B H M
  have h1 : (1 : A) ⊗ₜ[A] m =
      TensorProduct.cancelBaseChangeLeft A B A M (((1 : B) ⊗ₜ[A] (1 : A)) ⊗ₜ[B] m) := by
    rw [TensorProduct.cancelBaseChangeLeft_tmul, one_smul]
  have h2 : (1 : B) ⊗ₜ[B] m = LinearMap.rTensor M
      (Algebra.TensorProduct.rid A B B).toAlgHom.toLinearMap
      (((1 : B) ⊗ₜ[A] (1 : A)) ⊗ₜ[B] m) := by
    simp
  have hg : (basePointsMulEquiv A B H g).ofConv =
      (Algebra.TensorProduct.rid A B B).toAlgHom.comp (homEquiv A B H A g.ofConv) := by
    ext h
    simp
  rw [Comodule.basePointsRepresentation_apply, Comodule.basePointsRepresentation_apply, h1,
    ← cancelBaseChangeLeft_endOfPoint, TensorProduct.lid_cancelBaseChangeLeft, h2, hg]
  exact congrArg (TensorProduct.lid B M) (LinearMap.congr_fun
    (Comodule.rTensor_comp_endOfPoint M (Algebra.TensorProduct.rid A B B).toAlgHom
      (homEquiv A B H A g.ofConv)) _)

end HopfAlgebra

end TauCeti.Algebra.WeilRestriction
