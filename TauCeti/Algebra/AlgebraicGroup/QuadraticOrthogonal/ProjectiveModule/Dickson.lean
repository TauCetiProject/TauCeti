/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Descent
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate
public import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.LinearAlgebra.Dimension.Nontrivial
import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension.Basis

/-!
# The Dickson invariant of a quadratic form on a finite free module

Let `q` be a nondegenerate quadratic form (`QuadraticForm.IsDiscrNondegenerate`) on a finite free
module `V` of rank `2n ≥ 2` over a commutative ring `R`. This file defines the Dickson invariant
```text
D_q : O(q) → ℤ/2ℤ
```
on the orthogonal group scheme `O(q) ⊆ GL(V)`
(`TauCeti.QuadraticOrthogonal.ProjectiveModule.groupScheme`), with no assumption on `2`. Its kernel
is the special orthogonal group scheme of `q`.

The invariant is that of the matrix group scheme of `q` in a basis of `V`. It has a description
without a basis: if `e` is an isometry from `q_A` to the split form over an `R`-algebra `A`, then
`D_q(g)` is the Dickson invariant of `e g e⁻¹` for every `A`-point `g` of `O(q)`
(`dicksonMap_delta_eq_splitEvenDickson`), and `D_q` is the only homomorphism with this property
(`eq_dicksonMap_of_forall_delta_eq_splitEvenDickson`). Hence every basis of `V` gives the same
invariant, isometries preserve it, and it commutes with base change.

## Main definitions

* `TauCeti.QuadraticOrthogonal.ProjectiveModule.dicksonMap`: the coordinate morphism
  `O(ℤ/2ℤ) ⟶ O(O(q))` of the Dickson invariant.

## Main results

* `TauCeti.QuadraticOrthogonal.ProjectiveModule.dicksonMap_comp_isoOfBasis_hom`: in every basis of
  `V`, `D_q` is the Dickson invariant of the matrix group scheme.
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.dicksonMap_comp_congr_hom`: isometries preserve the
  Dickson invariant.
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.baseChangeMap_dicksonMap_comp_baseChangeIso_hom`:
  the base change of `D_q` along `R → K` is `D_{q_K}`.
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.det_eq_one_sub_two_mul_dicksonMap_delta`:
  `det = (-1)^{D_q}`, that is `det g = 1 - 2 D_q(g)`.
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.dicksonMap_delta_eq_invOf_two_mul`: when `2` is
  invertible, `D_q(g) = (1 - det g) / 2`.
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.exists_mapDomain_dicksonMap_eq_mapValue`: `D_q` is
  surjective locally for the faithfully flat topology.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: §C.2 for the Dickson invariant of a
  nondegenerate quadratic space of even rank, and Corollary C.3.2 (p. 320) for its relation with the
  determinant.
-/

public section

open CategoryTheory Matrix TensorProduct WithConv
open QuadraticForm (IsSplitting)

namespace TauCeti.QuadraticOrthogonal.ProjectiveModule

universe u v v' w t

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] {q : QuadraticForm R V}
  {V' : Type v'} [AddCommGroup V'] [Module R V'] [Module.Free R V'] [Module.Finite R V']
  {q' : QuadraticForm R V'} {n : ℕ} [NeZero n]

/-- The coordinate Hopf algebra of the constant group `ℤ/2ℤ`. -/
local notation3 "ℤ₂" => ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))

/-! ### Splittings in a basis and isometries to the split form -/

section Splitting

variable (b : Module.Basis (Fin (2 * n)) R V) {A : Type w} [CommRing A] [Algebra R A]

omit [Module.Free R V] [Module.Finite R V] [NeZero n] in
/-- An isometry `e` from `q_A` to the split form gives a splitting of the form with the coefficients
of `q` in the basis `b`: the matrix of `e` in `b`. -/
private theorem exists_isSplitting_basisRepr
    (e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n)) :
    ∃ P : GL (Fin (2 * n)) A, IsSplitting (q.basisRepr b) P ∧ ∀ x,
      splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
        e ((b.baseChange A).equivFun.symm x) := by
  obtain ⟨P, hP, h⟩ := QuadraticForm.exists_isSplitting_mulVec_eq
    (((q.scalarExtensionIsometryEquivBasisRepr b A).symm.trans e).trans
      (splitFormIsometryEquiv A n).symm)
  exact ⟨P, hP, fun x ↦ by
    rw [h, QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.trans_apply,
      QuadraticMap.IsometryEquiv.apply_symm_apply,
      QuadraticForm.scalarExtensionIsometryEquivBasisRepr_symm_apply]⟩

omit [NeZero n] in
/-- If the splitting `P` is the matrix of the isometry `e` in the basis `b`, then conjugating the
matrix of a point of `O(q)` by `P` is conjugating the point by `e`. -/
private theorem splitPointsMulEquiv_splitConj_comp_isoOfBasis_hom {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting (q.basisRepr b) P)
    (e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n))
    (he : ∀ x, splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
      e ((b.baseChange A).equivFun.symm x))
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    splitPointsMulEquiv R n A (splitConj hP (toConv (p.ofConv.comp ((isoOfBasis q b).hom.hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (q.basisRepr b) →ₐ[R]
          coordinateHopfAlgebra q)))) =
      e.orthogonalGroupCongr (pointsMulEquiv q A p) := by
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  obtain ⟨x, rfl⟩ : ∃ x, e ((b.baseChange A).equivFun.symm x) = v :=
    ⟨(b.baseChange A).equivFun (e.symm v), by
      rw [LinearEquiv.symm_apply_apply, QuadraticMap.IsometryEquiv.apply_symm_apply]⟩
  have h1 : (splitFormIsometryEquiv A n).symm (e ((b.baseChange A).equivFun.symm x)) =
      (P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x := by
    rw [← he, QuadraticMap.IsometryEquiv.symm_apply_apply]
  rw [splitPointsMulEquiv_apply, h1, coe_pointsMulEquiv_splitConj, mulVec_mulVec, ← Units.val_mul,
    inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, he,
    QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply,
    QuadraticMap.IsometryEquiv.symm_apply_apply,
    ← matrixLinearEquiv_pointsMulEquiv_comp_isoOfBasis_hom q b A p,
    Module.Basis.matrixLinearEquiv_equivFun_symm]

end Splitting

/-! ### The Dickson invariant -/

variable (hq : q.IsDiscrNondegenerate) (hV : Module.finrank R V = 2 * n)

/-- **The Dickson invariant of a nondegenerate form `q` on a finite free module** of rank
`2n ≥ 2`: the coordinate morphism `O(ℤ/2ℤ) ⟶ O(O(q))` of the homomorphism of group schemes
`D_q : O(q) → ℤ/2ℤ`. It is computed in a basis of `V`, and it does not depend on the basis
(`dicksonMap_comp_isoOfBasis_hom`). -/
noncomputable def dicksonMap : _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra q :=
  have := Module.nontrivial_of_finrank_ne_one (R := R) (M := V) (by omega)
  QuadraticOrthogonal.dicksonMap
      (hq.basisRepr (Module.finBasisOfFinrankEq R V hV)).isFlatLocallySplit ≫
    (isoOfBasis q (Module.finBasisOfFinrankEq R V hV)).hom

/-- The Dickson invariant in a basis `b`, on a point over an algebra over which `e` is an isometry
from `q` to the split form. -/
private theorem dicksonMap_basisRepr_delta_eq_splitEvenDickson
    (b : Module.Basis (Fin (2 * n)) R V) {A : Type w} [CommRing A] [Algebra R A]
    (e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n))
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    p.ofConv ((isoOfBasis q b).hom.hom ((QuadraticOrthogonal.dicksonMap
        (hq.basisRepr b).isFlatLocallySplit).hom
          (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))) =
      splitEvenDickson (e.orthogonalGroupCongr (pointsMulEquiv q A p)) := by
  obtain ⟨P, hP, he⟩ := exists_isSplitting_basisRepr b e
  rw [← splitPointsMulEquiv_splitConj_comp_isoOfBasis_hom b hP e he p]
  have h := QuadraticOrthogonal.dicksonMap_delta_eq_splitEvenDickson
    (hq.basisRepr b).isFlatLocallySplit hP (toConv (p.ofConv.comp ((isoOfBasis q b).hom.hom :
      QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (q.basisRepr b) →ₐ[R]
        coordinateHopfAlgebra q)))
  rw [ofConv_toConv, AlgHom.comp_apply] at h
  exact h

/-- **The Dickson invariant over an algebra which splits `q`**: if `e` is an isometry from `q_A` to
the split form over `A`, then for every `A`-point `g` of `O(q)` the invariant `D_q(g)`, as an
idempotent of `A`, is the Dickson invariant of the automorphism `e g e⁻¹` of the split form. -/
theorem dicksonMap_delta_eq_splitEvenDickson {A : Type w} [CommRing A] [Algebra R A]
    (e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n))
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    p.ofConv ((dicksonMap hq hV).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      splitEvenDickson (e.orthogonalGroupCongr (pointsMulEquiv q A p)) := by
  have := Module.nontrivial_of_finrank_ne_one (R := R) (M := V) (by omega)
  rw [← dicksonMap_basisRepr_delta_eq_splitEvenDickson hq (Module.finBasisOfFinrankEq R V hV) e p,
    dicksonMap, _root_.CommHopfAlgCat.comp_apply]

/-- A morphism computing the Dickson invariant of `e g e⁻¹` for every isometry `e` from `q_A` to the
split form is the Dickson invariant in the basis `b`. -/
private theorem eq_dicksonMap_basisRepr_comp_isoOfBasis_hom (b : Module.Basis (Fin (2 * n)) R V)
    (φ : _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra q)
    (hφ : ∀ (A : Type u) [CommRing A] [Algebra R A]
      (e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n))
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)),
      p.ofConv (φ.hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
        splitEvenDickson (e.orthogonalGroupCongr (pointsMulEquiv q A p))) :
    φ = QuadraticOrthogonal.dicksonMap (hq.basisRepr b).isFlatLocallySplit ≫
      (isoOfBasis q b).hom := by
  rw [← Iso.comp_inv_eq]
  refine eq_dicksonMap_of_forall_splitConj _ _ fun A _ _ P hP x ↦
    ConstantGroup.zmodTwo_point_ext R ?_
  -- the isometry from `q_A` to the split form whose matrix in `b` is `P`
  let e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n) :=
    ((q.scalarExtensionIsometryEquivBasisRepr b A).trans hP.isometryEquiv).trans
      (splitFormIsometryEquiv A n)
  have he (y : Fin (2 * n) → A) :
      splitFormIsometryEquiv A n ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ y) =
        e ((b.baseChange A).equivFun.symm y) := by
    rw [QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.trans_apply,
      QuadraticForm.scalarExtensionIsometryEquivBasisRepr_apply, LinearEquiv.apply_symm_apply,
      hP.isometryEquiv_apply]
  have h := hφ A e (toConv (x.ofConv.comp ((isoOfBasis q b).inv.hom :
    coordinateHopfAlgebra q →ₐ[R]
      QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (q.basisRepr b))))
  rw [← splitPointsMulEquiv_splitConj_comp_isoOfBasis_hom b hP e he,
    CommHopfAlgCat.toConv_comp_inv_comp_hom (isoOfBasis q b) x] at h
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, splitDicksonMap_delta, ← h,
    _root_.CommHopfAlgCat.comp_apply]
  -- Both sides are `x` applied to the image under `(isoOfBasis q b).inv` of `φ δ`.
  rfl

/-- **Characterization of the Dickson invariant**: `D_q` is the only homomorphism `O(q) → ℤ/2ℤ`
whose value on a point `g`, over any algebra with an isometry `e` from `q` to the split form, is the
Dickson invariant of `e g e⁻¹`. -/
theorem eq_dicksonMap_of_forall_delta_eq_splitEvenDickson
    (φ : _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra q)
    (hφ : ∀ (A : Type u) [CommRing A] [Algebra R A]
      (e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n))
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)),
      p.ofConv (φ.hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
        splitEvenDickson (e.orthogonalGroupCongr (pointsMulEquiv q A p))) :
    φ = dicksonMap hq hV :=
  have := Module.nontrivial_of_finrank_ne_one (R := R) (M := V) (by omega)
  eq_dicksonMap_basisRepr_comp_isoOfBasis_hom hq (Module.finBasisOfFinrankEq R V hV) φ hφ

/-- **The Dickson invariant in a basis**: for every basis `b` of `V`, the comparison of `O(q)` with
the matrix group scheme of the form with the coefficients of `q` in `b` identifies the Dickson
invariants. -/
@[reassoc]
theorem dicksonMap_comp_isoOfBasis_hom (b : Module.Basis (Fin (2 * n)) R V) :
    QuadraticOrthogonal.dicksonMap (hq.basisRepr b).isFlatLocallySplit ≫ (isoOfBasis q b).hom =
      dicksonMap hq hV :=
  eq_dicksonMap_of_forall_delta_eq_splitEvenDickson hq hV _ fun A _ _ e p ↦ by
    rw [_root_.CommHopfAlgCat.comp_apply]
    exact dicksonMap_basisRepr_delta_eq_splitEvenDickson hq b e p

/-- **Isometries preserve the Dickson invariant**: transport of orthogonal group schemes along an
isometry `e : q ≃ q'` carries `D_q` to `D_{q'}`. -/
@[reassoc]
theorem dicksonMap_comp_congr_hom (hq' : q'.IsDiscrNondegenerate)
    (hV' : Module.finrank R V' = 2 * n) (e : q.IsometryEquiv q') :
    dicksonMap hq hV ≫ (congr e).hom = dicksonMap hq' hV' :=
  eq_dicksonMap_of_forall_delta_eq_splitEvenDickson hq' hV' _ fun A _ _ f p ↦ by
    rw [_root_.CommHopfAlgCat.comp_apply,
      ← orthogonalGroupCongr_pointsMulEquiv_comp_congr_hom e A p, ← MulEquiv.trans_apply,
      ← QuadraticMap.IsometryEquiv.orthogonalGroupCongr_trans]
    have h := dicksonMap_delta_eq_splitEvenDickson hq hV ((e.scalarExtension A).trans f)
      (toConv (p.ofConv.comp ((congr e).hom.hom :
        coordinateHopfAlgebra q →ₐ[R] coordinateHopfAlgebra q')))
    rw [ofConv_toConv, AlgHom.comp_apply] at h
    exact h

/-! ### Determinant, kernel and local surjectivity -/

section Points

variable {A : Type w} [CommRing A] [Algebra R A]
  (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A))

/-- **`det = (-1)^{D_q}` on `O(q)`**: the determinant of a point `g` of `O(q)` with values in any
`R`-algebra is `1 - 2 D_q(g)`. Nothing is assumed of `2`. -/
theorem det_eq_one_sub_two_mul_dicksonMap_delta :
    LinearMap.det ((pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) :
        (A ⊗[R] V) →ₗ[A] (A ⊗[R] V)) =
      1 - 2 * p.ofConv
        ((dicksonMap hq hV).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) := by
  have := Module.nontrivial_of_finrank_ne_one (R := R) (M := V) (by omega)
  let b := Module.finBasisOfFinrankEq R V hV
  rw [← dicksonMap_comp_isoOfBasis_hom hq hV b, _root_.CommHopfAlgCat.comp_apply,
    ← matrixLinearEquiv_pointsMulEquiv_comp_isoOfBasis_hom q b A p,
    ← LinearMap.det_toMatrix (b.baseChange A), Module.Basis.toMatrix_matrixLinearEquiv]
  exact QuadraticOrthogonal.det_eq_one_sub_two_mul_dicksonMap_delta
    (hq.basisRepr b).isFlatLocallySplit _

/-- **When `2` is invertible, `D_q` is determined by `det`**: `D_q(g) = (1 - det g) / 2`. -/
theorem dicksonMap_delta_eq_invOf_two_mul [Invertible (2 : A)] :
    p.ofConv ((dicksonMap hq hV).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      ⅟2 * (1 - LinearMap.det ((pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) :
        (A ⊗[R] V) →ₗ[A] (A ⊗[R] V))) := by
  rw [det_eq_one_sub_two_mul_dicksonMap_delta hq hV, sub_sub_cancel, invOf_mul_cancel_left']

/-- A point of `O(q)` lies in the kernel of `D_q` exactly when its Dickson invariant is `0`. -/
theorem mapDomain_dicksonMap_eq_one_iff :
    BialgHom.mapDomain (A := A) (dicksonMap hq hV).hom p = 1 ↔
      p.ofConv ((dicksonMap hq hV).hom
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) = 0 := by
  rw [ConstantGroup.zmodTwo_point_eq_one_iff, BialgHom.mapDomain_apply_apply]

omit p in
/-- **`D_q` is surjective for the faithfully flat topology**: every point `x` of `ℤ/2ℤ` with values
in an `R`-algebra `A` is, over some faithfully flat `A`-algebra, a value of `D_q`. -/
theorem exists_mapDomain_dicksonMap_eq_mapValue (x : WithConv (ℤ₂ →ₐ[R] A)) :
    ∃ (B : Type max u w) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra A B)
      (_ : IsScalarTower R A B) (_ : Module.FaithfullyFlat A B)
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R B)),
      BialgHom.mapDomain (A := B) (dicksonMap hq hV).hom p =
        AlgHom.mapValue (H := ℤ₂) (IsScalarTower.toAlgHom R A B) x := by
  have := Module.nontrivial_of_finrank_ne_one (R := R) (M := V) (by omega)
  let b := Module.finBasisOfFinrankEq R V hV
  obtain ⟨B, _, _, _, _, _, p, hp⟩ :=
    QuadraticOrthogonal.exists_mapDomain_dicksonMap_eq_mapValue
      (hq.basisRepr b).isFlatLocallySplit x
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    toConv (p.ofConv.comp ((isoOfBasis q b).inv.hom : coordinateHopfAlgebra q →ₐ[R]
      QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (q.basisRepr b))), ?_⟩
  rw [← hp, (Iso.eq_comp_inv _).mpr (dicksonMap_comp_isoOfBasis_hom hq hV b)]
  refine WithConv.ofConv_injective (AlgHom.ext fun y ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, ofConv_toConv, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom]

end Points

/-! ### Base change -/

section BaseChange

variable (K : Type max u t) [CommRing K] [Algebra R K]

/-- **Base change of the Dickson invariant**: the base-change isomorphisms of `O(q)` and of the
constant group `ℤ/2ℤ` along `R → K` carry the scalar extension of `D_q` to `D_{q_K}`. The hypothesis
`hK` holds whenever `K` is nontrivial (`Module.finrank_baseChange`); over the trivial ring every
finite module has rank `1`. -/
@[reassoc]
theorem baseChangeMap_dicksonMap_comp_baseChangeIso_hom
    (hK : Module.finrank K (K ⊗[R] V) = 2 * n) :
    CommHopfAlgCat.baseChangeMap (K := K) (dicksonMap hq hV) ≫
        (baseChangeIso.{u, v, t} q K).hom =
      (_root_.CommHopfAlgCat.isoMk (ConstantGroup.baseChangeCoordinateBialgEquiv R K
          (Multiplicative (ZMod 2)))).hom ≫ dicksonMap (hq.scalarExtension K) hK := by
  rw [← Iso.inv_comp_eq]
  refine eq_dicksonMap_of_forall_delta_eq_splitEvenDickson (hq.scalarExtension K) hK _
    fun A _ _ e p ↦ ?_
  let _ : Algebra R A := Algebra.compHom A (algebraMap R K)
  have : IsScalarTower R K A := .of_algebraMap_eq fun _ ↦ rfl
  -- `p₀` is the point of `O(q)` to which `p` restricts.
  let p₀ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
    (A := coordinateHopfAlgebra q) (R := A)).symm
    (toConv (p.ofConv.comp ((baseChangeIso.{u, v, t} q K).hom.hom :
      CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q) →ₐ[K]
        coordinateHopfAlgebra (q.scalarExtension K))))
  have hp₀ := dicksonMap_delta_eq_splitEvenDickson hq hV
    ((QuadraticForm.cancelScalarExtension K A q).symm.trans e) p₀
  rw [pointsMulEquiv_comp_baseChangeIso_hom, QuadraticMap.IsometryEquiv.orthogonalGroupCongr_trans,
    MulEquiv.trans_apply, ← QuadraticMap.IsometryEquiv.orthogonalGroupCongr_symm,
    MulEquiv.symm_apply_apply] at hp₀
  rw [← hp₀, _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, BialgHom.comp_apply,
    _root_.CommHopfAlgCat.isoMk_inv, _root_.CommHopfAlgCat.hom_ofHom (BialgEquiv.toBialgHom _),
    BialgEquiv.coe_toBialgHom,
    ConstantGroup.baseChangeCoordinateBialgEquiv_symm_delta,
    CommHopfAlgCat.baseChangeMap_apply_tmul, AlgHom.baseChangePointsMulEquiv_symm_apply,
    ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom]

/-- **The Dickson invariant of a point is unchanged by base change of the coefficient ring**: a
point of `O(q_K)` and the point of `O(q)` it restricts to have the same Dickson invariant. -/
theorem dicksonMap_delta_baseChangePointsMulEquiv_symm
    (hK : Module.finrank K (K ⊗[R] V) = 2 * n) {A : Type w} [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra (q.scalarExtension K))
      (CommAlgCat.of K A)) :
    ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra q) (R := A)).symm
        (toConv (p.ofConv.comp ((baseChangeIso.{u, v, t} q K).hom.hom :
          CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q) →ₐ[K]
            coordinateHopfAlgebra (q.scalarExtension K))))).ofConv
        ((dicksonMap hq hV).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      p.ofConv ((dicksonMap (hq.scalarExtension K) hK).hom
        (ConstantGroup.delta K (Multiplicative (ZMod 2)) τ)) := by
  have hd := DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom
    (baseChangeMap_dicksonMap_comp_baseChangeIso_hom.{u, v, t} hq hV K hK))
    (1 ⊗ₜ[R] ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)
  rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
    _root_.CommHopfAlgCat.isoMk_hom, _root_.CommHopfAlgCat.hom_ofHom, BialgEquiv.coe_toBialgHom,
    ConstantGroup.baseChangeCoordinateBialgEquiv_one_tmul_delta] at hd
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, ofConv_toConv, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, hd]

end BaseChange

end TauCeti.QuadraticOrthogonal.ProjectiveModule
