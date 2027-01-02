/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.Representation.ScalarExtension
public import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
public import TauCeti.LinearAlgebra.JordanChevalley.ScalarExtension
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.Coalgebra.Subcomodule.PointsAction
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Semisimple points of a Hopf algebra

Let `H` be a Hopf algebra over a commutative semiring `k` and let `K` be a field equipped with a
`k`-algebra structure. A `K`-valued point `g : WithConv (H →ₐ[k] K)` acts on the scalar extension
of every finitely generated `H`-comodule. This file calls `g` **semisimple** when every one of those
linear automorphisms is semisimple. The `WithConv` wrapper supplies the convolution group
structure from the antipode of `H`; all group operations in the closure API below refer to that
convolution law.

For the commutative coordinate Hopf algebra of an affine group scheme, taking `K` to be an
algebraic closure of `k` gives the representation-theoretic definition of a geometric semisimple
element. Semisimple points contain the identity and are closed under inverses and integer powers.
Products of commuting semisimple points are semisimple over a perfect field, and semisimplicity is
invariant under conjugation.

## Main declarations

* `TauCeti.HopfAlgebra.IsSemisimplePoint`: a point acts semisimply in every finitely generated
  comodule.
* `TauCeti.HopfAlgebra.isSemisimplePoint_iff_forall_isSemisimple_endOfPoint`: the equivalent
  formulation using the underlying comodule action endomorphisms.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.isSemisimple_endOfPoint_of_finite`: a semisimple point
  acts semisimply on the scalar extension of every finitely generated comodule, in any universe.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.isSemisimple_endOfPoint`: over a projective Hopf
  algebra, a semisimple point acts semisimply on the scalar extension of every comodule.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.isSemisimple_basePointsRepresentation`: a semisimple
  base-valued point acts semisimply on every comodule over a field.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.inv`, `.mul_of_commute`, and `.zpow`: closure under
  inversion, commuting products, and integer powers.
* `TauCeti.HopfAlgebra.isSemisimplePoint_pow_iff`: a power with exponent nonzero in `K` is
  semisimple exactly when the point is.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.mapDomain`: precomposition by a bialgebra morphism
  preserves semisimple points.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.mapValue`: postcomposition into a larger field preserves
  semisimple points when the source field is perfect.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.of_mapValue`: a point is semisimple if it is so after
  postcomposition into a larger field.
* `TauCeti.HopfAlgebra.isSemisimplePoint_mapValue_iff`: so postcomposition into a larger field
  preserves and detects semisimple points when the source field is perfect.
* `TauCeti.HopfAlgebra.isSemisimplePoint_mapDomain_iff`: invariance of point semisimplicity under
  bialgebra isomorphisms.
* `TauCeti.HopfAlgebra.isSemisimplePoint_pointsMulEquiv_iff`: over a perfect field, a point of a
  product affine group is semisimple if and only if both component points are semisimple.
* `TauCeti.HopfAlgebra.isSemisimplePoint_conj_iff`,
  `TauCeti.HopfAlgebra.isSemisimplePoint_iff_of_isConj`: invariance under conjugation.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.

This supplies the intrinsic semisimple-element predicate used for the Jordan decomposition. It uses
the representation--comodule dictionary.
-/

public section

open LinearMap WithConv
open scoped TensorProduct

namespace TauCeti

namespace HopfAlgebra

universe u v w x

variable {k : Type u} {H : Type v} {K : Type x}
variable [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H] [Field K] [Algebra k K]

/-- A point `g : WithConv (H →ₐ[k] K)` of a Hopf algebra is semisimple when it acts by a
semisimple linear automorphism on the scalar extension of every finitely generated comodule. The
point type carries the convolution group structure supplied by the antipode of `H`, and the closure
properties below use this group law.

When `H` is the commutative coordinate Hopf algebra of an affine group over `k` and `K` is an
algebraic closure, this is the standard representation-theoretic definition of a geometric
semisimple element. -/
def IsSemisimplePoint (g : WithConv (H →ₐ[k] K)) : Prop :=
  ∀ M : FGComoduleCat.{u, v, u} k H,
    GeneralLinearGroup.IsSemisimple
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g))

/-- A point is semisimple exactly when it acts semisimply on each finitely generated comodule. -/
theorem isSemisimplePoint_def (g : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint g ↔ ∀ M : FGComoduleCat.{u, v, u} k H,
      GeneralLinearGroup.IsSemisimple
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g)) :=
  Iff.rfl

section MapDomain

variable {H₁ : Type v} {H₂ : Type w}
variable [Semiring H₁] [Semiring H₂]
variable [_root_.HopfAlgebra k H₁] [_root_.HopfAlgebra k H₂]

/-- Precomposition by a bialgebra morphism preserves semisimple points. For commutative coordinate
Hopf algebras, this says that a homomorphism of affine groups sends semisimple points to semisimple
points. -/
theorem IsSemisimplePoint.mapDomain {g : WithConv (H₂ →ₐ[k] K)}
    (hg : IsSemisimplePoint g) (φ : H₁ →ₐc[k] H₂) :
    IsSemisimplePoint (BialgHom.mapDomain φ g) := by
  rw [isSemisimplePoint_def] at hg ⊢
  intro M
  rw [← Comodule.pointsAction_corestrict_obj φ M g]
  exact hg ((FGComoduleCat.corestrict φ.toCoalgHom).obj M)

/-- Semisimplicity of points is invariant under precomposition by a bialgebra isomorphism. -/
theorem isSemisimplePoint_mapDomain_iff
    (e : H₁ ≃ₐc[k] H₂) (g : WithConv (H₂ →ₐ[k] K)) :
    IsSemisimplePoint (BialgHom.mapDomain e.toBialgHom g) ↔ IsSemisimplePoint g := by
  constructor
  · intro hg
    have h := hg.mapDomain e.symm.toBialgHom
    have he : BialgHom.mapDomain e.symm.toBialgHom
        (BialgHom.mapDomain e.toBialgHom g) = g := by
      rw [← BialgEquiv.mapDomainMulEquiv_symm_apply e, ← BialgEquiv.mapDomainMulEquiv_apply e]
      exact (BialgEquiv.mapDomainMulEquiv (A := K) e).left_inv g
    rwa [he] at h
  · intro hg
    exact hg.mapDomain e.toBialgHom

end MapDomain

section MapValue

variable {L : Type w} [Field L] [Algebra k L] [PerfectField K]

/-- A semisimple point remains semisimple after postcomposition with a morphism out of a perfect
value field. -/
theorem IsSemisimplePoint.mapValue {g : WithConv (H →ₐ[k] K)}
    (hg : IsSemisimplePoint g) (f : K →ₐ[k] L) :
    IsSemisimplePoint (AlgHom.mapValue (H := H) f g) := by
  rw [isSemisimplePoint_def] at hg ⊢
  intro M
  have haction :
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (Comodule.pointsAction M (AlgHom.mapValue (H := H) f g)) =
        Module.End.mapValueGL f
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g)) := by
    apply Units.ext
    calc
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
          (Comodule.pointsAction M (AlgHom.mapValue (H := H) f g)) :
            Module.End L (L ⊗[k] M)) =
          Comodule.endOfPoint M (AlgHom.mapValue (H := H) f g).ofConv :=
        Comodule.pointsAction_toLinearMap M _
      _ = LinearMap.mapValue f (Comodule.endOfPoint M g.ofConv) := by
        apply LinearMap.eq_mapValue
        simpa only [AlgHom.mapValue_apply, WithConv.ofConv_toConv] using
          (Comodule.rTensor_comp_endOfPoint (M : Type u) f g.ofConv).symm
      _ = (Module.End.mapValueGL f
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g)) :
            Module.End L (L ⊗[k] M)) := by
        rw [Module.End.mapValueGL_coe]
        congr 1
        exact (Comodule.pointsAction_toLinearMap M g).symm
  rw [haction]
  exact (hg M).mapValue (R := k) (V := (M : Type u)) f

end MapValue

private theorem isSemisimple_pointAction_iff_endOfPoint
    (g : WithConv (H →ₐ[k] K)) (M : FGComoduleCat.{u, v, u} k H) :
    GeneralLinearGroup.IsSemisimple
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g)) ↔
      Module.End.IsSemisimple (Comodule.endOfPoint M g.ofConv) := by
  rw [GeneralLinearGroup.isSemisimple_def]
  rw [← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap]
  have haction :
      LinearMap.GeneralLinearGroup.generalLinearEquiv K _
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g)) =
        Comodule.pointsAction M g :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _).apply_symm_apply _
  rw [haction]
  simp only [Comodule.pointsAction_toLinearMap]

/-- A point is semisimple exactly when each underlying point-action endomorphism is
semisimple. -/
theorem isSemisimplePoint_iff_forall_isSemisimple_endOfPoint
    (g : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint g ↔
      ∀ M : FGComoduleCat.{u, v, u} k H,
        Module.End.IsSemisimple (Comodule.endOfPoint M g.ofConv) := by
  constructor
  · intro h M
    exact (isSemisimple_pointAction_iff_endOfPoint g M).mp (h M)
  · intro h M
    exact (isSemisimple_pointAction_iff_endOfPoint g M).mpr (h M)

section ValueField

variable {L : Type w} [Field L] [Algebra k L]

/-- **Semisimplicity descends along an extension of value fields**: a point with values in `K` is
semisimple if it is semisimple as a point with values in an extension `L` of `K`. -/
theorem IsSemisimplePoint.of_mapValue {g : WithConv (H →ₐ[k] K)} (f : K →ₐ[k] L)
    (hg : IsSemisimplePoint (AlgHom.mapValue f g)) : IsSemisimplePoint g := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq' f.comp_algebraMap.symm
  rw [isSemisimplePoint_iff_forall_isSemisimple_endOfPoint] at hg ⊢
  intro M
  refine Module.End.IsSemisimple.of_baseChange L ?_
  refine (LinearEquiv.isSemisimple_iff _ (Comodule.endOfPoint M (AlgHom.mapValue f g).ofConv)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k K L L M) ?_).mpr (hg M)
  -- The structure map of the algebra structure given by `f` is `f`.
  have hf : IsScalarTower.toAlgHom k K L = f := AlgHom.ext fun _ ↦ rfl
  exact LinearMap.ext fun z ↦ by
    simpa [hf] using Comodule.cancelBaseChange_baseChange_endOfPoint (A' := L) (V := M) g.ofConv z

/-- Over a perfect value field, a point is semisimple exactly when it is semisimple as a point with
values in an extension field. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` rewrites the left-hand side. The simp form is
-- `isSemisimplePoint_toConv_comp_iff`.
theorem isSemisimplePoint_mapValue_iff [PerfectField K] (f : K →ₐ[k] L)
    (g : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint (AlgHom.mapValue f g) ↔ IsSemisimplePoint g :=
  ⟨.of_mapValue f, fun hg ↦ hg.mapValue f⟩

/-- The simp form of `isSemisimplePoint_mapValue_iff`: over a perfect value field, composition with
a homomorphism to an extension field preserves and reflects semisimplicity of a point. -/
@[simp]
theorem isSemisimplePoint_toConv_comp_iff [PerfectField K] (f : K →ₐ[k] L) (g : H →ₐ[k] K) :
    IsSemisimplePoint (toConv (f.comp g)) ↔ IsSemisimplePoint (toConv g) := by
  rw [← isSemisimplePoint_mapValue_iff f, AlgHom.mapValue_apply, ofConv_toConv]

end ValueField

/-- A semisimple point acts semisimply on the scalar extension of every finitely generated
comodule, in any universe. This needs no hypothesis on the Hopf algebra;
`IsSemisimplePoint.isSemisimple_endOfPoint` treats all comodules when `H` is projective. -/
theorem IsSemisimplePoint.isSemisimple_endOfPoint_of_finite
    {g : WithConv (H →ₐ[k] K)} (hg : IsSemisimplePoint g) (M : Type w) [AddCommMonoid M]
    [Module k M] [Module.Finite k M] [Comodule k H M] :
    Module.End.IsSemisimple (Comodule.endOfPoint M g.ofConv) := by
  -- A finitely generated module has a copy in the universe of the base.
  have : Small.{u} M := Module.Finite.small k M
  have he := Comodule.baseChange_comp_endOfPoint (Comodule.toShrink k H M) g.ofConv
  rw [Comodule.toShrink_toLinearMap] at he
  exact (LinearEquiv.isSemisimple_iff _ (Comodule.endOfPoint (Shrink.{u} M) g.ofConv)
    ((Shrink.linearEquiv k M).symm.baseChange k K _ _) he).2
    ((isSemisimplePoint_iff_forall_isSemisimple_endOfPoint g).1 hg
      (FGComoduleCat.of (R := k) (C := H) (Shrink.{u} M)))

/-- A semisimple point of a Hopf algebra that is projective as a module acts semisimply on the
scalar extension of every comodule, not only of the finitely generated ones: the comodule is the
union of its finitely generated subcomodules. -/
theorem IsSemisimplePoint.isSemisimple_endOfPoint [Module.Projective k H]
    {g : WithConv (H →ₐ[k] K)} (hg : IsSemisimplePoint g) (M : Type w) [AddCommMonoid M]
    [Module k M] [Comodule k H M] :
    Module.End.IsSemisimple (Comodule.endOfPoint M g.ofConv) :=
  Comodule.isSemisimple_endOfPoint_of_forall_finite g.ofConv fun N _ ↦
    have : Module.Finite k N := Module.Finite.equiv N.toSubmoduleEquiv.symm
    hg.isSemisimple_endOfPoint_of_finite N

/-- The action of a base-valued point on `k ⊗[k] M` is semisimple exactly when its action on the
original comodule `M` is semisimple. -/
theorem isSemisimple_endOfPoint_iff_basePointsRepresentation
    {k : Type u} [Field k] {H : Type v} [Semiring H] [HopfAlgebra k H]
    {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]
    (g : WithConv (H →ₐ[k] k)) :
    Module.End.IsSemisimple (Comodule.endOfPoint M g.ofConv) ↔
      Module.End.IsSemisimple (Comodule.basePointsRepresentation (H := H) M g) :=
  LinearEquiv.isSemisimple_iff _ _ (TensorProduct.lid k M)
    (LinearMap.ext (Comodule.lid_endOfPoint g))

/-- The scalar-extended action of a base-valued point is semisimple exactly when its action
on the original comodule is semisimple. -/
theorem isSemisimple_pointsAction_iff_basePointsRepresentation
    {k : Type u} [Field k] {H : Type v} [Semiring H] [HopfAlgebra k H]
    (g : WithConv (H →ₐ[k] k)) (M : FGComoduleCat.{u, v, u} k H) :
    GeneralLinearGroup.IsSemisimple
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g)) ↔
      Module.End.IsSemisimple (Comodule.basePointsRepresentation (H := H) M g) :=
  (isSemisimple_pointAction_iff_endOfPoint g M).trans
    (isSemisimple_endOfPoint_iff_basePointsRepresentation g)

/-- The identity point is semisimple. -/
@[simp]
theorem isSemisimplePoint_one :
    IsSemisimplePoint (1 : WithConv (H →ₐ[k] K)) := by
  intro M
  rw [map_one]
  exact GeneralLinearGroup.isSemisimple_one

/-- The inverse of a semisimple point is semisimple. -/
theorem IsSemisimplePoint.inv {g : WithConv (H →ₐ[k] K)}
    (hg : IsSemisimplePoint g) : IsSemisimplePoint g⁻¹ := by
  intro M
  have haction :
      LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g⁻¹) =
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (Comodule.pointsAction M g))⁻¹ := by
    rw [map_inv, LinearMap.GeneralLinearGroup.ofLinearEquiv_inv]
  rw [haction]
  exact (hg M).inv

/-- A point is semisimple if and only if its inverse is semisimple. -/
@[simp]
theorem isSemisimplePoint_inv_iff (g : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint g⁻¹ ↔ IsSemisimplePoint g := by
  constructor
  · intro hg
    have := hg.inv
    rwa [inv_inv] at this
  · exact IsSemisimplePoint.inv

/-- Every natural power of a semisimple point is semisimple. -/
theorem IsSemisimplePoint.pow {g : WithConv (H →ₐ[k] K)}
    (hg : IsSemisimplePoint g) (n : ℕ) : IsSemisimplePoint (g ^ n) := by
  intro M
  rw [map_pow, LinearMap.GeneralLinearGroup.ofLinearEquiv_pow]
  exact (hg M).pow n

/-- Every integer power of a semisimple point is semisimple. -/
theorem IsSemisimplePoint.zpow {g : WithConv (H →ₐ[k] K)}
    (hg : IsSemisimplePoint g) (n : ℤ) : IsSemisimplePoint (g ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hg.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hg.pow n.succ).inv

/-- A power `g ^ n` with `n` nonzero in the value field is semisimple exactly when `g` is. -/
theorem isSemisimplePoint_pow_iff {n : ℕ} (hn : (n : K) ≠ 0) (g : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint (g ^ n) ↔ IsSemisimplePoint g := by
  simp only [isSemisimplePoint_def, map_pow, LinearMap.GeneralLinearGroup.ofLinearEquiv_pow,
    GeneralLinearGroup.isSemisimple_pow_iff hn]

/-- Semisimplicity of points is invariant under conjugation. -/
@[simp]
theorem isSemisimplePoint_conj_iff (g h : WithConv (H →ₐ[k] K)) :
    IsSemisimplePoint (h * g * h⁻¹) ↔ IsSemisimplePoint g := by
  unfold IsSemisimplePoint
  simp only [map_mul, map_inv,
    LinearMap.GeneralLinearGroup.ofLinearEquiv_mul,
    LinearMap.GeneralLinearGroup.ofLinearEquiv_inv,
    GeneralLinearGroup.isSemisimple_conj_iff]

/-- Semisimplicity of a point only depends on its conjugacy class. -/
theorem isSemisimplePoint_iff_of_isConj {g h : WithConv (H →ₐ[k] K)} (hc : IsConj g h) :
    IsSemisimplePoint g ↔ IsSemisimplePoint h := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 hc
  exact (isSemisimplePoint_conj_iff g c).symm

section PerfectField

variable [PerfectField K]

/-- The product of two commuting semisimple points is semisimple. -/
theorem IsSemisimplePoint.mul_of_commute {g h : WithConv (H →ₐ[k] K)}
    (hg : IsSemisimplePoint g) (hh : IsSemisimplePoint h)
    (hcomm : Commute g h) : IsSemisimplePoint (g * h) := by
  intro M
  rw [map_mul, LinearMap.GeneralLinearGroup.ofLinearEquiv_mul]
  apply (hg M).mul_of_commute (hh M)
  exact (LinearMap.GeneralLinearGroup.commute_ofLinearEquiv_iff _ _).2
    (hcomm.map (Comodule.pointsAction M))

end PerfectField

section Product

variable {H₁ H₂ : Type v} [CommSemiring H₁] [CommSemiring H₂]
variable [_root_.HopfAlgebra k H₁] [_root_.HopfAlgebra k H₂] [PerfectField K]

/-- Over a perfect field, a point of a product affine group is semisimple exactly when both factor
points are semisimple. -/
@[simp]
theorem isSemisimplePoint_pointsMulEquiv_iff
    (g : WithConv ((H₁ ⊗[k] H₂) →ₐ[k] K)) :
    IsSemisimplePoint g ↔
      IsSemisimplePoint (AffineGroup.Product.pointsMulEquiv g).1 ∧
        IsSemisimplePoint (AffineGroup.Product.pointsMulEquiv g).2 := by
  constructor
  · intro hg
    rw [AffineGroup.Product.pointsMulEquiv_apply]
    exact ⟨hg.mapDomain Bialgebra.TensorProduct.includeLeft,
      hg.mapDomain Bialgebra.TensorProduct.includeRight⟩
  · rintro ⟨hleft, hright⟩
    rw [AffineGroup.Product.pointsMulEquiv_apply] at hleft hright
    have h := AffineGroup.Product.mapDomain_projectLeft_mul_projectRight
      (BialgHom.id k (H₁ ⊗[k] H₂)) g
    rw [BialgHom.mapDomain_id, MonoidHom.id_apply] at h
    rw [← h]
    exact (hleft.mapDomain _).mul_of_commute (hright.mapDomain _)
      (AffineGroup.Product.commute_mapDomain_projectLeft_projectRight _ _ _)

end Product

end HopfAlgebra

namespace HopfAlgebra.IsSemisimplePoint

universe u v w

variable {k : Type u} {H : Type v} {M : Type w}
variable [Field k] [Semiring H] [_root_.HopfAlgebra k H]
variable [AddCommGroup M] [Module k M] [Comodule k H M]

/-- A semisimple base-valued point acts by a semisimple operator on every comodule over a field,
since the comodule is the union of its finite-dimensional subcomodules. -/
theorem isSemisimple_basePointsRepresentation {g : WithConv (H →ₐ[k] k)}
    (hg : IsSemisimplePoint g) :
    (Comodule.basePointsRepresentation (R := k) (H := H) M g).IsSemisimple :=
  have : Module.Projective k H :=
    let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
    inferInstance
  (isSemisimple_endOfPoint_iff_basePointsRepresentation g).1 (hg.isSemisimple_endOfPoint M)

/-- The eigenspaces of a semisimple point over an algebraically closed field span every
comodule. -/
theorem iSup_eigenspace_basePointsRepresentation_eq_top [IsAlgClosed k]
    {g : WithConv (H →ₐ[k] k)} (hg : IsSemisimplePoint g) :
    ⨆ μ : k, (Comodule.basePointsRepresentation M g).eigenspace μ = ⊤ :=
  (Module.End.IsSemisimple.iSup_maxGenEigenspace_eq_top_iff
    (hg.isSemisimple_basePointsRepresentation (M := M))).mp
      (Comodule.isLocallyFinite_basePointsRepresentation g).iSup_maxGenEigenspace_eq_top

end HopfAlgebra.IsSemisimplePoint

end TauCeti
