/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Closed immersions into a general linear group

A choice of matrix coordinates for an affine group consists of a dimension and a surjection
from the coordinate algebra of the corresponding general linear group. The same coordinates
work over all coefficient algebras. A flat affine group scheme of finite type over a Dedekind
domain, in particular an affine group of finite type over a field, admits such a choice by the
regular comodule construction in `Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective`.

The point maps are injective and natural in the coefficient algebra. Over a topological ring
they are embeddings for the point topology, with closed image if the ring is T1. The matrices of the
points are those at which the regular functions vanishing on the closed subgroup vanish
(`ClosedImmersion.mem_range_onPoints_iff`).

The general linear group itself has the identity as closed immersion (`ClosedImmersion.id`). A Hopf
ideal of the coordinate algebra of `GLₙ` gives the closed immersion of the subgroup that it cuts out
(`ClosedImmersion.ofHopfIdeal`).

A closed immersion can be restricted along a further closed immersion
(`ClosedImmersion.compSurjective`) and extended to a larger base ring
(`ClosedImmersion.baseChange`). Neither operation changes the matrix of a point. A change of basis
(`ClosedImmersion.conj`) conjugates it.
-/

public section

noncomputable section

open CategoryTheory Matrix TensorProduct Topology WithConv
open scoped MatrixGroups

namespace TauCeti.GeneralLinear

/-- A closed immersion into a general linear group, given contravariantly in coordinates. -/
structure ClosedImmersion (k H : Type*) [CommRing k] [Semiring H] [Bialgebra k H] where
  /-- The dimension of the matrix representation. -/
  dim : ℕ
  /-- Pullback of regular functions along the representation. -/
  coord : coordinateHopfAlgebra k dim →ₐc[k] H
  /-- Surjectivity on coordinates expresses the closed immersion condition. -/
  surjective : Function.Surjective coord

namespace ClosedImmersion

/-- Every flat affine group scheme of finite type over a Dedekind domain admits a closed immersion
into some general linear group. In particular this holds for every affine group of finite type over
a field. The regular comodule supplies the matrix representation. -/
instance instNonemptyOfFiniteType {k H : Type*} [CommRing k] [IsDedekindDomain k] [CommSemiring H]
    [HopfAlgebra k H] [Module.Flat k H] [Algebra.FiniteType k H] :
    Nonempty (ClosedImmersion k H) := by
  let : CommRing H := (algebraMap k H).commSemiringToCommRing
  obtain ⟨n, f, hf⟩ :=
    Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective (k := k) (H := H)
  exact ⟨⟨n, f, hf⟩⟩

/-- The identity of `GLₙ`, as a closed immersion into a general linear group. The definition is
exposed because the type of its matrices depends on its dimension. -/
@[expose, simps]
def id (k : Type*) [CommRing k] (n : ℕ) :
    ClosedImmersion k (coordinateHopfAlgebra k n) where
  dim := n
  coord := .id k _
  surjective := Function.surjective_id

/-- The closed immersion into `GLₙ` of the closed subgroup cut out by a Hopf ideal `I`. It is
reducible so that its matrices, which have size `(ofHopfIdeal I).dim`, are matrices of size `n` for
`rw` and `simp`. -/
abbrev ofHopfIdeal {k : Type*} [CommRing k] {n : ℕ} (I : HopfIdeal k (coordinateHopfAlgebra k n)) :
    ClosedImmersion k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) I) where
  dim := n
  coord := (CommHopfAlgCat.mkQuotient _ I).hom
  surjective := CommHopfAlgCat.mkQuotient_surjective _ _

section Constructions

variable {k H H' : Type*} [CommRing k] [Semiring H] [Bialgebra k H] [Semiring H'] [Bialgebra k H']
  (e : ClosedImmersion k H)

include e in
/-- An affine group with a closed immersion into a general linear group is of finite type. -/
theorem finiteType : Algebra.FiniteType k H :=
  .of_surjective (e.coord : coordinateHopfAlgebra k e.dim →ₐ[k] H) e.surjective

/-- The restriction of a closed immersion into a general linear group along a closed immersion of
affine groups, given by a surjection `f` of coordinate algebras. The definition is exposed because
the type of its matrices depends on its dimension. -/
@[expose, simps]
def compSurjective (f : H →ₐc[k] H') (hf : Function.Surjective f) : ClosedImmersion k H' where
  dim := e.dim
  coord := f.comp e.coord
  surjective := by simpa using hf.comp e.surjective

variable (K : Type*) [CommRing K] [Algebra k K]

/-- The base change of a closed immersion into a general linear group: the scalar extension of
`Spec H → GLₙ` to `K`, followed by the identification of the scalar extension of `GLₙ` with `GLₙ`
over `K`. The definition is exposed because the type of its matrices depends on its dimension. -/
@[expose, simps dim]
def baseChange : ClosedImmersion K (K ⊗[k] H) where
  dim := e.dim
  coord := (_root_.Bialgebra.TensorProduct.map (.id K K) e.coord).comp
    (coordinateHopfAlgebraBaseChangeBialgEquiv k K e.dim).symm.toBialgHom
  surjective := by
    have h : Function.Surjective (_root_.Bialgebra.TensorProduct.map (.id K K) e.coord) := by
      rw [BialgHom.coe_tensorProduct_map_id]
      exact LinearMap.lTensor_surjective K e.surjective
    exact h.comp (coordinateHopfAlgebraBaseChangeBialgEquiv k K e.dim).symm.surjective

/-- The coordinates of a base change are the base changes of the coordinates. -/
@[simp]
theorem baseChange_coord_coordinateHopfAlgebraBaseChangeBialgEquiv_tmul
    (s : K) (a : coordinateHopfAlgebra k e.dim) :
    (e.baseChange K).coord (coordinateHopfAlgebraBaseChangeBialgEquiv k K e.dim (s ⊗ₜ[k] a)) =
      s ⊗ₜ[k] e.coord a := by
  have h := (coordinateHopfAlgebraBaseChangeBialgEquiv k K e.dim).symm_apply_apply (s ⊗ₜ[k] a)
  -- By definition `(e.baseChange K).coord` is the inverse of the equivalence followed by
  -- `id ⊗ e.coord`, and `(e.baseChange K).dim` is `e.dim`. As the dimension occurs in the type of
  -- `coord`, this is not a rewrite, and `h` is applied up to these definitions.
  refine (congrArg (_root_.Bialgebra.TensorProduct.map (.id K K) e.coord) h).trans ?_
  simp

/-- The coordinates of a base change on an entry of the generic matrix. The entries are written in
the form to which `genericMatrix_apply` simplifies them, so that `simp` can use this lemma after
`ClosedImmersion.onPoints_apply`. -/
@[simp]
theorem baseChange_coord_X (i j : Fin (e.baseChange K).dim) :
    (e.baseChange K).coord (coordinateHopfAlgebraAlgEquiv K (e.baseChange K).dim
        (coordinateRingMap K (e.baseChange K).dim (MvPolynomial.X (i, j)))) =
      1 ⊗ₜ[k] e.coord (coordinateHopfAlgebraAlgEquiv k e.dim
        (coordinateRingMap k e.dim (MvPolynomial.X (i, j)))) :=
  -- The dimension of `e.baseChange K` is `e.dim` by definition, so the formula for the base change
  -- of a coordinate, which is about `GL` of size `e.dim`, applies to the entry `(i, j)`.
  (congrArg _ (coordinateHopfAlgebraBaseChangeBialgEquiv_one_tmul_X k K e.dim i j)).symm.trans
    (e.baseChange_coord_coordinateHopfAlgebraBaseChangeBialgEquiv_tmul K 1 _)

end Constructions

variable {k H : Type*} [CommRing k] [Semiring H] [Bialgebra k H]
  (e : ClosedImmersion k H) (R : Type*) [CommRing R] [Algebra k R]

/-- The monoid homomorphism on points with values in a commutative algebra. -/
def onPoints : WithConv (H →ₐ[k] R) →* GL (Fin e.dim) R :=
  (pointsMulEquiv e.dim).toMonoidHom.comp (BialgHom.mapDomain e.coord)

/-- Evaluate the pullback of the universal matrix at a point. -/
theorem onPoints_eq (x : WithConv (H →ₐ[k] R)) :
    e.onPoints R x = pointsMulEquiv e.dim (BialgHom.mapDomain e.coord x) :=
  (rfl)

/-- The identity closed immersion of `GLₙ` takes a point to its matrix. -/
@[simp]
theorem onPoints_id (n : ℕ) (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] R)) :
    (ClosedImmersion.id k n).onPoints R x = pointsMulEquiv n x :=
  -- The dimension of `ClosedImmersion.id k n` is `n` by definition. As it occurs in the type of the
  -- coordinates, this is not a rewrite.
  (onPoints_eq _ R x).trans
    (congrArg (pointsMulEquiv n) (DFunLike.congr_fun BialgHom.mapDomain_id x))

/-- Evaluating an arbitrary regular function on the matrix recovers the original
point evaluated on its pullback. -/
@[simp]
theorem generalLinearToPoint_onPoints (x : WithConv (H →ₐ[k] R)) :
    generalLinearToPoint (R := k) e.dim (e.onPoints R x) =
      toConv (x.ofConv.comp (e.coord : _ →ₐ[k] H)) := by
  rw [onPoints_eq, pointsMulEquiv_apply, generalLinearToPoint_pointToGeneralLinear,
    BialgHom.mapDomain_apply]

/-- The point map is injective over every coefficient algebra. -/
theorem onPoints_injective : Function.Injective (e.onPoints R) :=
  (pointsMulEquiv e.dim).injective.comp
    (BialgHom.mapDomain_injective_of_surjective e.coord e.surjective)

variable {R} in
/-- **The equations of a closed subgroup.** An invertible matrix is the matrix of a point of
`Spec H` exactly when the regular functions on `GLₙ` that vanish on `Spec H` vanish at it. -/
theorem mem_range_onPoints_iff {g : GL (Fin e.dim) R} :
    g ∈ Set.range (e.onPoints R) ↔
      ∀ a, e.coord a = 0 → (generalLinearToPoint (R := k) e.dim g).ofConv a = 0 := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨x, rfl⟩ a ha
    rw [generalLinearToPoint_onPoints, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom, ha,
      map_zero]
  · let : Ring H := Algebra.semiringToRing k
    obtain ⟨y, hy⟩ := (Set.ext_iff.1 (AlgHom.range_comp_right_of_surjective (R := R)
      (e.coord : coordinateHopfAlgebra k e.dim →ₐ[k] H) e.surjective) _).2 fun a ha ↦
        hg a (by simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom, BialgHom.coe_toAlgHom] using ha)
    refine ⟨toConv y, (pointsMulEquiv (R := k) e.dim).symm.injective ?_⟩
    rw [pointsMulEquiv_symm_apply, pointsMulEquiv_symm_apply, generalLinearToPoint_onPoints,
      ofConv_toConv]
    exact congrArg toConv hy

/-- The matrices of the points of the closed subgroup cut out by a Hopf ideal. -/
@[simp]
theorem range_onPoints_ofHopfIdeal {k : Type*} [CommRing k] {n : ℕ}
    (I : HopfIdeal k (coordinateHopfAlgebra k n)) (R : Type*) [CommRing R] [Algebra k R] :
    ((ofHopfIdeal I).onPoints R).range = hopfIdealPointsSubgroup n I R := by
  ext g
  rw [← SetLike.mem_coe, MonoidHom.coe_range, mem_range_onPoints_iff,
    mem_hopfIdealPointsSubgroup_iff_generalLinearToPoint]
  exact forall_congr' fun x ↦ imp_congr_left (CommHopfAlgCat.mkQuotient_eq_zero_iff _ I x)

/-- Each matrix entry is the evaluation of the corresponding pulled-back coordinate. -/
@[simp]
theorem onPoints_apply (x : WithConv (H →ₐ[k] R)) (i j : Fin e.dim) :
    (e.onPoints R x).val i j = x (e.coord (genericMatrix k e.dim i j)) := by
  rw [onPoints_eq, pointsMulEquiv_apply,
    pointToGeneralLinear_apply, BialgHom.mapDomain_apply_apply, genericMatrix_apply]

variable {R} in
/-- Evaluating in a new coefficient algebra applies its structure map to the matrix entries. -/
theorem onPoints_mapValue {S : Type*} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (x : WithConv (H →ₐ[k] R)) :
    e.onPoints S (AlgHom.mapValue φ x) = GeneralLinearGroup.map (φ : R →+* S) (e.onPoints R x) := by
  rw [onPoints_eq, onPoints_eq, BialgHom.mapDomain_mapValue_apply, pointsMulEquiv_mapValue]

variable {R} in
/-- Naturality in the form obtained when simplifying `AlgHom.mapValue`. -/
@[simp]
theorem onPoints_toConv_comp {S : Type*} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (x : WithConv (H →ₐ[k] R)) :
    e.onPoints S (toConv (φ.comp x.ofConv)) =
      GeneralLinearGroup.map (φ : R →+* S) (e.onPoints R x) := by
  simpa only [AlgHom.mapValue_apply] using e.onPoints_mapValue φ x

/-- The matrix of a point is the image of the universal matrix, which is the matrix of the identity
of `H`. -/
theorem onPoints_eq_map {H : Type*} [CommRing H] [Bialgebra k H] (e : ClosedImmersion k H)
    (x : WithConv (H →ₐ[k] R)) :
    e.onPoints R x =
      GeneralLinearGroup.map (x.ofConv : H →+* R) (e.onPoints H (toConv (AlgHom.id k H))) := by
  rw [← onPoints_toConv_comp, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- The matrix of the image of a point under a homomorphism `f` is the image of the matrix of `f`,
regarded as a point with values in the coordinate algebra of the source. -/
theorem onPoints_mapDomain_eq_map {H' : Type*} [CommRing H'] [Bialgebra k H'] (f : H →ₐc[k] H')
    (x : WithConv (H' →ₐ[k] R)) :
    e.onPoints R (BialgHom.mapDomain f x) = GeneralLinearGroup.map (x.ofConv : H' →+* R)
      (e.onPoints H' (BialgHom.mapDomain f (toConv (AlgHom.id k H')))) := by
  rw [← onPoints_mapValue, ← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply,
    ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- Restricting a closed immersion to a closed subgroup does not change the matrix of a point. -/
@[simp]
theorem onPoints_compSurjective {H' : Type*} [Semiring H'] [Bialgebra k H'] (f : H →ₐc[k] H')
    (hf : Function.Surjective f) (x : WithConv (H' →ₐ[k] R)) :
    (e.compSurjective f hf).onPoints R x = e.onPoints R (BialgHom.mapDomain f x) := by
  rw [onPoints_eq, onPoints_eq, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp]
  -- Both sides are now the matrix of `x` pulled back along `f.comp e.coord`; the dimension of
  -- `e.compSurjective f hf` is `e.dim` by definition.
  rfl

/-- The closed immersion `x ↦ P * e(x) * P⁻¹` obtained from `e` by the change of basis with an
invertible matrix `P` over the base ring. The definition is exposed because the type of its matrices
depends on its dimension. -/
@[expose, simps]
def conj (P : GL (Fin e.dim) k) : ClosedImmersion k H where
  dim := e.dim
  coord := e.coord.comp (conjCoordinateIso P).hom.hom
  surjective := by
    simpa using e.surjective.comp (ConcreteCategory.bijective_of_isIso (conjCoordinateIso P).hom).2

/-- The matrix of a point after the change of basis with `P` is the conjugate by `P` of its
matrix. -/
@[simp]
theorem onPoints_conj (P : GL (Fin e.dim) k) (x : WithConv (H →ₐ[k] R)) :
    (e.conj P).onPoints R x =
      GeneralLinearGroup.map (algebraMap k R) P * e.onPoints R x *
        (GeneralLinearGroup.map (algebraMap k R) P)⁻¹ := by
  rw [onPoints_eq e, ← pointsMulEquiv_toConv_comp_conjCoordinateIso, BialgHom.mapDomain_apply,
    ofConv_toConv]
  -- The dimension of `e.conj P` is `e.dim` by definition.
  exact (e.conj P).onPoints_eq R x |>.trans
    (congrArg (pointsMulEquiv e.dim) (BialgHom.mapDomain_apply _ x))

/-- Base change does not change the matrix of a point: over a `K`-algebra `S`, a point of the
scalar extension has the matrix of the corresponding point of `Spec H`. -/
@[simp]
theorem onPoints_baseChange (K : Type*) [CommRing K] [Algebra k K] (S : Type*) [CommRing S]
    [Algebra K S] [Algebra k S] [IsScalarTower k K S] (x : WithConv (H →ₐ[k] S)) :
    (e.baseChange K).onPoints S (AlgHom.baseChangePointsMulEquiv x) = e.onPoints S x := by
  have h (i j : Fin e.dim) : (e.onPoints S x).val i j = x (e.coord (coordinateHopfAlgebraAlgEquiv k
      e.dim (coordinateRingMap k e.dim (MvPolynomial.X (i, j))))) := by
    rw [onPoints_apply, genericMatrix_apply]
  -- The dimension of `e.baseChange K` is `e.dim` by definition, so `h` applies to its indices.
  refine GeneralLinearGroup.ext fun i j ↦ Eq.trans ?_ (h i j).symm
  rw [onPoints_apply, genericMatrix_apply, baseChange_coord_X,
    AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul]

variable {R} in
/-- **The points of a closed subgroup with values in a smaller algebra.** For an injective map
`φ : R → S` of coefficient algebras, an `S`-valued point comes from an `R`-valued point exactly when
its matrix comes from an invertible matrix over `R`. In other words `G(R) = G(S) ∩ GLₙ(R)`. -/
theorem onPoints_mem_range_map_iff {S : Type*} [CommRing S] [Algebra k S] {φ : R →ₐ[k] S}
    (hφ : Function.Injective φ) {x : WithConv (H →ₐ[k] S)} :
    e.onPoints S x ∈ (GeneralLinearGroup.map (n := Fin e.dim) (φ : R →+* S)).range ↔
      x ∈ MonoidHom.mrange (AlgHom.mapValue (H := H) φ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM⟩
    refine (AlgHom.mem_mrange_mapValue_iff hφ).2 fun a ↦ ?_
    obtain ⟨b, rfl⟩ := e.surjective a
    have h := e.generalLinearToPoint_onPoints S x
    rw [← hM, ← toConv_comp_generalLinearToPoint_ofConv] at h
    exact ⟨(generalLinearToPoint (R := k) e.dim M).ofConv b,
      DFunLike.congr_fun (congrArg WithConv.ofConv h) b⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.onPoints R y, (e.onPoints_mapValue φ y).symm⟩

open PointTopology

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem coe_onPoints_eq :
    ⇑(e.onPoints R) = (pointsContinuousMulEquiv (k := k) (R := R) e.dim).toHomeomorph ∘
      BialgHom.mapDomain e.coord := by
  rw [ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass]
  funext x
  rw [Function.comp_apply, pointsContinuousMulEquiv_apply, onPoints_eq]

/-- The representation gives the point topology as a subspace of the matrix group. -/
theorem isEmbedding_onPoints : IsEmbedding (e.onPoints R) := by
  rw [coe_onPoints_eq]
  exact (pointsContinuousMulEquiv e.dim).toHomeomorph.isEmbedding.comp
    (e.coord.isEmbedding_mapDomain_of_surjective e.surjective)

/-- Over a T1 topological ring a closed immersion induces a closed embedding on points. -/
theorem isClosedEmbedding_onPoints [T1Space R] : IsClosedEmbedding (e.onPoints R) := by
  let : Ring H := Algebra.semiringToRing k
  rw [coe_onPoints_eq]
  exact (pointsContinuousMulEquiv e.dim).toHomeomorph.isClosedEmbedding.comp
    (BialgHom.isClosedEmbedding_mapDomain_of_surjective e.surjective)

end ClosedImmersion

end TauCeti.GeneralLinear
