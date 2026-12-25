/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding

/-!
# Closed immersions into a general linear group

A choice of matrix coordinates for an affine group consists of a dimension and a surjection
from the coordinate algebra of the corresponding general linear group. The same coordinates
work over all coefficient algebras. Over a field a finite-type affine group admits such a choice
by the regular comodule construction in `Comodule.exists_coordinateBialgHom_surjective`.

The point maps are injective and natural in the coefficient algebra. Over a topological ring
they are embeddings for the point topology, with closed image if the ring is T1.
-/

public section

noncomputable section

open Matrix Topology WithConv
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

instance {k H : Type*} [Field k] [CommSemiring H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    Nonempty (ClosedImmersion k H) := by
  let : CommRing H := (algebraMap k H).commSemiringToCommRing
  obtain ⟨M, n, b, hb⟩ := Comodule.exists_coordinateBialgHom_surjective (k := k) (H := H)
  exact ⟨⟨n, Comodule.coordinateBialgHom (H := H) b, hb⟩⟩

variable {k H : Type*} [CommRing k] [Semiring H] [Bialgebra k H]
  (e : ClosedImmersion k H) (R : Type*) [CommRing R] [Algebra k R]

/-- The monoid homomorphism on points with values in a commutative algebra. -/
def onPoints : WithConv (H →ₐ[k] R) →* GL (Fin e.dim) R :=
  (pointsMulEquiv e.dim).toMonoidHom.comp (BialgHom.mapDomain e.coord)

/-- The point map is injective over every coefficient algebra. -/
theorem onPoints_injective : Function.Injective (e.onPoints R) :=
  (pointsMulEquiv e.dim).injective.comp
    (BialgHom.mapDomain_injective_of_surjective e.coord e.surjective)

/-- Each matrix entry is the evaluation of the corresponding pulled-back coordinate. -/
@[simp]
theorem onPoints_apply (x : WithConv (H →ₐ[k] R)) (i j : Fin e.dim) :
    (e.onPoints R x).val i j = x (e.coord (genericMatrix k e.dim i j)) := by
  rw [onPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pointsMulEquiv_apply,
    pointToGeneralLinear_apply, BialgHom.mapDomain_apply_apply, genericMatrix_apply]

variable {R} in
/-- Evaluating in a new coefficient algebra applies its structure map to the matrix entries. -/
theorem onPoints_mapValue {S : Type*} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (x : WithConv (H →ₐ[k] R)) :
    e.onPoints S (AlgHom.mapValue φ x) = GeneralLinearGroup.map (φ : R →+* S) (e.onPoints R x) := by
  simp only [onPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    BialgHom.mapDomain_mapValue_apply, pointsMulEquiv_mapValue]

variable {R} in
/-- Naturality in the form obtained when simplifying `AlgHom.mapValue`. -/
@[simp]
theorem onPoints_toConv_comp {S : Type*} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (x : WithConv (H →ₐ[k] R)) :
    e.onPoints S (toConv (φ.comp x.ofConv)) =
      GeneralLinearGroup.map (φ : R →+* S) (e.onPoints R x) := by
  simpa only [AlgHom.mapValue_apply] using e.onPoints_mapValue φ x

open PointTopology

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem coe_onPoints_eq :
    ⇑(e.onPoints R) = (pointsContinuousMulEquiv (k := k) (R := R) e.dim).toHomeomorph ∘
      BialgHom.mapDomain e.coord := by
  funext x
  change e.onPoints R x = pointsContinuousMulEquiv e.dim (BialgHom.mapDomain e.coord x)
  rw [pointsContinuousMulEquiv_apply]
  rfl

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
