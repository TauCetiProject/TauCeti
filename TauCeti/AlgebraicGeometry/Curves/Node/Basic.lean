/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.RingTheory.Node.Basic
import Mathlib.AlgebraicGeometry.Fiber
import TauCeti.RingTheory.Node.BaseChange
import TauCeti.RingTheory.Node.Flat

/-!
# The local model of a node as a relative curve

For a ring `R` and `a ∈ R`, the morphism `Spec R[x, y] ⧸ (xy - a) ⟶ Spec R` is the local model
of a node in a family of curves: over a discrete valuation ring with uniformizer `π` and
`a = πⁿ` with `n > 0`, its generic fibre is smooth and its special fibre is the union of two
lines crossing transversally at the origin.

This file shows that this morphism is flat and of pure relative dimension one; it is locally of
finite presentation by `AlgebraicGeometry.locallyOfFinitePresentation_SpecMap_algebraMap`. These
are the conditions, beside nodality of the geometric fibres, in the fibrewise characterization
of families of curves with at worst nodal singularities. The fibre over a prime `p` of `R` is the
spectrum of `κ(p) ⊗[R] R[x, y] ⧸ (xy - a)`, that is, of the node algebra of the image of `a` in
the residue field `κ(p)` (`TauCeti.NodeAlgebra.baseChange`), and over a field the node algebra
is pure of dimension one (`TauCeti.NodeAlgebra.isPureDimensional_primeSpectrum`).

## Main results

* `TauCeti.NodeAlgebra.flat_spec`: the local model of a node is flat.
* `TauCeti.NodeAlgebra.fiberIso`: its fibres are spectra of node algebras over residue fields.
* `TauCeti.NodeAlgebra.baseChangeIso`: its base change to an `R`-algebra `S` is the local model over
  `S` of the image of `a`.
* `TauCeti.NodeAlgebra.pureRelativeDimension_spec`: it has pure relative dimension one.

## References

* [Stacks Project, Example 55.14.1, Tag 0CDC](https://stacks.math.columbia.edu/tag/0CDC), the
  local model `xy = πⁿ` of a node over a discrete valuation ring.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti

namespace NodeAlgebra

universe u

variable {R : Type u} [CommRing R] (a : R)

/-- The local model of a node is flat. -/
instance flat_spec : Flat (Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)))) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- The fibre of the local model of a node over a prime `p` of `R` is the spectrum of the node
algebra of the image of `a` in the residue field `κ(p)`. -/
def fiberIso (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)))).fiber p ≅
      Spec (.of (NodeAlgebra p.asIdeal.ResidueField (algebraMap R _ a))) :=
  Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R (NodeAlgebra R a) p) ≪≫
    Scheme.Spec.mapIso (baseChange a).toRingEquiv.toCommRingCatIso.symm.op

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The base change to `S` of the local model `xy = a` over `R` is the local model over `S` of the
image of `a`. -/
def baseChangeIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a))))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≅
      Spec (.of (NodeAlgebra S (algebraMap R S a))) :=
  pullbackSpecIso R (NodeAlgebra R a) S ≪≫
    Scheme.Spec.mapIso ((Algebra.TensorProduct.comm R (NodeAlgebra R a) S).toRingEquiv.trans
      (baseChange a).toRingEquiv).toCommRingCatIso.symm.op

/-- Under `baseChangeIso`, the projection to the local model over `R` is given by the map of node
algebras induced by `R → S`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_inv_fst :
    (baseChangeIso a S).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap R S) rfl)) := by
  simp only [baseChangeIso, Iso.trans_inv, Category.assoc, pullbackSpecIso_inv_fst,
    Functor.mapIso_inv, Iso.op_inv, Iso.symm_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
    ← Spec.map_comp]
  congr 1
  ext x
  simp

/-- Under `baseChangeIso`, the projection to `Spec S` is the structure morphism of the local model
over `S`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_inv_snd :
    (baseChangeIso a S).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap S (NodeAlgebra S (algebraMap R S a)))) := by
  simp only [baseChangeIso, Iso.trans_inv, Category.assoc, pullbackSpecIso_inv_snd,
    Functor.mapIso_inv, Iso.op_inv, Iso.symm_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
    ← Spec.map_comp]
  congr 1
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-- `baseChangeIso` is compatible with the projections to the local model over `R`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_hom_fst :
    (baseChangeIso a S).hom ≫ Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap R S) rfl)) =
      pullback.fst _ _ := by
  rw [← baseChangeIso_inv_fst, Iso.hom_inv_id_assoc]

/-- `baseChangeIso` is an isomorphism over `Spec S`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_hom_snd :
    (baseChangeIso a S).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (NodeAlgebra S (algebraMap R S a)))) =
      pullback.snd _ _ := by
  rw [← baseChangeIso_inv_snd, Iso.hom_inv_id_assoc]

end BaseChange

/-- The underlying homeomorphism of `fiberIso`. -/
private def fiberHomeomorph (p : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)))).fiber p ≃ₜ
      PrimeSpectrum (NodeAlgebra p.asIdeal.ResidueField (algebraMap R _ a)) :=
  (fiberIso a p).hom.homeomorph

/-- The local model of a node has pure relative dimension one: every fibre is a curve all of
whose irreducible components are one-dimensional. -/
instance pureRelativeDimension_spec :
    PureRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)))) := by
  rw [pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber]
  refine ⟨⟨fun p ↦ ?_⟩, fun p ↦ ?_⟩
  · rw [(fiberHomeomorph a p).isHomeomorph.topologicalKrullDim_eq,
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_one]
    rfl
  · exact (isPureDimensional_primeSpectrum _).homeomorph (fiberHomeomorph a p).symm

end NodeAlgebra

end TauCeti
