/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FiniteType
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Product
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.CategoryTheory.Comma.Over

/-!
# Embedding an affine group of finite type in a general linear group

Let `H` be a flat commutative Hopf algebra of finite type over a Dedekind domain `k`, for example
any commutative Hopf algebra of finite type over a field. Since comodules over `H` are locally
finite, a finite set of algebra generators of `H` lies in a finitely generated subcomodule `M` of
the regular comodule. The matrix coefficients of `M` then generate `H` as a `k`-algebra.

If `k` is a principal ideal domain, the torsion-free module `M` is free. After choosing a finite
basis of `M`, every matrix coefficient is a linear combination of the entries of its coefficient
matrix. Hence the associated coordinate morphism

```text
O(GLₙ) ⟶ H
```

is surjective. Over a general Dedekind domain `M` is only projective, and one first adds a
complement on which the group acts trivially to obtain a free comodule. Contravariantly, the
spectrum of the coordinate morphism is a closed immersion of the affine group scheme represented by
`H` into `GLₙ`.

The coordinate-algebra statement permits independent universes for `k` and `H`. The final
group-scheme statement uses the same universe for them, as required by Mathlib's current
`hopfSpec` construction.

## Main declarations

* `TauCeti.Comodule.matrixCoefficientSubalgebra_le_coordinateBialgHom_range`: the matrix
  coefficient subalgebra is contained in the range of the coordinate morphism.
* `TauCeti.Comodule.exists_bialgHom_surjective_of_matrixCoefficientSubalgebra_eq_top`: over any
  commutative ring, a finite projective comodule whose matrix coefficients generate `H` gives a
  surjection from some `O(GLₙ)` onto `H`.
* `TauCeti.Comodule.exists_coordinateBialgHom_surjective`: a flat finite-type commutative Hopf
  algebra over a principal ideal domain admits a finitely generated regular subcomodule with a
  basis whose coordinate morphism from `O(GLₙ)` is surjective.
* `TauCeti.Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective`: a flat finite-type
  commutative Hopf algebra over a Dedekind domain is a quotient of some `O(GLₙ)`.
* `TauCeti.Comodule.exists_isClosedImmersion_coordinateGroupSchemeHom`: over a principal ideal
  domain, the group scheme represented by a flat finite-type commutative Hopf algebra embeds as a
  closed subgroup of some `GLₙ`, by the action on a regular subcomodule.
* `TauCeti.AffineGroupSchemeCat.exists_isClosedImmersion_generalLinear`: every flat affine group
  scheme of finite type over a Dedekind domain embeds as a closed subgroup of some `GLₙ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 4.7 and Theorem 4.9, for the
  coordinate-algebra form of the embedding theorem over a field.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.4.1, for faithful representations of smooth affine group schemes over a Dedekind
  domain.
-/

public section

open Module

namespace TauCeti.Comodule

universe u v w

noncomputable section

variable {k : Type u} {H : Type v} {M : Type w}
variable {n : ℕ}

section Range

variable [CommRing k] [CommRing H] [HopfAlgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

private theorem matrixCoefficient_mem_range_coordinateBialgHom
    (b : Basis (Fin n) k M) (φ : M →ₗ[k] k) (m : M) :
    matrixCoefficient (R := k) (C := H) φ m ∈
      (coordinateBialgHom (H := H) b).toAlgHom.range := by
  have hcoeff (j : Fin n) :
      matrixCoefficient (R := k) (C := H) φ (b j) =
        ∑ i, φ (b i) • coefficientMatrix (C := H) b i j := by
    rw [matrixCoefficient_def, coact_basis_eq_sum_coefficientMatrix, map_sum]
    simp
  rw [← b.sum_repr m]
  have hsum := map_sum (matrixCoefficientLinear (R := k) (C := H) φ)
    (fun j => (b.repr m) j • b j) Finset.univ
  simp only [matrixCoefficientLinear_apply] at hsum
  rw [hsum]
  refine (coordinateBialgHom (H := H) b).toAlgHom.range.sum_mem
    (t := Finset.univ) ?_
  intro j _
  rw [matrixCoefficient_smul, hcoeff]
  refine (coordinateBialgHom (H := H) b).toAlgHom.range.smul_mem ?_ ((b.repr m) j)
  refine (coordinateBialgHom (H := H) b).toAlgHom.range.sum_mem
    (t := Finset.univ) ?_
  intro i _
  refine (coordinateBialgHom (H := H) b).toAlgHom.range.smul_mem ?_ (φ (b i))
  exact ⟨_, coordinateBialgHom_X b i j⟩

/-- The matrix coefficient subalgebra of a finite free comodule is contained in the range of
its coordinate bialgebra morphism. -/
theorem matrixCoefficientSubalgebra_le_coordinateBialgHom_range
    (b : Basis (Fin n) k M) :
    matrixCoefficientSubalgebra (R := k) (C := H) (M := M) ≤
      (coordinateBialgHom (H := H) b).toAlgHom.range :=
  matrixCoefficientSubalgebra_le (R := k) (C := H) (M := M) fun φ m =>
    matrixCoefficient_mem_range_coordinateBialgHom b φ m

end Range

/-- **A finite projective comodule whose matrix coefficients generate the coordinate algebra
embeds the group in a general linear group**: there is a surjective bialgebra map from the
coordinate ring of some `GLₙ`. If the comodule is free, one can take the coordinate morphism of a
basis; in general it is a direct summand of a free module, on whose complement the group acts
trivially. -/
theorem exists_bialgHom_surjective_of_matrixCoefficientSubalgebra_eq_top
    [CommRing k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [Module k M] [Comodule k H M]
    [Module.Finite k M] [Module.Projective k M]
    (hM : matrixCoefficientSubalgebra (R := k) (C := H) (M := M) = ⊤) :
    ∃ (n : ℕ) (f : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] H), Function.Surjective f := by
  obtain ⟨N, _, _, _, _, n, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin k M
  -- Let the group act trivially on `N`, so that `M × N ≃ kⁿ` is a free comodule.
  let : Comodule k H N := trivial
  let : Comodule k H (M × N) := Comodule.Prod
  let b : Basis (Fin n) k (M × N) := (Pi.basisFun k (Fin n)).map e.symm
  refine ⟨n, coordinateBialgHom (H := H) b, ?_⟩
  rw [← BialgHom.coe_toAlgHom, ← AlgHom.range_eq_top, eq_top_iff]
  refine le_trans ?_ (matrixCoefficientSubalgebra_le_coordinateBialgHom_range b)
  rw [matrixCoefficientSubalgebra_prod, hM]
  exact le_sup_left

section Flat

variable [CommRing k] [CommRing H] [HopfAlgebra k H] [Module.Flat k H] [Algebra.FiniteType k H]

/-- Over a noetherian domain, the regular comodule of a flat commutative Hopf algebra of finite type
has a finitely generated subcomodule whose matrix coefficients generate the algebra. It is torsion
free, being contained in the flat module `H`. -/
private theorem exists_finite_isTorsionFree_subcomodule_matrixCoefficientSubalgebra_eq_top
    [IsDomain k] [IsNoetherianRing k] :
    ∃ M : Subcomodule k H H, Module.Finite k M ∧ Module.IsTorsionFree k M ∧
      matrixCoefficientSubalgebra (R := k) (C := H) (M := M) = ⊤ := by
  obtain ⟨M, hMfinite, hMcoeff⟩ :=
    exists_finite_subcomodule_matrixCoefficientSubalgebra_eq_top (k := k) (C := H)
  exact ⟨M, .equiv M.toSubmoduleEquiv.symm,
    M.toSubmoduleEquiv.injective.moduleIsTorsionFree _ (map_smul _), hMcoeff⟩

/-- **A flat commutative Hopf algebra of finite type over a principal ideal domain is a quotient
of the coordinate ring of some general linear group.** More precisely, it has a finitely generated
subcomodule of its regular comodule and a basis for which the associated coordinate bialgebra
morphism `O(GLₙ) → H` is surjective. Over a field flatness is automatic.

Contravariantly, the affine group scheme represented by `H` embeds as a closed subgroup of
`GLₙ`. -/
theorem exists_coordinateBialgHom_surjective [IsDomain k] [IsPrincipalIdealRing k] :
    ∃ (M : Subcomodule k H H) (n : ℕ) (b : Basis (Fin n) k M),
      Function.Surjective (coordinateBialgHom (H := H) b) := by
  obtain ⟨M, _, _, hMcoeff⟩ :=
    exists_finite_isTorsionFree_subcomodule_matrixCoefficientSubalgebra_eq_top (k := k) (H := H)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Free k M := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis k M
  refine ⟨M, Module.finrank k M, b, ?_⟩
  rw [← BialgHom.coe_toAlgHom, ← AlgHom.range_eq_top, eq_top_iff, ← hMcoeff]
  exact matrixCoefficientSubalgebra_le_coordinateBialgHom_range b

/-- **A flat commutative Hopf algebra of finite type over a Dedekind domain is a quotient of the
coordinate ring of some general linear group.** Contravariantly, a flat affine group scheme of
finite type over a Dedekind domain is a closed subgroup of some `GLₙ`. Over a principal ideal
domain the map can be taken to be the coordinate morphism of a subcomodule of the regular comodule,
see `exists_coordinateBialgHom_surjective`. -/
theorem exists_bialgHom_coordinateHopfAlgebra_surjective [IsDedekindDomain k] :
    ∃ (n : ℕ) (f : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] H), Function.Surjective f := by
  obtain ⟨M, _, _, hMcoeff⟩ :=
    exists_finite_isTorsionFree_subcomodule_matrixCoefficientSubalgebra_eq_top (k := k) (H := H)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.FinitePresentation k M := Module.finitePresentation_of_finite k M
  have : Module.Projective k M := Module.Flat.projective_of_finitePresentation
  exact exists_bialgHom_surjective_of_matrixCoefficientSubalgebra_eq_top hMcoeff

end Flat

end

end TauCeti.Comodule

namespace TauCeti.Comodule

section GroupScheme

open CategoryTheory AlgebraicGeometry

variable {k H M : Type u} {n : ℕ}
variable [CommRing k] [CommRing H] [HopfAlgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The morphism from the affine group scheme represented by `H` to `GLₙ` associated to a
comodule with a basis indexed by `Fin n`.

This is relative spectrum applied contravariantly to the comodule's coordinate Hopf-algebra
morphism `O(GLₙ) ⟶ H`. -/
noncomputable def coordinateGroupSchemeHom (b : Basis (Fin n) k M) :
    (hopfSpec (CommRingCat.of k)).obj (Opposite.op (CommHopfAlgCat.of k H)) ⟶
      GeneralLinear.groupScheme k n :=
  (hopfSpec (CommRingCat.of k)).map
      (CommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b)).op ≫
    eqToHom (GeneralLinear.groupScheme_def k n).symm

/-- The group-scheme morphism associated to a comodule is the relative spectrum of its
coordinate Hopf-algebra morphism, followed by the defining identification of `GLₙ`. -/
theorem coordinateGroupSchemeHom_def (b : Basis (Fin n) k M) :
    coordinateGroupSchemeHom (H := H) b =
      (hopfSpec (CommRingCat.of k)).map
          (CommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b)).op ≫
        eqToHom (GeneralLinear.groupScheme_def k n).symm := (rfl)

/-- The group-scheme morphism associated to a finite free comodule is a closed immersion if
and only if its coordinate Hopf-algebra morphism is surjective. -/
@[simp]
theorem isClosedImmersion_coordinateGroupSchemeHom_iff (b : Basis (Fin n) k M) :
    IsClosedImmersion (coordinateGroupSchemeHom (H := H) b).hom.hom.left ↔
      Function.Surjective (coordinateBialgHom (H := H) b) := by
  rw [coordinateGroupSchemeHom_def]
  exact CommHopfAlgCat.isClosedImmersion_hopfSpec_map_comp_eqToHom_iff
    (GeneralLinear.groupScheme_def k n) _

end GroupScheme

section FiniteType

open AlgebraicGeometry

variable {k H : Type u}
variable [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [CommRing H] [HopfAlgebra k H]

/-- The affine group scheme represented by a flat finite-type commutative Hopf algebra over a
principal ideal domain, for instance over a field, embeds as a closed subgroup of some general
linear group. More precisely, a finitely generated subcomodule of the regular comodule and a basis
determine a closed immersion into `GLₙ`. -/
theorem exists_isClosedImmersion_coordinateGroupSchemeHom [Module.Flat k H]
    [Algebra.FiniteType k H] :
    ∃ (M : Subcomodule k H H) (n : ℕ) (b : Basis (Fin n) k M),
      IsClosedImmersion (coordinateGroupSchemeHom (H := H) b).hom.hom.left := by
  obtain ⟨M, n, b, hb⟩ := exists_coordinateBialgHom_surjective (k := k) (H := H)
  exact ⟨M, n, b, (isClosedImmersion_coordinateGroupSchemeHom_iff b).2 hb⟩

end FiniteType

end TauCeti.Comodule

namespace TauCeti.AffineGroupSchemeCat

open CategoryTheory AlgebraicGeometry

universe u

variable {k : Type u} [CommRing k] [IsDedekindDomain k]

/-- **Every flat finite-type affine group scheme over a Dedekind domain embeds as a closed
subgroup of some general linear group.** Over a field flatness is automatic. -/
theorem exists_isClosedImmersion_generalLinear
    (G : AffineGroupSchemeCat (CommRingCat.of k)) [LocallyOfFiniteType G.obj.X.hom]
    [Flat G.obj.X.hom] :
    ∃ (n : ℕ) (f : G.obj ⟶ GeneralLinear.groupScheme k n),
      IsClosedImmersion f.hom.hom.left := by
  let E := commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)
  let A := (E.inverse.obj G).unop
  let e : G.obj ≅ (hopfSpec (CommRingCat.of k)).obj (Opposite.op A) :=
    ((affineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso (E.counitIso.app G)).symm ≪≫
      (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso
        (CommRingCat.of k)).app (E.inverse.obj G)
  have he (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (hP : P G.obj.X.hom) :
      P ((hopfSpec (CommRingCat.of k)).obj (Opposite.op A)).X.hom :=
    (MorphismProperty.over_iso_iff P ((Grp.forget _).mapIso e)).mp hP
  have : Algebra.FiniteType k A :=
    (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec k A).mpr (he _ inferInstance)
  have : Module.Flat k A := (moduleFlat_iff_flat_hopfSpec k A).mpr (he _ inferInstance)
  obtain ⟨n, f, hf⟩ := Comodule.exists_bialgHom_coordinateHopfAlgebra_surjective (k := k) (H := A)
  refine ⟨n, e.hom ≫ (hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.ofHom f).op ≫
    eqToHom (GeneralLinear.groupScheme_def k n).symm, ?_⟩
  rw [Grp.comp', Mon.comp_hom', Over.comp_left,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
  exact (CommHopfAlgCat.isClosedImmersion_hopfSpec_map_comp_eqToHom_iff
    (GeneralLinear.groupScheme_def k n) _).2 hf

end TauCeti.AffineGroupSchemeCat
