/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Transporter
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgClosedResidue
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Torus.Recognition
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.Group.Conj

/-!
# Strongly regular elements

Let `G = Spec H` be an affine group of finite type over a field `K`. An element `g` of `G(K)` is
*strongly regular* if its scheme-theoretic centralizer is a torus. Such an element is semisimple
over an algebraic closure of `K`, because it lies in its centralizer, and the centralizer is then a
maximal torus of `G`. In a torus every element is strongly regular.

Two elements of `G(K)` that are conjugate over an extension of `K` need not be conjugate over `K`.
For a strongly regular `g` the obstruction is a class in the Galois cohomology of the torus
`T = Z_G(g)`. More precisely, the torus is smooth, so `g` and `g'` are conjugate by an element `x`
of `G(L)` for some finite Galois extension `L` of `K`, and the obstruction is the class of the
cocycle `γ ↦ x⁻¹ * γ(x)` with values in `T(L)`. If `K` is the fraction field of a henselian discrete
valuation ring with algebraically closed residue field, this class is trivial by a theorem of
Steinberg, for perfect `K`, and of Borel and Springer in general. Then `g` and `g'` are conjugate in
`G(K)`. The field `K` may have any characteristic, and `G` need not be reductive or connected.

## Main definitions

* `WithConv.IsStronglyRegular`: strongly regular elements.
* `WithConv.IsStronglyRegular.centralizerTorus`: the centralizer of a strongly regular element, as
  an object of the category of tori.

## Main results

* `WithConv.isStronglyRegular_iff_isMaximalTorus`: the centralizer of a strongly regular element is
  a maximal torus.
* `WithConv.IsStronglyRegular.isSemisimplePoint_mapValue`: strongly regular elements are semisimple
  over an algebraic closure.
* `WithConv.IsStronglyRegular.pointsBaseChange`: strongly regular elements stay strongly regular
  over an extension of the base field.
* `WithConv.IsStronglyRegular.isConj_of_isConj_mapValue`: over the fraction field of a henselian
  discrete valuation ring with algebraically closed residue field, an element that becomes conjugate
  to a strongly regular one over some extension is conjugate to it.
* `WithConv.IsStronglyRegular.isConj_mapValue_iff`: the same statement for a strongly regular
  element defined over a subfield.
* `WithConv.IsStronglyRegular.isConj_mapValue_of_isConj_mapValue`: two elements over the subfield
  that become conjugate over some extension of it are conjugate over the fraction field.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80.
* A. Borel and T. A. Springer, *Rationality properties of linear algebraic groups II*, Tôhoku
  Math. J. 20 (1968), 443–497, §8.6.
* R. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), 785–806.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Lemma 3.2.1.
-/

public section

open AlgHom IsLocalRing TauCeti WithConv

universe u v

namespace WithConv

variable {K H : Type u} [Field K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  {g g' : WithConv (H →ₐ[K] K)}

/-- A rational point `g` of an affine group of finite type over a field is **strongly regular** if
its scheme-theoretic centralizer is a torus. -/
def IsStronglyRegular (g : WithConv (H →ₐ[K] K)) : Prop :=
  torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
    ⟨.of K H, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
    (HopfIdeal.pointCentralizer {g}))

/-- An element is strongly regular when its centralizer is a torus. -/
theorem isStronglyRegular_def :
    IsStronglyRegular g ↔ torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
      ⟨.of K H, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
      (HopfIdeal.pointCentralizer {g})) :=
  Iff.rfl

/-- An element is strongly regular exactly when its centralizer is a maximal torus: a torus that
contains the centralizer of `g` contains `g`, so it centralizes `g`. -/
theorem isStronglyRegular_iff_isMaximalTorus :
    IsStronglyRegular g ↔
      HopfIdeal.IsMaximalTorus K (.of K H) (HopfIdeal.pointCentralizer {g}) := by
  rw [isStronglyRegular_def]
  refine ⟨fun hg ↦ (HopfIdeal.isMaximalTorus_iff ..).2 ⟨hg, fun J hJ hJg ↦ ?_⟩, fun h ↦ h.torus⟩
  have : Coalgebra.IsCocomm K (CommHopfAlgCat.quotient (.of K H) J) := hJ.isCocomm K _
  refine HopfIdeal.pointCentralizer_le_of_isCocomm (Set.forall_mem_singleton.2 ?_)
  exact CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hJg _
    (HopfIdeal.mem_quotientPointsSubgroup_pointCentralizer_self g)

/-- A conjugate of `g` is strongly regular exactly when `g` is. -/
@[simp]
theorem isStronglyRegular_conj_iff (y : WithConv (H →ₐ[K] K)) :
    IsStronglyRegular (y * g * y⁻¹) ↔ IsStronglyRegular g := by
  rw [isStronglyRegular_iff_isMaximalTorus, isStronglyRegular_iff_isMaximalTorus,
    HopfIdeal.pointCentralizer_conj, HopfIdeal.isMaximalTorus_conjugate_iff]

/-- Strong regularity depends only on the conjugacy class. -/
theorem _root_.IsConj.isStronglyRegular_iff (h : IsConj g g') :
    IsStronglyRegular g ↔ IsStronglyRegular g' := by
  obtain ⟨y, rfl⟩ := isConj_iff.1 h
  exact (isStronglyRegular_conj_iff y).symm

/-- Every rational point of a torus is strongly regular. -/
theorem _root_.TauCeti.torusCommHopfAlgProperty.isStronglyRegular
    (hH : torusCommHopfAlgProperty K
      ⟨.of K H, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩)
    (g : WithConv (H →ₐ[K] K)) : IsStronglyRegular g := by
  have : Coalgebra.IsCocomm K H := hH.isCocomm K _
  rw [isStronglyRegular_iff_isMaximalTorus, HopfIdeal.pointCentralizer_eq_bot]
  exact HopfIdeal.isMaximalTorus_bot hH

/-- A strongly regular element stays strongly regular over an extension of the base field. -/
theorem IsStronglyRegular.pointsBaseChange (hg : IsStronglyRegular g) (L : Type u) [Field L]
    [Algebra K L] : IsStronglyRegular (AlgHom.pointsBaseChange L g) := by
  rw [isStronglyRegular_def, ← Set.image_singleton,
    ← HopfIdeal.baseChangeHopfIdeal_pointCentralizer]
  exact torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal L hg

namespace IsStronglyRegular

variable (hg : IsStronglyRegular g)

include hg

/-- The centralizer of a strongly regular element, as an object of the category of tori. Its
coordinate ring is by definition the quotient `CommHopfAlgCat.quotient` of `H` by the Hopf ideal
`HopfIdeal.pointCentralizer {g}`. The definition is exposed so that statements about this quotient
and statements about the torus can be combined. -/
@[expose] noncomputable def centralizerTorus : TorusCommHopfAlgCat K :=
  ⟨FiniteTypeCommHopfAlgCat.quotient
    ⟨.of K H, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
    (HopfIdeal.pointCentralizer {g}), isStronglyRegular_def.1 hg⟩

/-- The centralizer of a strongly regular element is smooth. -/
theorem smooth_quotient_pointCentralizer :
    Algebra.Smooth K (H ⧸ (HopfIdeal.pointCentralizer {g}).toIdeal) :=
  (smoothCommHopfAlgProperty_iff _).1 (hg.smooth K _)

/-- **A strongly regular element is semisimple** over an algebraic closure of the base field: it is
a point of its centralizer, which is a torus. -/
theorem isSemisimplePoint_mapValue :
    HopfAlgebra.IsSemisimplePoint (mapValue (Algebra.ofId K (AlgebraicClosure K)) g) := by
  have := hg.geometricallyReduced.isGeometricallyReduced
  have hss := ((torusCommHopfAlgProperty_iff_isCocomm_and_geometricallySemisimplePoints _
    hg.geometricallyConnected).1 hg).2
  obtain ⟨t, ht⟩ := (HopfIdeal.range_mapDomain_mkPointCentralizer_singleton g
    (AlgebraicClosure K)).ge (Subgroup.mem_centralizer_singleton_iff.2 rfl)
  exact ht ▸ ((geometricallySemisimplePointsCommHopfAlgProperty_iff K _).1 hss t).mapDomain _

/-- **Conjugacy over an extension implies conjugacy.** Let `K` be the fraction field of a henselian
discrete valuation ring `R` with algebraically closed residue field. If `g` is strongly regular and
is conjugate to `g'` over some nonzero `K`-algebra `A`, for instance an algebraic closure of `K`,
then `g` and `g'` are conjugate in `G(K)`. -/
theorem isConj_of_isConj_mapValue (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] [Algebra R K]
    [IsFractionRing R K] (A : Type v) [CommRing A] [Nontrivial A] [Algebra K A]
    (h : IsConj (mapValue (Algebra.ofId K A) g) (mapValue (Algebra.ofId K A) g')) :
    IsConj g g' := by
  have := hg.smooth_quotient_pointCentralizer
  obtain ⟨L, _, _, _, _, h⟩ := HopfAlgebra.exists_isGalois_isConj A h
  have := (IsGaloisGroup.of_isGalois K L).isInvariant
  exact HopfAlgebra.isConj_of_forall_exists_eq_inv_mul_mapValue
    (hg.exists_eq_inv_mul_mapValue_of_isAlgClosed_residueField R) h

/-- **Conjugacy over an extension, for an element defined over a subfield.** Let `L` be an extension
of `K` that is the fraction field of a henselian discrete valuation ring `R` with algebraically
closed residue field, and let `A` be a nonzero `L`-algebra. If `g` in `G(K)` is strongly regular, an
element `x` of `G(L)` is conjugate to `g` over `A` exactly when it is conjugate to `g` over `L`. -/
theorem isConj_mapValue_iff {L : Type u} [Field L] [Algebra K L]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] [Algebra R L]
    [IsFractionRing R L] (A : Type v) [CommRing A] [Nontrivial A] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] {x : WithConv (H →ₐ[K] L)} :
    IsConj (mapValue (Algebra.ofId K A) g) (mapValue (IsScalarTower.toAlgHom K L A) x) ↔
      IsConj (mapValue (Algebra.ofId K L) g) x := by
  have hgA : mapValue (IsScalarTower.toAlgHom K L A) (mapValue (Algebra.ofId K L) g) =
      mapValue (Algebra.ofId K A) g := mapValue_mapValue_ofId _ _
  refine ⟨fun h ↦ ?_, fun h ↦ hgA ▸ MonoidHom.map_isConj _ h⟩
  let e := AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L)
  have heg : AlgHom.pointsBaseChange L g = e (mapValue (Algebra.ofId K L) g) := by
    rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
  have he (z : WithConv (H →ₐ[K] L)) : mapValue (Algebra.ofId L A) (e z) =
      AlgHom.baseChangePointsMulEquiv (k := K) (K := L)
        (mapValue (IsScalarTower.toAlgHom K L A) z) :=
    mapValue_baseChangePointsMulEquiv (Algebra.ofId L A) z
  refine e.isConj_apply_iff.1 ((heg ▸ hg.pointsBaseChange L).isConj_of_isConj_mapValue R A ?_)
  rw [he, he, MulEquiv.isConj_apply_iff, hgA]
  exact h

/-- **Two rational points that are conjugate over some extension are conjugate over `L`**, if `g` is
strongly regular and `L` is an extension of `K` that is the fraction field of a henselian discrete
valuation ring `R` with algebraically closed residue field. The extension is an arbitrary nonzero
`K`-algebra `A`, which need not contain `L`. -/
theorem isConj_mapValue_of_isConj_mapValue (L : Type u) [Field L] [Algebra K L]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] [Algebra R L]
    [IsFractionRing R L] (A : Type v) [CommRing A] [Nontrivial A] [Algebra K A]
    (h : IsConj (mapValue (Algebra.ofId K A) g) (mapValue (Algebra.ofId K A) g')) :
    IsConj (mapValue (Algebra.ofId K L) g) (mapValue (Algebra.ofId K L) g') := by
  have := hg.smooth_quotient_pointCentralizer
  refine (hg.isConj_mapValue_iff R (AlgebraicClosure L)).1 ?_
  rw [mapValue_mapValue_ofId]
  exact HopfAlgebra.isConj_mapValue_of_isSepClosed A h (AlgebraicClosure L)

end IsStronglyRegular

end WithConv
