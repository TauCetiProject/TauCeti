/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
import TauCeti.AlgebraicGeometry.Descent.Fpqc
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.ClosedSubgroup.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.ClosedSubgroup.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.FieldPoints
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat

/-!
# Descent of cyclic subgroups along field extensions

Let `E` be an elliptic curve over a field `K`, let `C` be a closed subscheme of `E`, and let `L` be
an extension of `K`. Then `C` is a cyclic subgroup of `E` of order `N` if and only if its base
change to `L` is a cyclic subgroup of `E_L` of order `N`
(`EllipticCurveGeom.isCyclicSubgroup_comap_iff_of_field`). There is no hypothesis on `N`, nor on the
extension; in particular the extension may be infinite, as for an algebraic closure of `K`.

Cyclicity means that a generator exists locally in the fppf topology, and it descends along
morphisms which are flat, surjective and locally of finite presentation
(`EllipticCurveGeom.isCyclicSubgroup_comap_iff`), so along finite extensions. For a general
extension we may enlarge `L` and assume that it is algebraically closed. Then the subgroup has a
generator over `L`. It is a point of the finite `K`-scheme `C`, so it is defined over the residue
field of `C` at its image, a finite extension of `K`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 and §3.4.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-- A morphism from the spectrum of a field `L` to a finite scheme over a field `K` factors through
the spectrum of a finite extension of `K`: the residue field of its image. -/
private theorem exists_factor_isFinite {K L : Type u} [Field K] [Field L] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) [IsFinite p] (σ : Spec (.of L) ⟶ Z) :
    ∃ (F : Type u) (_ : Field F) (q : Spec (.of L) ⟶ Spec (.of F)) (j : Spec (.of F) ⟶ Z),
      q ≫ j = σ ∧ IsFinite (j ≫ p) := by
  let z := σ (IsLocalRing.closedPoint L)
  have : DiscreteTopology Z := isDiscrete_univ_iff.mp
    (p.isDiscrete_preimage (isDiscrete_univ_iff.mpr inferInstance))
  have := isClosed_singleton_iff_isClosedImmersion.mp (isClosed_discrete {z})
  exact ⟨Z.residueField z, inferInstance,
    Spec.map (Z.descResidueField (Scheme.stalkClosedPointTo σ)), Z.fromSpecResidueField z,
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L _ σ, inferInstance⟩

/-- Let `V(I)` be a subgroup scheme of `E` which over `S'` is the divisor of multiples of a point
`P` of `E'`. If `P` is the base change of a point of `E` with values in `T`, where `T ⟶ S` is an
fppf covering, then `V(I)` is cyclic: it has a generator over `T`. -/
private theorem isCyclicSubgroup_of_comp_eq {S S' T : Scheme.{u}} {E : EllipticCurveGeom S}
    {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    {I : E.carrier.IdealSheafData} {N : ℕ}
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    {P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap} (hP : I.comap g = E'.multiplesDivisor P N)
    (q : S' ⟶ T) [Flat q] [Surjective q] [QuasiCompact q] (x : T ⟶ E.carrier)
    (hx : q ≫ x = P.left ≫ g)
    [Flat (x ≫ E.structureMap)] [Surjective (x ≫ E.structureMap)]
    [LocallyOfFinitePresentation (x ≫ E.structureMap)] :
    E.IsCyclicSubgroup I N := by
  let t := x ≫ E.structureMap
  have hqt : q ≫ t = f := by
    rw [← Category.assoc, hx, Category.assoc, hg.w, left_comp_structureMap_assoc]
    exact Category.id_comp f
  have hgt := E.isPullback_baseChange t
  have h0t : (E.baseChange t).zero ≫ (E.baseChangeIso t).hom ≫ pullback.fst _ _ = t ≫ E.zero := by
    simp
  have hk := isPullback_baseChangeLift hgt hg hqt
  have h0k := zero_baseChangeLift hgt hg.toCommSq hqt h0t h0
  let Q := (pointsBaseChangeEquiv hgt h0t).symm (Over.homMk x)
  have hQ : P = pointsPullback hk h0k Q := by
    rw [eq_pointsPullback_iff]
    apply hgt.hom_ext
    · simp [Q, hx]
    · simp
  have : Flat (baseChangeLift hgt hg.toCommSq hqt) :=
    MorphismProperty.of_isPullback (P := @Flat) hk.flip inferInstance
  have : Surjective (baseChangeLift hgt hg.toCommSq hqt) :=
    MorphismProperty.of_isPullback (P := @Surjective) hk.flip inferInstance
  have : QuasiCompact (baseChangeLift hgt hg.toCommSq hqt) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hk.flip inferInstance
  have hIt : I.comap ((E.baseChangeIso t).hom ≫ pullback.fst _ _) =
      (E.baseChange t).multiplesDivisor Q N := by
    apply (Scheme.IdealSheafData.comap_inj_of_flat_of_surjective
      (baseChangeLift hgt hg.toCommSq hqt)).mp
    rw [← Scheme.IdealSheafData.comap_comp, baseChangeLift_fst, hP, hQ,
      multiplesDivisor_pointsPullback]
  have hQN : (E.baseChange t).IsOfExactOrder Q N :=
    (isOfExactOrder_iff_of_multiplesDivisor_eq hIt.symm).mpr
      (exists_grpObj_isMonHom_comap hgt h0t I hI)
  rw [← isCyclicSubgroup_comap_iff hgt h0t, hIt]
  exact hQN.isCyclicSubgroup_multiplesDivisor

variable {K L : Type u} [Field K] [Field L] {E : EllipticCurveGeom (Spec (.of K))}
  {E' : EllipticCurveGeom (Spec (.of L))} {g : E'.carrier ⟶ E.carrier}
  {f : Spec (.of L) ⟶ Spec (.of K)} {I : E.carrier.IdealSheafData} {N : ℕ}

/-- The case of an algebraically closed extension of `isCyclicSubgroup_comap_iff_of_field`. -/
private theorem isCyclicSubgroup_of_comap_of_isAlgClosed [IsAlgClosed L]
    (hg : IsPullback g E'.structureMap E.structureMap f)
    (h0 : E'.zero ≫ g = f ≫ E.zero) (h : E'.IsCyclicSubgroup (I.comap g) N) :
    E.IsCyclicSubgroup I N := by
  obtain ⟨P, -, hI⟩ := h.exists_generator_of_isAlgClosed
  have hZ : IsFinite (I.subschemeι ≫ E.structureMap) :=
    MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (I.isPullback_subschemeMap_comap _ hg).flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      h.isFinite
  -- `P` is a point of the finite `K`-scheme `V(I)`, hence is defined over a finite extension of `K`
  have hσ : I.subschemeι.ker ≤ (P.left ≫ g).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
      Scheme.IdealSheafData.comap_comp, hI, ← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot]
    simpa using multiplesDivisor_le_ker (P := P) h.pos
  obtain ⟨F, _, q, j, hqj, hj⟩ := exists_factor_isFinite (I.subschemeι ≫ E.structureMap)
    (IsClosedImmersion.lift I.subschemeι (P.left ≫ g) hσ)
  rw [← Category.assoc] at hj
  exact isCyclicSubgroup_of_comp_eq hg h0
    ((exists_grpObj_isMonHom_comap_iff_of_flat_of_surjective hg h0 I).mp h.exists_grpObj_isMonHom)
    hI q (j ≫ I.subschemeι) (by rw [reassoc_of% hqj, IsClosedImmersion.lift_fac])

/-- **Cyclicity of a subgroup may be checked after an extension of the base field.** A closed
subscheme `V(I)` of an elliptic curve `E` over a field `K` is a cyclic subgroup of order `N` if and
only if its base change to an extension `L` of `K` is one of `E_L`. The extension is arbitrary, and
`N` need not be invertible in `K`. -/
theorem isCyclicSubgroup_comap_iff_of_field (hg : IsPullback g E'.structureMap E.structureMap f)
    (h0 : E'.zero ≫ g = f ≫ E.zero) :
    E'.IsCyclicSubgroup (I.comap g) N ↔ E.IsCyclicSubgroup I N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap hg h0⟩
  let a : Spec (.of (AlgebraicClosure L)) ⟶ Spec (.of L) :=
    Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L)))
  let k : (E'.baseChange a).carrier ⟶ E'.carrier := (E'.baseChangeIso a).hom ≫ pullback.fst _ _
  have h0a : (E'.baseChange a).zero ≫ k = a ≫ E'.zero := by simp [k]
  refine isCyclicSubgroup_of_comap_of_isAlgClosed (g := k ≫ g)
    ((E'.isPullback_baseChange a).paste_horiz hg)
    (by rw [reassoc_of% h0a, h0, Category.assoc]) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact h.comap (E'.isPullback_baseChange a) h0a

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
