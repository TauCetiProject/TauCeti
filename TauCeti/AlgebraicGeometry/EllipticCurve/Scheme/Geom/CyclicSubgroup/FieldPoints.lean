/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Global generators of cyclic subgroups over separably and algebraically closed fields

Over an algebraically closed field the fppf-local generator of a cyclic subgroup can be chosen
globally: there is a rational point `P` of exact order `N` in the divisor sense
(`EllipticCurveGeom.IsOfExactOrder`) whose divisor of multiples is the subgroup. No hypothesis on
the characteristic is needed. The order of `P` in the group of rational points is `N` when `N` is
invertible in the field (`EllipticCurveGeom.IsOfExactOrder.orderOf_eq`).

When N is invertible, separable closedness suffices for the existence of a generator
(`IsCyclicSubgroup.exists_generator_of_isSepClosed`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section

variable {K : Type u} [Field K] [IsAlgClosed K] {E : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- Over an algebraically closed field a cyclic subgroup has a global generator: a rational point
of exact order `N` in the divisor sense whose divisor of multiples is the subgroup. -/
theorem IsCyclicSubgroup.exists_generator_of_isAlgClosed (h : E.IsCyclicSubgroup I N) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      E.IsOfExactOrder P N ∧ I = E.multiplesDivisor P N := by
  obtain ⟨𝒰, h𝒰⟩ := h.exists_cover
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage.{u} := by
    rw [Scheme.fppfPrecoverage]
    infer_instance
  let i := 𝒰.idx default
  obtain ⟨y, _⟩ := 𝒰.covers default
  obtain ⟨_, hl⟩ : Flat (𝒰.f i) ∧ LocallyOfFinitePresentation (𝒰.f i) := 𝒰.map_prop i
  -- the member of the cover over the closed point has a section
  obtain ⟨t, ht, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (𝒰.f i) ⟨y, Set.mem_univ y⟩
  obtain ⟨E', g, hg, h₀, P, hP, hI⟩ := h𝒰 i
  have hid : IsPullback (𝟙 E.carrier) E.structureMap E.structureMap (𝟙 _) := .of_id_fst
  have hk := isPullback_baseChangeLift hg hid ht
  have h0k := zero_baseChangeLift hg hid.toCommSq ht h₀ (by simp)
  refine ⟨pointsPullback hk h0k P, hP.pointsPullback hk h0k, ?_⟩
  rw [multiplesDivisor_pointsPullback hk h0k, ← hI, ← Scheme.IdealSheafData.comap_comp,
    baseChangeLift_fst, Scheme.IdealSheafData.comap_id]

end

variable {K : Type u} [Field K] [IsSepClosed K] {E : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- Over a separably closed field a cyclic subgroup of invertible order has a generator
defined over the field. -/
theorem IsCyclicSubgroup.exists_generator_of_isSepClosed
    (h : E.IsCyclicSubgroup I N) (hN : (N : K) ≠ 0) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      E.IsOfExactOrder P N ∧ I = E.multiplesDivisor P N := by
  let L := AlgebraicClosure K
  let f : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let g := (E.baseChangeIso f).hom ≫ pullback.fst E.structureMap f
  have hg : IsPullback g (E.baseChange f).structureMap E.structureMap f :=
    E.isPullback_baseChange f
  have h0 : (E.baseChange f).zero ≫ g = f ≫ E.zero := by simp [g]
  obtain ⟨Q, hQ, hI⟩ := (h.comap hg h0).exists_generator_of_isAlgClosed
  -- A full basis over K still spans all N-torsion over the algebraic closure.
  obtain ⟨φ, hφ⟩ := E.exists_isFiberwiseInjective hN
  have hn : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero _).mpr hN
  have hmem : Q ∈ ((pointsPullback hg h0).comp φ).range := by
    rw [((E.baseChange f).isFiberwiseInjective_iff_range_eq_ker hn _).mp
      (hφ.pointsPullback hg h0), MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
    exact hQ.comp_mulBy_eq_one
  obtain ⟨x, hx⟩ := hmem
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hg.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) hg.flip inferInstance
  have he : I = E.multiplesDivisor (φ x) N := by
    apply (Scheme.IdealSheafData.comap_inj_of_flat_of_surjective g).mp
    rw [hI, ← multiplesDivisor_pointsPullback hg h0, ← MonoidHom.comp_apply, hx]
  refine ⟨φ x, isOfExactOrder_def.mpr ?_, he⟩
  subst I
  exact h.exists_grpObj_isMonHom

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
