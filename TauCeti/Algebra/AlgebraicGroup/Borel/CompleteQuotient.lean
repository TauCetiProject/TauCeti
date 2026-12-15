/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
import TauCeti.Algebra.AlgebraicGroup.Borel.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Borel.Reduction
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Transitivity
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Flat
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ProperDescent
import TauCeti.Algebra.AlgebraicGroup.Solvable.Basic
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Completeness of the quotient by a Borel subgroup

For a reduced affine group of finite type over an algebraically closed field, the homogeneous
quotient by a Borel subgroup is proper. The proof uses Noetherian induction on reduced closed
subgroups. In the nonsolvable case a closed projective orbit has a proper stabilizer `P`.
The Borel fixed-point theorem puts a conjugate of the Borel in `P`, and thus in its reduction.
Properness of the closed orbit and of the quotient of the reduction of `P` by the Borel gives
properness in stages.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§10.4 and 11.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.9.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry WithConv CommHopfAlgCat
open TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The solvable base case.** Let `G` be a reduced affine group of finite type over an
algebraically closed field whose rational points form a solvable group, and let `I` cut out a
closed subgroup `H` containing the Borel subgroup cut out by `B`. Then every projective orbit
scheme representing `G/H` is proper over the base field. -/
private theorem IsBorelOverAlgClosed.isProper_projectiveOrbitToSpec_of_le_of_isSolvable
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k G V] [Module.Finite k V] [IsReduced G]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] {B I : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) {m : V} {hm : Module.IsUnimodular k m}
    (e : fppfHomogeneousQuotient G.obj I ≅
      Comodule.projectiveOrbitPointsSheaf (H := G.obj) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := G) m hm) := by
  -- Chevalley's coset criterion supplies an orbit whose line has stabilizer `H`.
  obtain ⟨V, _, _, _, _, m', hm', ⟨e'⟩, hstab⟩ :=
    I.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints_and_mem_iff
  -- Every stabilizer of a line is a closed subgroup of `G`, so its rational points are solvable,
  -- and the orbit of `[m']` is closed in the whole projective space.
  have hG := geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed G.obj
  have : IsProper (Comodule.projectiveOrbitToSpec (H := G) m' hm') :=
    hB.isProper_projectiveOrbitToSpec_of_forall_mem_isSolvable m' hm' I hIB hstab isClosed_univ
      (Set.subset_univ _) fun _ _ _ ↦
        (geometricallySolvablePointsCommHopfAlgProperty_quotient k G.obj _ hG).isSolvable
  -- Properness does not depend on the orbit representing `G/H`.
  exact (Comodule.isProper_projectiveOrbitToSpec_iff_of_fppfHomogeneousQuotient_iso I e' e).mp this

/-- The reduction of a closed overgroup of a Borel still contains the Borel and maps
surjectively to the overgroup on underlying scheme points. -/
private theorem exists_reduced_overgroup {P B : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hPB : P ≤ B) :
    ∃ (K : HopfIdeal k G) (hPK : P ≤ K), K ≤ B ∧
      IsReduced (FiniteTypeCommHopfAlgCat.quotient G K) ∧
      Surjective (quotientSpecMapOfLe G.obj hPK).hom.hom.left := by
  let q := mkQuotient G.obj P
  have hq := mkQuotient_surjective G.obj P
  let N := reduction k (FiniteTypeCommHopfAlgCat.quotient G P)
  let K := N.comapOfSurjective q.hom hq
  have hker : kerOfSurjective q.hom hq = P := by
    simpa only [q, hom_mkQuotient] using kerOfSurjective_mkBialgHom P
  have hPK : P ≤ K := by
    rw [← hker, ← comapOfSurjective_bot]
    exact comapOfSurjective_mono q.hom hq bot_le
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient G B) :=
    (smoothCommHopfAlgProperty_iff _).mp ((isBorelOverAlgClosed_iff k G B).mp hB).2.prop.smooth
  have hredB : IsReduced (G ⧸ B.toIdeal) :=
    isReduced_of_smooth k (FiniteTypeCommHopfAlgCat.quotient G B)
  have hmap : (B.map q.hom).comapOfSurjective q.hom hq = B := by
    simpa only [q, hom_mkQuotient] using comapOfSurjective_map_mkBialgHom hPB
  have : IsReduced ((FiniteTypeCommHopfAlgCat.quotient G P) ⧸ (B.map q.hom).toIdeal) := by
    apply (q.isReduced_quotient_comapOfSurjective_iff hq _).mp
    rwa [hmap]
  have hKB : K ≤ B := by
    rw [← hmap]
    exact comapOfSurjective_mono q.hom hq (reduction_le_of_isReduced_quotient k _ _)
  refine ⟨K, hPK, hKB, (q.isReduced_quotient_comapOfSurjective_iff hq N).mpr inferInstance, ?_⟩
  rw [quotientSpecMapOfLe_def, hopfSpec_map_hom_hom_left]
  constructor
  -- By `Spec.map_apply`, the underlying map of spectra is the prime-ideal comap of the
  -- coordinate quotient.
  have hcomap : Function.Surjective
      (PrimeSpectrum.comap (quotientMapOfLe G.obj hPK).hom.toAlgHom.toRingHom) := by
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _
      (quotientMapOfLe_surjective G.obj hPK), quotientMapOfLe_ker G.obj hPK,
      map_comapOfSurjective N q.hom hq, reduction_toIdeal, PrimeSpectrum.zeroLocus_nilradical]
  intro x
  obtain ⟨y, hy⟩ := hcomap x
  exact ⟨y, (Spec.map_apply (CommRingCat.ofHom _) y).trans hy⟩

/-- A proper closed stabilizer in a nonsolvable group gives a proper quotient by a closed
overgroup of a conjugate of the Borel. -/
private theorem exists_proper_overgroup [IsReduced G] {B : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B)
    (hG : ¬ Group.IsSolvable (WithConv (G →ₐ[k] k))) :
    ∃ (P : HopfIdeal k G) (_ : P ≠ ⊥) (g : WithConv (G →ₐ[k] k)),
      P ≤ B.conjugate g ∧
      ∃ (Y : Over (Spec (.of k))) (eP : fppfHomogeneousQuotient G.obj P ≅ CommAlgCat.pointsSheaf Y),
        IsProper Y.hom ∧ Flat (representedQuotientProjection G.obj P eP).left := by
  classical
  have h := mt
    (fun horbit ↦ Comodule.isSolvable_points_of_forall_stabilizerHopfIdeal_eq_bot_of_isClosed
      (H := G) horbit k) hG
  simp only [not_forall] at h
  obtain ⟨M, _, _, _, _, m, hm, hclosed, hP⟩ := h
  have hBorel := ((isBorelOverAlgClosed_iff k G B).mp hB).2.prop
  obtain ⟨g, hg⟩ := hBorel.exists_conjugate_le fun I _ _ _ ↦
    exists_conjugate_le_of_isClosed_projectiveOrbit (H := G) _ I m hm hclosed
      (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm)
  let eP := Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints (H := G.obj) m hm
  refine ⟨_, hP, g⁻¹, ?_, _, eP,
    Comodule.isProper_projectiveOrbitToSpec_of_isClosed M m hm hclosed, ?_⟩
  · simpa using conjugate_mono g⁻¹ hg
  · have he :=
      Comodule.fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoLineOrbitPoints_hom
        (H := G.obj) m hm
    rw [← Comodule.projectiveOrbitQuotientProjection_def,
      Comodule.projectiveOrbitQuotientProjection_eq_of_comp_hom _ m hm eP he]
    exact Comodule.instFlatToProjectiveOrbit (H := G) m hm

/-- The induction step: completeness for Borel quotients of proper reduced closed subgroups
implies completeness for Borel quotients of the ambient group. -/
private theorem isProper_borelQuotient_of_induction [IsReduced G]
    (ih : ∀ (K : HopfIdeal k G), K ≠ ⊥ → [IsReduced (FiniteTypeCommHopfAlgCat.quotient G K)] →
      ∀ (J : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient G K)),
        IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient G K) J →
        ∀ {Z : Over (Spec (.of k))},
          (fppfHomogeneousQuotient (FiniteTypeCommHopfAlgCat.quotient G K).obj J ≅
            CommAlgCat.pointsSheaf Z) → IsProper Z.hom)
    {B : HopfIdeal k G} (hB : IsBorelOverAlgClosed k G B)
    {X : Over (Spec (.of k))}
    (e : fppfHomogeneousQuotient G.obj B ≅ CommAlgCat.pointsSheaf X) :
    IsProper X.hom := by
  obtain ⟨V, _, _, _, _, v, hv, ⟨eV⟩⟩ :=
    B.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  apply (isProper_overHom_iff_of_fppfHomogeneousQuotient_iso G.obj B eV e).mp
  by_cases hsolv : Group.IsSolvable (WithConv (G →ₐ[k] k))
  · exact hB.isProper_projectiveOrbitToSpec_of_le_of_isSolvable le_rfl eV
  obtain ⟨P, hP, g, hPB, Y, eP, hp, hflat⟩ := exists_proper_overgroup hB hsolv
  let B' := B.conjugate g
  have hB' := hB.conjugate g
  obtain ⟨K, hPK, hKB, hred, hsurj⟩ := exists_reduced_overgroup hB' hPB
  have hK : K ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPK))
  have hB'K := hB'.map_of_le hKB
  obtain ⟨W, _, _, _, _, w, hw, ⟨eW⟩⟩ :=
    (B'.map (mkQuotient G.obj K).hom).exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  have hproperW : IsProper (Over.mk (Comodule.projectiveOrbitToSpec (H := _) w hw)).hom :=
    ih K hK _ hB'K eW
  obtain ⟨U, _, _, _, _, z, hz, ⟨eU⟩⟩ :=
    B'.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  have : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  have : QuasiCompact (representedQuotientProjection G.obj P eP).left :=
    quasiCompact_of_compactSpace (X := Spec (.of G.obj)) _
  have :=
    universallyClosed_fppfHomogeneousQuotientSchemeMap_of_universallyClosed_hom hPK hKB eU eP eW
  have hclosedU : UniversallyClosed (Comodule.projectiveOrbitToSpec (H := G) z hz) := by
    let f := fppfHomogeneousQuotientSchemeMap G.obj (hPK.trans hKB) eU eP
    have hcomp : UniversallyClosed (f.left ≫ Y.hom) := inferInstance
    rwa [Over.w] at hcomp
  have hproperU : IsProper (Comodule.projectiveOrbitToSpec (H := G) z hz) := ⟨⟩
  exact Comodule.isProper_projectiveOrbitToSpec_of_conjugate_le (g := g) le_rfl eU eV

omit [IsAlgClosed k] in
/-- Every scheme representing the homogeneous quotient of a reduced finite-type affine group
by a Borel subgroup over an algebraically closed field is proper over that field. -/
theorem IsBorelOverAlgClosed.isProper_hom [IsReduced G] {B : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) {X : Over (Spec (.of k))}
    (e : fppfHomogeneousQuotient G.obj B ≅ CommAlgCat.pointsSheaf X) : IsProper X.hom := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k G B).mp hB).1
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  suffices H : ∀ (D : Ideal G) (A : FiniteTypeCommHopfAlgCat.{u, u} k) (f : G ⟶ A),
        Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f) →
        RingHom.ker (FiniteTypeCommHopfAlgCat.toBialgHom f).toAlgHom.toRingHom = D →
        ∀ [IsReduced A] (I : HopfIdeal k A), IsBorelOverAlgClosed k A I →
        ∀ {Y : Over (Spec (.of k))},
          (fppfHomogeneousQuotient A.obj I ≅ CommAlgCat.pointsSheaf Y) → IsProper Y.hom by
    exact H ⊥ G (𝟙 G) Function.surjective_id
      ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id) B hB e
  intro D
  induction D using WellFoundedGT.induction with
  | ind D ih =>
    intro A f hf hD _ I hI Y eI
    refine isProper_borelQuotient_of_induction (fun K hK _ J hJ Z eZ ↦ ?_) hI eI
    let p := FiniteTypeCommHopfAlgCat.mkQuotient A K
    have hp := mkQuotient_surjective A.obj K
    have hlt : (⊥ : Ideal A) < K.toIdeal :=
      lt_of_le_of_ne bot_le (fun he ↦ hK (le_bot_iff.mp (toIdeal_le_toIdeal.mp he.ge)))
    have hker : RingHom.ker (FiniteTypeCommHopfAlgCat.toBialgHom (f ≫ p)).toAlgHom.toRingHom =
        K.toIdeal.comap (FiniteTypeCommHopfAlgCat.toBialgHom f).toAlgHom.toRingHom := by
      rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.comp_toAlgHom]
      exact (RingHom.comap_ker _ _).symm.trans
        (congrArg (Ideal.comap _) (FiniteTypeCommHopfAlgCat.mkQuotient_ker A K))
    refine ih _ ?_ _ (f ≫ p) (hp.comp hf) rfl J hJ eZ
    rw [hker, ← hD, RingHom.ker_eq_comap_bot]
    exact (Ideal.orderEmbeddingOfSurjective _ hf).strictMono hlt

end TauCeti.HopfIdeal
