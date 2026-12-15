/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Fppf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.Basic
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Comparison of the affine and scheme fpqc sites

The algebraic fpqc topology on opposite commutative algebras is the topology induced by
relative spectrum from the big fpqc topology over the base scheme. In particular, restricting
an fpqc sheaf to affine test schemes uses the algebraic topology, including nonreduced test
algebras.

The comparison uses finite affine refinements of quasi-compact flat covers. The construction
of the relative spectrum site follows the affine fppf site in
`TauCeti.Algebra.Category.CommAlgCat.Fppf`.

## References

* [The Stacks Project, Tag 022A](https://stacks.math.columbia.edu/tag/022A), fpqc coverings.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti

universe u

/-- The product of a finite family of ring maps is faithfully flat exactly when the corresponding
family of affine scheme morphisms is flat and jointly surjective. -/
theorem faithfullyFlat_pi_iff_mem_flat_precoverage {ι : Type*} [_root_.Finite ι]
    {A : CommRingCat.{u}} {B : ι → CommRingCat.{u}} (f : ∀ i, A ⟶ B i) :
    (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat ↔
      Presieve.ofArrows (fun i ↦ Spec (B i)) (fun i ↦ Spec.map (f i)) ∈
        Scheme.precoverage @Flat (Spec A) := by
  refine (faithfullyFlat_pi_iff _).trans ?_
  refine Iff.trans ?_ (Scheme.ofArrows_mem_precoverage_iff (@Flat.{u})
    (f := fun i ↦ Spec.map (f i))).symm
  simp only [Set.mem_range, Spec.map_apply]
  exact and_comm.trans (and_congr Iff.rfl (forall_congr' fun i ↦
    (HasRingHomProperty.Spec_iff (P := @Flat.{u}) (φ := f i)).symm))

namespace CommAlgCat

variable (R : Type u) [CommRing R]

/-- Affine schemes over the base are cover-dense for the big fpqc topology. -/
instance isCoverDense_algSpec_fpqc :
    (algSpec (CommRingCat.of R)).IsCoverDense
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) :=
  isCoverDense_algSpec_of_le R Scheme.zariskiTopology_le_fpqcTopology

variable {R}

-- Instance search misses Mathlib's instances at `algSpec (CommRingCat.of R)`.
noncomputable local instance : (algSpec (CommRingCat.of R)).Full :=
  (algSpec.fullyFaithful (R := CommRingCat.of R)).full

local instance : (algSpec (CommRingCat.of R)).Faithful :=
  (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful

private theorem fpqcTopology_le_inducedTopology :
    fpqcTopology R ≤ (algSpec (CommRingCat.of R)).inducedTopology
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) := by
  intro A S hS
  obtain ⟨n, B, f, hf, hSf⟩ := mem_fpqcTopology_iff.mp hS
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  have hcover : Sieve.ofArrows
      (fun i ↦ (algSpec (CommRingCat.of R)).obj (op (B i)))
      (fun i ↦ (algSpec (CommRingCat.of R)).map (f i).op) ∈
        (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) _ := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    let 𝒰 : (Spec (CommRingCat.of A.unop)).Cover (Scheme.precoverage @Flat.{u}) :=
      { I₀ := Fin n
        X i := Spec (CommRingCat.of (B i))
        f i := Spec.map (CommRingCat.ofHom (f i).hom.toRingHom)
        mem₀ := (faithfullyFlat_pi_iff_mem_flat_precoverage _).mp hf }
    have (i : Fin n) : QuasiCompact (𝒰.f i) :=
      inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (f i).hom.toRingHom)))
    have : Scheme.JointlySurjective (Scheme.precoverage @Flat.{u}) :=
      Scheme.instJointlySurjectivePrecoverage (P := @Flat.{u})
    have : QuasiCompactCover 𝒰.toPreZeroHypercover :=
      QuasiCompactCover.of_finite (𝒰 := 𝒰)
    have h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage _ :=
      ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.mpr inferInstance, 𝒰.mem₀⟩
    exact Precoverage.generate_mem_toGrothendieck h𝒰
  apply GrothendieckTopology.superset_covering _ _ hcover
  rw [← Sieve.functorPushforward_ofArrows]
  exact Sieve.functorPushforward_monotone _ _
    ((Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr hSf))

private theorem mem_fpqcTopology_of_scheme_cover {A : (CommAlgCat.{u} R)ᵒᵖ}
    {S : Sieve A}
    (hS : S.functorPushforward (algSpec (CommRingCat.of R)) ∈
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) _) :
    S ∈ fpqcTopology R A := by
  let F := algSpec (CommRingCat.of R)
  rw [GrothendieckTopology.mem_over_iff,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨P, hP, hPS⟩ := hS
  obtain ⟨𝒰, hqc, rfl⟩ :=
    (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover (P := @Flat.{u})).mp hP
  have : QuasiCompactCover 𝒰.toPreZeroHypercover := hqc
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u}) (Q := @RingHom.Flat)
  have := IsZariskiLocalAtSource.respectsLeft_isOpenImmersion (P := @Flat.{u})
  have : CompactSpace (F.obj A).left :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of A.unop)))
  obtain ⟨𝒱, v, hfin, -⟩ := QuasiCompactCover.exists_hom (P := @Flat.{u}) 𝒰
  have : _root_.Finite 𝒱.I₀ := hfin
  let φ (i : 𝒱.I₀) : CommRingCat.of R ⟶ 𝒱.X i :=
    Spec.preimage (𝒱.cover.f i ≫ (F.obj A).hom)
  let (i : 𝒱.I₀) : Algebra R (𝒱.X i) := (φ i).hom.toAlgebra
  let B (i : 𝒱.I₀) : CommAlgCat.{u} R := .of R (𝒱.X i)
  have hφ (i : 𝒱.I₀) :
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒱.X i))) = 𝒱.cover.f i ≫ (F.obj A).hom := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    exact Spec.map_preimage _
  let g (i : 𝒱.I₀) : F.obj (op (B i)) ⟶ F.obj A := Over.homMk (𝒱.cover.f i) (hφ i).symm
  let f (i : 𝒱.I₀) : A.unop ⟶ B i := (F.preimage (g i)).unop
  have hf (i : 𝒱.I₀) :
      Spec.map (CommRingCat.ofHom (f i).hom.toRingHom) = 𝒱.cover.f i := by
    exact congrArg Over.Hom.left (F.map_preimage (g i))
  have hff : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat := by
    apply (faithfullyFlat_pi_iff_mem_flat_precoverage
      (fun i ↦ CommRingCat.ofHom (f i).hom.toRingHom)).mpr
    simp only [hf]
    exact 𝒱.cover.mem₀
  apply (fpqcTopology R).superset_covering ((Sieve.generate_le_iff _ _).mpr
    (Presieve.ofArrows_le_iff.mpr ?_)) (generate_ofArrows_mem_fpqcTopology f hff)
  intro i
  have hi : Sieve.overEquiv (F.obj A) (S.functorPushforward F) (𝒱.cover.f i) := by
    rw [← v.w₀ i]
    exact (Sieve.overEquiv (F.obj A) (S.functorPushforward F)).downward_closed
      (hPS _ _ ⟨v.s₀ i⟩) (v.h₀ i)
  exact (mem_iff_overEquiv_functorPushforward_algSpec S (F.preimage (g i))).mpr (by
    rw [F.map_preimage]
    exact hi)

/-- The algebraic affine fpqc topology is induced from the big fpqc topology over the base. -/
theorem fpqcTopology_eq_inducedTopology :
    fpqcTopology R = (algSpec (CommRingCat.of R)).inducedTopology
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) := by
  refine le_antisymm fpqcTopology_le_inducedTopology fun A S hS ↦ ?_
  exact mem_fpqcTopology_of_scheme_cover
    ((Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).mp hS)

/-- Relative spectrum is continuous from the algebraic affine fpqc site to the big fpqc site. -/
instance isContinuous_algSpec_fpqc :
    (algSpec (CommRingCat.of R)).IsContinuous (fpqcTopology R)
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) := by
  rw [fpqcTopology_eq_inducedTopology]
  infer_instance

/-- The algebraic affine fpqc topology is subcanonical. -/
noncomputable instance fpqcTopology_subcanonical : (fpqcTopology R).Subcanonical := by
  rw [fpqcTopology_eq_inducedTopology]
  exact GrothendieckTopology.subcanonical_of_full_of_faithful
    (algSpec (CommRingCat.of R)) _ (Scheme.fpqcTopology.over (Spec (CommRingCat.of R)))

/-- Relative spectra form a dense subsite for the algebraic affine fpqc topology. -/
instance isDenseSubsite_algSpec_fpqc :
    (algSpec (CommRingCat.of R)).IsDenseSubsite (fpqcTopology R)
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) := by
  rw [fpqcTopology_eq_inducedTopology]
  infer_instance

/-- An algebraic affine sieve covers exactly when its image in schemes covers. -/
theorem mem_fpqcTopology_iff_functorPushforward {A : (CommAlgCat.{u} R)ᵒᵖ} {S : Sieve A} :
    S ∈ fpqcTopology R A ↔ S.functorPushforward (algSpec (CommRingCat.of R)) ∈
      (Scheme.fpqcTopology.over (Spec (CommRingCat.of R))) _ := by
  rw [fpqcTopology_eq_inducedTopology]
  exact Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _

end CommAlgCat

end TauCeti
