/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.BranchTuple
public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Boundary.Basic
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.InvariantDivisor
public import TauCeti.Geometry.Toric.Algebraic.Fan.Hirzebruch
public import TauCeti.Geometry.Toric.Algebraic.Fan.Point
public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic

import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Ideal.Maps
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Toric boundary strata, relative strict normal crossings, and branch tuples

For a finite fan `Φ` and commutative ring `R`, building on `Boundary.Basic`, this file proves:
* Over a Noetherian domain, `Φ.rayIdealSheaf R ρ` is the reduced vanishing ideal of
  `closure {Φ.rayGenericPoint R ρ}`; over a nontrivial ring these sheaves are proper and distinct.
* Over a nontrivial ring, `D_J` is nonempty iff all rays of `J` lie in a common cone (for a
  regular fan, iff they span a cone of `Φ`, which is then unique).
* Whenever `J` is the exact ray set of a cone, `D_J` is integral over a domain and geometrically
  integral over any commutative ring.
* For a regular fan over any ring `R`, `D_J` is smooth of relative dimension
  `Module.finrank ℤ N - J.card` and relative codimension `J.card`, so the toric boundary is
  relative strict normal crossings over `Spec R`.
* For a regular fan over a nontrivial ring, `(Φ.boundarySNCData R).branchTuple J` splits as a
  coproduct of strata over injections `c : J ↪ Φ.Ray` whose images span a cone, is empty when
  `Module.finrank ℤ N < Fintype.card J`, and over a domain these index its connected components.
* Checks on `pointFan`, `ℙ¹ × ℙ¹` (`Fan.hirzebruch b 0 hi`), and `ℙ²` (`Fan.projectiveSpace`).

## References

* W. Fulton, *Introduction to Toric Varieties*, §§3.1–3.3.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.2 and 4.1.
* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra Scheme
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

universe u

/-! ### Local algebra and scheme helpers -/

section LocalHelpers

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ)
  (R : Type u) [CommRing R]

private lemma addSaturated_biInf_rayCharacterFace (J : Set (ToricRay σ)) :
    (⨅ ρ ∈ J, rayCharacterFace hi hσ ρ).AddSaturated :=
  .iInf fun ρ ↦ .iInf fun _ ↦ addSaturated_rayCharacterFace hi hσ ρ

private lemma biSup_rayChartIdeal_eq_faceIdeal (J : Set (ToricRay σ)) :
    (⨆ ρ ∈ J, rayChartIdeal hi hσ R ρ) = (⨅ ρ ∈ J, rayCharacterFace hi hσ ρ).faceIdeal R := by
  have hsat := addSaturated_biInf_rayCharacterFace hi hσ J
  refine le_antisymm (iSup₂_le fun ρ hρ ↦ (rayChartIdeal_le_iff hi hσ R ρ _).mpr fun m hm ↦ ?_)
    ((AddSubmonoid.faceIdeal_le_iff _ _).mpr fun m hm ↦ ?_)
  · rw [AddSubmonoid.single_mem_faceIdeal_iff _ hsat]
    refine Or.inr fun hmem ↦ hm.ne' ((mem_rayCharacterFace hi hσ ρ m).mp ?_)
    exact (AddSubmonoid.mem_iInf.mp (AddSubmonoid.mem_iInf.mp hmem ρ)) hρ
  · simp only [AddSubmonoid.mem_iInf, not_forall] at hm; obtain ⟨ρ, hρ, hnot⟩ := hm
    have hpos : 0 < m.val (primitiveGenerator hi hσ ρ) :=
      (apply_primitiveGenerator_nonneg hi hσ ρ m).lt_of_ne'
        fun h ↦ hnot ((mem_rayCharacterFace hi hσ ρ m).mpr h)
    exact (le_biSup (fun ρ' ↦ rayChartIdeal hi hσ R ρ') hρ)
      ((single_mem_rayChartIdeal_iff hi hσ R ρ m 1).mpr (Or.inr hpos))

private lemma biSup_rayChartIdeal_ne_top [Nontrivial R] (J : Set (ToricRay σ)) :
    (⨆ ρ ∈ J, rayChartIdeal hi hσ R ρ) ≠ ⊤ := by
  rw [biSup_rayChartIdeal_eq_faceIdeal]; intro htop
  have hmem : (1 : affineChartRing R hi σ) ∈
      (⨅ ρ ∈ J, rayCharacterFace hi hσ ρ).faceIdeal R := htop ▸ Submodule.mem_top
  rw [AddMonoidAlgebra.one_def, AddSubmonoid.single_mem_faceIdeal_iff _
    (addSaturated_biInf_rayCharacterFace hi hσ J)] at hmem
  exact hmem.elim one_ne_zero (· <| zero_mem _)

private lemma comap_faceAffineChartRingMap_biSup_rayChartIdeal (hτσ : τ.IsFaceOf σ)
    (S : Set (ToricRay τ)) :
    (⨆ ρ ∈ S, rayChartIdeal hi (hσ.of_isFaceOf hτσ) R ρ).comap (faceAffineChartRingMap R hi hτσ) =
      ⨆ ρ ∈ S, rayChartIdeal hi hσ R (ToricRay.faceEmbedding hτσ ρ) := by classical
  set ι := AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le)
  have hmap : faceAffineChartRingMap R hi hτσ = mapDomainAlgHom R R ι := by
    apply AlgHom.toLinearMap_injective; ext m : 2; simp [faceAffineChartRingMap_single, ι]
  have hcoeff (f : affineChartRing R hi σ) (m : dualSemigroup hi σ) :
      (mapDomainAlgHom R R ι f).coeff (ι m) = f.coeff m := by
    rw [mapDomainAlgHom_apply, mapDomain, coeff_ofCoeff]
    exact Finsupp.mapDomain_apply_of_injective (AddSubmonoid.inclusion_injective _) _ _
  have hsatτ := addSaturated_biInf_rayCharacterFace hi (hσ.of_isFaceOf hτσ) S
  have hsatσ : (⨅ ρ ∈ S, rayCharacterFace hi hσ (ToricRay.faceEmbedding hτσ ρ)).AddSaturated :=
    .iInf fun ρ ↦ .iInf fun _ ↦ addSaturated_rayCharacterFace hi hσ (ToricRay.faceEmbedding hτσ ρ)
  have hface_eq : (⨆ ρ ∈ S, rayChartIdeal hi hσ R (ToricRay.faceEmbedding hτσ ρ)) =
      (⨅ ρ ∈ S, rayCharacterFace hi hσ (ToricRay.faceEmbedding hτσ ρ)).faceIdeal R := by
    simpa only [iSup_image, iInf_image] using
      biSup_rayChartIdeal_eq_faceIdeal hi hσ R (ToricRay.faceEmbedding hτσ '' S)
  rw [biSup_rayChartIdeal_eq_faceIdeal, hface_eq]; ext f
  rw [Ideal.mem_comap, AddSubmonoid.mem_faceIdeal_iff _ hsatτ,
    AddSubmonoid.mem_faceIdeal_iff _ hsatσ, hmap]
  refine ⟨fun h ⟨m, hm⟩ ↦ (hcoeff f m).symm.trans (h ⟨ι m, by
    simp only [AddSubmonoid.mem_iInf, mem_rayCharacterFace] at hm ⊢
    intro ρ hρ; rw [← primitiveGenerator_faceEmbedding hi hσ hτσ ρ]; exact hm ρ hρ⟩),
    fun h ⟨m, hm⟩ ↦ ?_⟩
  by_cases hmσ : m.val ∈ dualSemigroup hi σ
  · simp only [AddSubmonoid.mem_iInf, mem_rayCharacterFace] at hm
    exact (hcoeff f ⟨m.val, hmσ⟩).trans (h ⟨⟨m.val, hmσ⟩, by
      simpa only [AddSubmonoid.mem_iInf, mem_rayCharacterFace,
        primitiveGenerator_faceEmbedding hi hσ hτσ] using hm⟩)
  · simp only [RingHom.coe_coe, mapDomainAlgHom_apply, mapDomain, coeff_ofCoeff]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨n, hn⟩ ↦ hmσ (hn ▸ n.property)

private noncomputable def ofIdealSpecSubschemeIso {A : CommRingCat.{u}} (I : Ideal A) :
    (IdealSheafData.ofIdealSpec I).subscheme ≅ Spec (.of (A ⧸ I)) :=
  let q : Spec (.of (A ⧸ I)) ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hker : q.ker = IdealSheafData.ofIdealSpec I := by
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  { hom := IsClosedImmersion.lift q (IdealSheafData.ofIdealSpec I).subschemeι
      (by rw [hker, IdealSheafData.ker_subschemeι])
    inv := IsClosedImmersion.lift (IdealSheafData.ofIdealSpec I).subschemeι q
      (by rw [IdealSheafData.ker_subschemeι, hker])
    hom_inv_id := by
      rw [← cancel_mono (IdealSheafData.ofIdealSpec I).subschemeι]
      simp [IsClosedImmersion.lift_fac]
    inv_hom_id := by rw [← cancel_mono q]; simp [IsClosedImmersion.lift_fac] }

private lemma isDominant_subschemeMap_of_comap_eq {A B : CommRingCat.{u}} {f : A ⟶ B}
    {I : Ideal A} {J : Ideal B} (hIJ : J.comap f.hom = I)
    (hle : IdealSheafData.ofIdealSpec I ≤ (IdealSheafData.ofIdealSpec J).map (Spec.map f)) :
    IsDominant (IdealSheafData.subschemeMap (IdealSheafData.ofIdealSpec J)
      (IdealSheafData.ofIdealSpec I) (Spec.map f) hle) := by
  let g := Ideal.quotientMap J f.hom hIJ.ge
  have hginj : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).mpr <|
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ ▸ hx)
  let φ := IdealSheafData.subschemeMap
    (IdealSheafData.ofIdealSpec J) (IdealSheafData.ofIdealSpec I) (Spec.map f) hle
  have hcomm : (ofIdealSpecSubschemeIso J).inv ≫ φ ≫ (ofIdealSpecSubschemeIso I).hom =
      Spec.map (CommRingCat.ofHom g) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))]
    have hq (C : CommRingCat.{u}) (K : Ideal C) :
        (ofIdealSpecSubschemeIso K).inv ≫ (IdealSheafData.ofIdealSpec K).subschemeι =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) := IsClosedImmersion.lift_fac _ _ _
    have hinv : (ofIdealSpecSubschemeIso I).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        (IdealSheafData.ofIdealSpec I).subschemeι := by rw [← hq, Iso.hom_inv_id_assoc]
    rw [Category.assoc, Category.assoc, hinv, IdealSheafData.subschemeMap_subschemeι,
      ← Category.assoc, hq, ← Spec.map_comp, ← Spec.map_comp]; congr 1
  have hdense : DenseRange (Spec.map (CommRingCat.ofHom g)) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr <| by
      rw [(RingHom.injective_iff_ker_eq_bot g).mp hginj]; exact bot_le
  exact ⟨fun x ↦ by
    have him := mem_closure_image (ofIdealSpecSubschemeIso I).inv.continuous.continuousAt
      (hcomm.symm ▸ hdense ((ofIdealSpecSubschemeIso I).hom x))
    have hx : (ofIdealSpecSubschemeIso I).inv ((ofIdealSpecSubschemeIso I).hom x) = x :=
      congrArg (fun ψ ↦ ψ.base x) (ofIdealSpecSubschemeIso I).hom_inv_id
    refine closure_mono ?_ (hx ▸ him); rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨(ofIdealSpecSubschemeIso J).inv z, (congrArg (fun ψ ↦ ψ.base z)
      (show ((ofIdealSpecSubschemeIso J).inv ≫ φ ≫ (ofIdealSpecSubschemeIso I).hom) ≫
        (ofIdealSpecSubschemeIso I).inv = (ofIdealSpecSubschemeIso J).inv ≫ φ by simp)).symm⟩⟩

private lemma isIntegral_ofIdealSpec_subscheme {A : CommRingCat.{u}} (I : Ideal A) [I.IsPrime] :
    IsIntegral (IdealSheafData.ofIdealSpec I).subscheme :=
  IsIntegral.of_isIso (ofIdealSpecSubschemeIso I).inv

private lemma isDominant_subschemeMap_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y}
    {I I' : X.IdealSheafData} {J J' : Y.IdealSheafData} (hf : f = g) (hI : I = I') (hJ : J = J')
    (hle : J ≤ I.map f) (hle' : J' ≤ I'.map g)
    (hdom : IsDominant (IdealSheafData.subschemeMap I' J' g hle')) :
    IsDominant (IdealSheafData.subschemeMap I J f hle) := by
  subst hf; subst hI; subst hJ; exact hdom

private lemma nonempty_subscheme_iff_ne_top {X : Scheme.{u}} (I : X.IdealSheafData) :
    Nonempty I.subscheme ↔ I ≠ ⊤ := by
  rw [ne_eq, ← I.support_eq_bot_iff, ← TopologicalSpace.Closeds.coe_eq_empty, ← I.range_subschemeι,
    ← Set.not_nonempty_iff_eq_empty, not_not, Set.range_nonempty_iff_nonempty]

private noncomputable def sigmaIsoSubtypeOfIsEmpty {α : Type*} [Small.{u} α]
    (X : α → Scheme.{u}) (p : α → Prop) (he : ∀ a, ¬ p a → IsEmpty (X a)) :
    (∐ fun a : {a : α // p a} ↦ X a.val) ≅ ∐ X := by classical exact {
    hom := Sigma.desc fun a ↦ Sigma.ι X a.val
    inv := Sigma.desc fun a ↦
      if h : p a then Sigma.ι (fun b : {b : α // p b} ↦ X b.val) ⟨a, h⟩
      else (isInitial_iff_isEmpty.mpr (he a h)).some.to _
    hom_inv_id := Sigma.hom_ext _ _ fun ⟨a, ha⟩ ↦ by simp [ha]
    inv_hom_id := Sigma.hom_ext _ _ fun a ↦ by
      by_cases h : p a; · simp [h]
      · exact (isInitial_iff_isEmpty.mpr (he a h)).some.hom_ext _ _ }

end LocalHelpers

/-! ### Ray ideal sheaves as reduced closures of codimension-one orbits -/

section RayDivisors

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- Over a Noetherian domain, `Φ.rayIdealSheaf R ρ` coincides with the reduced vanishing ideal
sheaf of the closure of `Φ.rayGenericPoint R ρ`. -/
theorem Fan.rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint (R : Type u) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] (ρ : Φ.Ray) :
    Φ.rayIdealSheaf R ρ = IdealSheafData.vanishingIdeal
      ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩ := by
  have hchart (σ : Φ.cones) : (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) =
      (IdealSheafData.vanishingIdeal
        ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩).comap
        (Φ.affineChartι R σ) := by
    by_cases h : ρ.toCone ≤ σ
    · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ h,
        Φ.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_le R ρ σ h]
    · rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ h,
        Φ.comap_affineChartι_vanishingIdeal_rayGenericPoint_of_not_le R ρ σ h]
  refine IdealSheafData.ext_of_comap_openCover (Φ.affineChartOpenCover R) fun σ ↦ ?_
  rw [Φ.affineChartOpenCover_f R σ]; exact hchart σ

/-- Over a Noetherian domain, the support of `Φ.rayIdealSheaf R ρ` is the closure of
`Φ.rayGenericPoint R ρ`. -/
@[simp]
theorem Fan.support_rayIdealSheaf (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (ρ : Φ.Ray) : (Φ.rayIdealSheaf R ρ).support =
      ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩ := by
  rw [Φ.rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint R ρ, IdealSheafData.support_vanishingIdeal]

private lemma rayIdealSheaf_ne_top_of_comap_eq_top (R : Type u) [CommRing R] [Nontrivial R]
    {ρ : Φ.Ray} (h : (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R ρ.toCone) = ⊤) : False := by
  rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ ρ.toCone le_rfl] at h
  set A : CommRingCat.{u} := .of (affineChartRing R Φ.lattice ρ.toCone.val)
  have hbi : (⨆ τ ∈ ({ρ.toToricRay Φ ρ.toCone le_rfl} : Set _),
      rayChartIdeal Φ.lattice (Φ.isToricCone ρ.toCone.property) R τ) = ⊤ := by
    simpa only [iSup_singleton] using IdealSheafData.ofIdealSpec_injective
      (h.trans (IdealSheafData.ofIdealSpec_top (R := A)).symm)
  exact biSup_rayChartIdeal_ne_top Φ.lattice (Φ.isToricCone ρ.toCone.property) R _ hbi

/-- Over a nontrivial ring, every ray ideal sheaf `Φ.rayIdealSheaf R ρ` is proper. -/
theorem Fan.rayIdealSheaf_ne_top (R : Type u) [CommRing R] [Nontrivial R] (ρ : Φ.Ray) :
    Φ.rayIdealSheaf R ρ ≠ ⊤ := fun htop ↦
  rayIdealSheaf_ne_top_of_comap_eq_top Φ R <| by rw [htop, IdealSheafData.comap_top]

/-- Over a nontrivial ring, distinct rays define distinct global ray ideal sheaves. -/
theorem Fan.rayIdealSheaf_injective (R : Type u) [CommRing R] [Nontrivial R] :
    Function.Injective (Φ.rayIdealSheaf R) := fun ρ₁ ρ₂ h ↦ by
  have hle {a b : Φ.Ray} (hab : Φ.rayIdealSheaf R a = Φ.rayIdealSheaf R b) :
      b.toCone ≤ a.toCone := by_contra fun hnot ↦
    rayIdealSheaf_ne_top_of_comap_eq_top Φ R (ρ := a) <| by
      rw [hab, Φ.comap_affineChartι_rayIdealSheaf_of_not_le R b a.toCone hnot]
  exact Subtype.ext (le_antisymm (hle h.symm) (hle h))

end RayDivisors

/-! ### Nonemptiness and cone-span characterization of boundary strata -/

section StrataNonempty

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- Over a nontrivial ring, `D_J` is proper exactly when all rays of `J` lie in a common cone. -/
theorem Fan.boundaryStratum_ne_top_iff (R : Type u) [CommRing R] [Nontrivial R]
    (J : Finset Φ.Ray) :
    Φ.boundaryStratum R J ≠ ⊤ ↔ ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ := by
  refine ⟨fun hne ↦ by_contra fun h ↦ hne ?_, fun ⟨σ, hσ⟩ htop ↦ ?_⟩
  · push Not at h
    have hchart (σ : Φ.cones) : (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) =
        (⊤ : (Φ.finiteFanScheme R).IdealSheafData).comap (Φ.affineChartι R σ) := by
      rw [IdealSheafData.comap_top]
      exact Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ (h σ)
    refine IdealSheafData.ext_of_comap_openCover (Φ.affineChartOpenCover R) fun σ ↦ ?_
    rw [Φ.affineChartOpenCover_f R σ]; exact hchart σ
  · set A : CommRingCat.{u} := .of (affineChartRing R Φ.lattice σ.val)
    have h : (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) =
        IdealSheafData.ofIdealSpec (R := A) ⊤ := by
      rw [htop, IdealSheafData.comap_top, IdealSheafData.ofIdealSpec_top]
    rw [Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hσ] at h
    exact biSup_rayChartIdeal_ne_top Φ.lattice (Φ.isToricCone σ.property) R _
      (IdealSheafData.ofIdealSpec_injective h)

/-- Over a nontrivial ring, `D_J = ⊤` exactly when no cone of `Φ` contains every ray of `J`. -/
theorem Fan.boundaryStratum_eq_top_iff (R : Type u) [CommRing R] [Nontrivial R]
    (J : Finset Φ.Ray) : Φ.boundaryStratum R J = ⊤ ↔ ∀ σ : Φ.cones, ∃ ρ ∈ J, ¬ ρ.toCone ≤ σ := by
  rw [← not_iff_not, not_forall]
  simpa only [not_exists, not_and, not_not] using Φ.boundaryStratum_ne_top_iff R J

/-- Over a nontrivial ring, `D_J` is nonempty exactly when all rays of `J` lie in a common cone. -/
theorem Fan.nonempty_boundaryStratum_subscheme_iff (R : Type u) [CommRing R] [Nontrivial R]
    (J : Finset Φ.Ray) :
    Nonempty (Φ.boundaryStratum R J).subscheme ↔ ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ :=
  (nonempty_subscheme_iff_ne_top _).trans (Φ.boundaryStratum_ne_top_iff R J)

/-- Over a nontrivial ring, `D_J` is empty iff no cone of `Φ` contains every ray of `J`. -/
theorem Fan.isEmpty_boundaryStratum_subscheme_iff (R : Type u) [CommRing R] [Nontrivial R]
    (J : Finset Φ.Ray) :
    IsEmpty (Φ.boundaryStratum R J).subscheme ↔ ∀ σ : Φ.cones, ∃ ρ ∈ J, ¬ ρ.toCone ≤ σ := by
  rw [← not_nonempty_iff, Φ.nonempty_boundaryStratum_subscheme_iff R J]; push Not; rfl

/-- If `τ` is a cone whose rays are exactly `J`, then `τ` is their supremum. -/
theorem Fan.iSup_ray_toCone_eq_of_forall_le {J : Finset Φ.Ray} {τ : Φ.cones}
    (hτJ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J) : (⨆ ρ ∈ J, ρ.toCone.val) = τ.val := by
  refine le_antisymm (iSup₂_le fun ρ hρ ↦ Subtype.coe_le_coe.mpr ((hτJ ρ).mpr hρ)) ?_
  have h := Φ.isToricCone τ.property; rw [← ToricRay.iSup_toPointedCone h.fg h.salient]
  exact iSup_le fun ν ↦ (Fan.Ray.toCone_ofToricRay Φ τ ν).symm.trans_le <|
    le_biSup (fun ρ : Φ.Ray ↦ ρ.toCone.val) ((hτJ _).mp (Fan.Ray.toCone_ofToricRay_le Φ τ ν))

private lemma exists_cone_rays_eq_of_iSup_mem {Φ : Fan i} (hΦ : Φ.IsRegular)
    {J : Finset Φ.Ray} (hmem : (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones) :
    ∃ τ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J := by
  let τ : Φ.cones := ⟨⨆ ρ ∈ J, ρ.toCone.val, hmem⟩
  have hσ : ∀ ρ ∈ J, ρ.toCone ≤ τ := fun ρ hρ ↦
    Subtype.mk_le_mk.mpr (le_biSup (fun ρ' : Φ.Ray ↦ ρ'.toCone.val) hρ)
  obtain ⟨τ', hτ'le, hτ'⟩ :=
    Φ.exists_cone_rays_eq ((Fan.isRegular_iff.mp hΦ τ.val τ.property).isSimplicial Φ.lattice) hσ
  have hle : τ ≤ τ' := Subtype.mk_le_mk.mpr <|
    iSup₂_le fun ρ hρ ↦ Subtype.coe_le_coe.mpr ((hτ' ρ).mpr hρ)
  exact ⟨τ, fun ρ ↦ (le_antisymm hτ'le hle ▸ hτ' ρ).trans Finset.mem_coe⟩

/-- On a regular fan, a finite set `J` of rays lies in a common cone iff `J` is the exact ray set
of some cone `τ` of `Φ`. -/
theorem Fan.IsRegular.exists_cone_forall_le_iff_exists_cone_rays_eq {Φ : Fan i} (hΦ : Φ.IsRegular)
    (J : Finset Φ.Ray) : (∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) ↔
      ∃ τ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J := ⟨fun ⟨σ, hσ⟩ ↦ by
    obtain ⟨τ, _, hτ⟩ :=
      Φ.exists_cone_rays_eq ((Fan.isRegular_iff.mp hΦ σ.val σ.property).isSimplicial Φ.lattice) hσ
    exact ⟨τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ, fun ρ hρ ↦ (hτ ρ).mpr hρ⟩⟩

/-- On a regular fan, a finite set `J` of rays lies in a common cone iff they span a cone of `Φ`. -/
theorem Fan.IsRegular.exists_cone_forall_le_iff_iSup_mem_cones {Φ : Fan i} (hΦ : Φ.IsRegular)
    (J : Finset Φ.Ray) : (∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) ↔
      (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones := by
  rw [hΦ.exists_cone_forall_le_iff_exists_cone_rays_eq]
  exact ⟨fun ⟨τ, hτ⟩ ↦ (Φ.iSup_ray_toCone_eq_of_forall_le hτ).symm ▸ τ.property,
    exists_cone_rays_eq_of_iSup_mem hΦ⟩

/-- On a regular fan over a nontrivial ring, `D_J` is nonempty iff the rays of `J` span a cone. -/
theorem Fan.IsRegular.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones {Φ : Fan i}
    (hΦ : Φ.IsRegular) (R : Type u) [CommRing R] [Nontrivial R] (J : Finset Φ.Ray) :
    Nonempty (Φ.boundaryStratum R J).subscheme ↔ (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones :=
  (Φ.nonempty_boundaryStratum_subscheme_iff R J).trans
    (hΦ.exists_cone_forall_le_iff_iSup_mem_cones J)

/-- On a regular fan over a nontrivial ring, the cone spanned by a nonempty `D_J` is unique. -/
theorem Fan.IsRegular.existsUnique_cone_of_nonempty_boundaryStratum {Φ : Fan i} (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] [Nontrivial R] {J : Finset Φ.Ray}
    (hJ : Nonempty (Φ.boundaryStratum R J).subscheme) :
    ∃! τ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J := by
  obtain ⟨τ, hτ⟩ := (hΦ.exists_cone_forall_le_iff_exists_cone_rays_eq J).mp
    ((Φ.nonempty_boundaryStratum_subscheme_iff R J).mp hJ)
  exact ⟨τ, hτ, fun τ' hτ' ↦ le_antisymm
    (Φ.le_iff_forall_ray_le.mpr fun ρ hρ ↦ (hτ ρ).mpr ((hτ' ρ).mp hρ))
    (Φ.le_iff_forall_ray_le.mpr fun ρ hρ ↦ (hτ' ρ).mpr ((hτ ρ).mp hρ))⟩

end StrataNonempty

/-! ### Irreducibility, integrality, and geometric integrality of boundary strata -/

section StrataIntegral

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

private lemma image_raySlice_eq_of_cone_rays_eq {J : Finset Φ.Ray} {τ σ : Φ.cones}
    (hτJ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J) (hτσ : τ.val.IsFaceOf σ.val) :
    ToricRay.faceEmbedding hτσ '' (Φ.raySlice J τ : Set (ToricRay τ.val)) =
      (Φ.raySlice J σ : Set (ToricRay σ.val)) := by
  ext ν; constructor
  · rintro ⟨μ, hμ, rfl⟩
    rw [Finset.mem_coe, Φ.mem_raySlice] at hμ ⊢
    convert hμ using 1; apply Subtype.ext; apply Subtype.ext
    rw [Fan.Ray.toCone_ofToricRay, Fan.Ray.toCone_ofToricRay, ToricRay.toPointedCone_faceEmbedding]
  · intro hν; have hνJ : Fan.Ray.ofToricRay Φ σ ν ∈ J := Φ.mem_raySlice.mp (Finset.mem_coe.mp hν)
    have hle : (Fan.Ray.ofToricRay Φ σ ν).toCone ≤ τ := (hτJ _).mpr hνJ
    refine ⟨(Fan.Ray.ofToricRay Φ σ ν).toToricRay Φ τ hle,
      by rw [Finset.mem_coe, Φ.mem_raySlice, Fan.Ray.ofToricRay_toToricRay]; exact hνJ,
      ToricRay.toPointedCone_injective <| (ToricRay.toPointedCone_faceEmbedding hτσ _).trans <|
        (Fan.Ray.toPointedCone_toToricRay Φ _ τ hle).trans (Fan.Ray.toCone_ofToricRay Φ σ ν)⟩

private lemma isIntegral_comap_boundaryStratum (R : Type u) [CommRing R] [IsDomain R]
    (J : Finset Φ.Ray) (σ : Φ.cones) (hσ : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    IsIntegral ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subscheme := by
  rw [Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hσ]
  have := (Φ.isToricCone σ.property).isPrime_biSup_rayChartIdeal Φ.lattice R
    (Φ.raySlice J σ : Set _); exact isIntegral_ofIdealSpec_subscheme _

private lemma isDominant_boundaryStratum_faceMap (R : Type u) [CommRing R]
    {J : Finset Φ.Ray} {τ σ : Φ.cones}
    (hτJ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J) (hτσ : τ ≤ σ)
    (hle : (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) ≤
      ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ)).map
        (faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property hτσ))) :
    IsDominant (Scheme.IdealSheafData.subschemeMap
      ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ))
      ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ))
      (faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property hτσ)) hle) := by
  let hface := Φ.isFaceOf_of_le σ.property τ.property hτσ
  have hτ_le : ∀ ρ ∈ J, ρ.toCone ≤ τ := fun ρ hρ ↦ (hτJ ρ).mpr hρ
  have hσ_le : ∀ ρ ∈ J, ρ.toCone ≤ σ := fun ρ hρ ↦ (hτ_le ρ hρ).trans hτσ
  have hcom : (⨆ μ ∈ (Φ.raySlice J τ : Set _),
      rayChartIdeal Φ.lattice (Φ.isToricCone τ.property) R μ).comap
        (faceAffineChartRingMap R Φ.lattice hface) =
      ⨆ ν ∈ (Φ.raySlice J σ : Set _), rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ν := by
    rw [comap_faceAffineChartRingMap_biSup_rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R
      hface, ← image_raySlice_eq_of_cone_rays_eq Φ hτJ hface, iSup_image]
  let φ : CommRingCat.of (affineChartRing R Φ.lattice σ.val) ⟶
      .of (affineChartRing R Φ.lattice τ.val) :=
    CommRingCat.ofHom (faceAffineChartRingMap R Φ.lattice hface).toRingHom
  have hle' : Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R Φ.lattice σ.val))
      (⨆ ν ∈ (Φ.raySlice J σ : Set _), rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ν) ≤
      (Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R Φ.lattice τ.val))
        (⨆ μ ∈ (Φ.raySlice J τ : Set _),
          rayChartIdeal Φ.lattice (Φ.isToricCone τ.property) R μ)).map (Spec.map φ) := by
    rw [Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_ofIdealSpec]
    exact (Scheme.IdealSheafData.ofIdealSpec_le_iff _ _).mpr (hcom ▸ Ideal.map_comap_le)
  exact isDominant_subschemeMap_of_eq (faceAffineChartMap_def R Φ.lattice hface)
    (Φ.comap_affineChartι_boundaryStratum_of_forall_le R J τ hτ_le)
    (Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hσ_le) hle hle'
    (isDominant_subschemeMap_of_comap_eq (f := φ) hcom hle')

private lemma forall_le_of_mem_support_comap (R : Type u) [CommRing R] {J : Finset Φ.Ray}
    {σ : Φ.cones} {z : affineChart R Φ.lattice σ.val}
    (hz : z ∈ ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).support) :
    ∀ ρ ∈ J, ρ.toCone ≤ σ := by by_contra! hnot; exact (by
    rw [Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ hnot,
      Scheme.IdealSheafData.support_top] at hz; exact hz)

private lemma forall_le_of_subscheme_point (R : Type u) [CommRing R] {J : Finset Φ.Ray}
    {σ : Φ.cones} {z : affineChart R Φ.lattice σ.val} {x : (Φ.boundaryStratum R J).subscheme}
    (hz : Φ.affineChartι R σ z = (Φ.boundaryStratum R J).subschemeι x) :
    ∀ ρ ∈ J, ρ.toCone ≤ σ := forall_le_of_mem_support_comap Φ R (σ := σ) (z := z) <| by
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_preimage, hz, ← (Φ.boundaryStratum R J).range_subschemeι]; exact ⟨x, rfl⟩

private lemma isDominant_boundaryStratum_subschemeMap (R : Type u) [CommRing R]
    {J : Finset Φ.Ray} {τ : Φ.cones} (hτJ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J) :
    IsDominant (IdealSheafData.subschemeMap ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ))
      (Φ.boundaryStratum R J) (Φ.affineChartι R τ) ((Φ.boundaryStratum R J).le_map_comap _)) :=
  ⟨fun x ↦ by
    let D := Φ.boundaryStratum R J
    let ι (σ : Φ.cones) := IdealSheafData.subschemeMap (D.comap (Φ.affineChartι R σ)) D
      (Φ.affineChartι R σ) (D.le_map_comap _)
    obtain ⟨σ, z, hz⟩ := Φ.exists_affineChartι_apply_eq R (D.subschemeι x)
    have hτσ : τ ≤ σ :=
      Φ.le_iff_forall_ray_le.mpr fun ρ hρ ↦ forall_le_of_subscheme_point Φ R hz ρ ((hτJ ρ).mp hρ)
    have hpb := D.isPullback_comap_subschemeι (Φ.affineChartι R σ)
    obtain ⟨w, hw⟩ := Scheme.Pullback.exists_preimage_pullback z x hz
    have hιy : ι σ (hpb.isoPullback.inv w) = x :=
      (congrArg (fun φ ↦ φ.base w) hpb.isoPullback_inv_snd).trans hw.2
    have hface := Φ.isFaceOf_of_le σ.property τ.property hτσ
    have hle : D.comap (Φ.affineChartι R σ) ≤
        (D.comap (Φ.affineChartι R τ)).map (faceAffineChartMap R Φ.lattice hface) :=
      IdealSheafData.le_map_iff_comap_le.mpr <| by
        rw [← IdealSheafData.comap_comp, Φ.faceAffineChartMap_comp_affineChartι R hface]
    let ψ := IdealSheafData.subschemeMap (D.comap (Φ.affineChartι R τ))
      (D.comap (Φ.affineChartι R σ)) (faceAffineChartMap R Φ.lattice hface) hle
    have hcomp : ψ ≫ ι σ = ι τ := by
      rw [← cancel_mono D.subschemeι, Category.assoc, IdealSheafData.subschemeMap_subschemeι,
        IdealSheafData.subschemeMap_subschemeι_assoc,
        Φ.faceAffineChartMap_comp_affineChartι R hface, IdealSheafData.subschemeMap_subschemeι]
    have hcl := mem_closure_image (ι σ).continuous.continuousAt
      ((isDominant_boundaryStratum_faceMap Φ R hτJ hτσ hle).denseRange (hpb.isoPullback.inv w))
    rwa [hιy, ← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hcomp] at hcl⟩

private lemma isReduced_boundaryStratum_subscheme (R : Type u) [CommRing R] [IsDomain R]
    (J : Finset Φ.Ray) : IsReduced (Φ.boundaryStratum R J).subscheme := by
  let D := Φ.boundaryStratum R J
  let 𝒰 : D.subscheme.OpenCover := (Φ.affineChartOpenCover R).pullback₁ D.subschemeι
  refine (IsReduced.iff_of_openCover _ 𝒰).mpr fun σ ↦ ?_
  let σ' : Φ.cones := σ
  have hiso : (D.comap (Φ.affineChartι R σ')).subscheme ≅ 𝒰.X σ :=
    (D.isPullback_comap_subschemeι (Φ.affineChartι R σ')).flip.isoPullback ≪≫ eqToIso (by
      change pullback D.subschemeι (Φ.affineChartι R σ') =
        pullback D.subschemeι ((Φ.affineChartOpenCover R).f σ')
      rw [Φ.affineChartOpenCover_f R σ']; rfl)
  by_cases hσ_le : ∀ ρ ∈ J, ρ.toCone ≤ σ'
  · have := isIntegral_comap_boundaryStratum Φ R J σ' hσ_le
    have : IsIntegral (𝒰.X σ) := IsIntegral.of_isIso hiso.hom; infer_instance
  · push Not at hσ_le
    have : IsEmpty (D.comap (Φ.affineChartι R σ')).subscheme := by
      rw [Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ' hσ_le]
      exact not_nonempty_iff.mp ((nonempty_subscheme_iff_ne_top ⊤).not.mpr (not_not.mpr rfl))
    have : IsEmpty (𝒰.X σ) := Function.isEmpty hiso.inv.base
    exact ⟨fun U ↦ by have : U = ⊥ := Subsingleton.elim _ _; subst this; infer_instance⟩

/-- When `J` is the exact ray set of a cone `τ` of `Φ` and `R` is a domain, `D_J` is integral. -/
theorem Fan.isIntegral_boundaryStratum_subscheme_of_cone_rays_eq (R : Type u) [CommRing R]
    [IsDomain R] {J : Finset Φ.Ray} {τ : Φ.cones} (hτJ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J) :
    IsIntegral (Φ.boundaryStratum R J).subscheme := by
  have := isIntegral_comap_boundaryStratum Φ R J τ fun ρ hρ ↦ (hτJ ρ).mpr hρ
  let ιτ := IdealSheafData.subschemeMap ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ))
    (Φ.boundaryStratum R J) (Φ.affineChartι R τ) ((Φ.boundaryStratum R J).le_map_comap _)
  have : IsDominant ιτ := isDominant_boundaryStratum_subschemeMap Φ R hτJ
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨ιτ.irreducibleSpace_of_isDominant, isReduced_boundaryStratum_subscheme Φ R J⟩

/-- When `J` is the exact ray set of a cone `τ`, `D_J` has geometrically integral fibres. -/
theorem Fan.geometricallyIntegral_boundaryStratum_of_cone_rays_eq (R : Type u) [CommRing R]
    {J : Finset Φ.Ray} {τ : Φ.cones} (hτJ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J) :
    GeometricallyIntegral ((Φ.boundaryStratum R J).subschemeι ≫ Φ.finiteFanSchemeToSpec R) where
  geometrically_isIntegral := by
    rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]; intro K _ _
    have hpb := IdealSheafData.isPullback_subschemeMap_of_eq
      (Φ.comap_finiteFanSchemeMap_boundaryStratum R K J).symm (Φ.isPullback_finiteFanSchemeMap R K)
    have := Φ.isIntegral_boundaryStratum_subscheme_of_cone_rays_eq K hτJ
    exact IsIntegral.of_isIso hpb.isoPullback.hom

/-- On a regular fan over a domain, a boundary stratum whose rays span a cone is integral. -/
theorem Fan.IsRegular.isIntegral_boundaryStratum_subscheme {Φ : Fan i} (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] [IsDomain R] {J : Finset Φ.Ray}
    (hJ : (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones) : IsIntegral (Φ.boundaryStratum R J).subscheme :=
  let ⟨_, hτJ⟩ := exists_cone_rays_eq_of_iSup_mem hΦ hJ
  Φ.isIntegral_boundaryStratum_subscheme_of_cone_rays_eq R hτJ

/-- On a regular fan, a boundary stratum whose rays span a cone is geometrically integral. -/
theorem Fan.IsRegular.geometricallyIntegral_boundaryStratum {Φ : Fan i} (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] {J : Finset Φ.Ray} (hJ : (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones) :
    GeometricallyIntegral ((Φ.boundaryStratum R J).subschemeι ≫ Φ.finiteFanSchemeToSpec R) :=
  let ⟨_, hτJ⟩ := exists_cone_rays_eq_of_iSup_mem hΦ hJ
  Φ.geometricallyIntegral_boundaryStratum_of_cone_rays_eq R hτJ

end StrataIntegral

/-! ### Relative strict normal crossings of the toric boundary over `Spec R` -/

section RelativeSNCHelpers

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i) (R : Type u) [CommRing R]

private noncomputable def regularChartCoordULift {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {r l : ℕ} {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ) :
    MvPolynomial (ULift.{u} (Fin (r + l))) R →ₐ[R] affineChartRing R hi σ :=
  (regularChartCoord R hi hσ hb e).comp (MvPolynomial.renameEquiv R Equiv.ulift).toAlgHom

private noncomputable def regularChartToAffineSpace {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {r l : ℕ} {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ) :
    affineChart R hi σ ⟶ 𝔸(ULift.{u} (Fin (r + l)); Spec (.of R)) :=
  Spec.map (CommRingCat.ofHom (regularChartCoordULift hi R hσ hb e).toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin (r + l))) (.of R)).inv

private lemma etale_regularChartToAffineSpace {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {r l : ℕ} {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ) :
    Etale (regularChartToAffineSpace hi R hσ hb e) := by
  have h1 : RingHom.Etale (MvPolynomial.renameEquiv R Equiv.ulift :
      MvPolynomial (ULift.{u} (Fin (r + l))) R ≃ₐ[R] _).toAlgHom.toRingHom :=
    RingHom.Etale.of_bijective (MvPolynomial.renameEquiv R Equiv.ulift).bijective
  have het := RingHom.Etale.stableUnderComposition _ _ h1 (etale_regularChartCoord R hi hσ hb e)
  have : Etale (Spec.map (CommRingCat.ofHom (regularChartCoordULift hi R hσ hb e).toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het
  rw [regularChartToAffineSpace]; infer_instance

private lemma regularChartToAffineSpace_over {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {r l : ℕ} {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ) :
    regularChartToAffineSpace hi R hσ hb e ≫
        (𝔸(ULift.{u} (Fin (r + l)); Spec (.of R)) ↘ Spec (.of R)) =
      Spec.algebraMap R (affineChartRing R hi σ) := by
  rw [regularChartToAffineSpace, Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext
    (regularChartCoordULift hi R hσ hb e).commutes)

private lemma comap_regularChartToAffineSpace_coordHyperplane {σ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) {r l : ℕ} {b : Module.Basis (ToricRay σ ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ) (j : Fin r) :
    (AffineSpace.coordHyperplane (Spec (.of R))
        (ULift.up (Fin.castLE (Nat.le_add_right r l) j))).comap
        (regularChartToAffineSpace hi R hσ hb e) =
      IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi σ))
        (rayChartIdeal hi hσ R (e j)) := by
  rw [AffineSpace.coordHyperplane_def, regularChartToAffineSpace, IdealSheafData.comap_comp,
    IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton,
    AffineSpace.SpecIso_inv_appTop_coord]
  have hspec : IdealSheafData.ofIdealTop (Ideal.span
      {(ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin (r + l))) R))).inv
        (MvPolynomial.X (ULift.up (Fin.castLE (Nat.le_add_right r l) j)))}) =
      IdealSheafData.ofIdealSpec (R := .of (MvPolynomial (ULift.{u} (Fin (r + l))) R))
        (Ideal.span {MvPolynomial.X (ULift.up (Fin.castLE (Nat.le_add_right r l) j))}) := by
    rw [IdealSheafData.ofIdealSpec, Ideal.map_span, Set.image_singleton]
  rw [hspec, IdealSheafData.comap_ofIdealSpec, Ideal.map_span, Set.image_singleton,
    CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, regularChartCoordULift,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    Equiv.ulift_apply, regularChartCoord_X_castLE]
  have hmap := map_regularChartRingEquiv_rayChartIdeal R hi hσ hb (e j)
  rw [RingEquiv.toRingHom_eq_coe] at hmap; congr 1
  rw [← (rayChartIdeal hi hσ R (e j)).map_of_equiv (regularChartRingEquiv R hi hσ hb).toRingEquiv,
    hmap, Ideal.map_span, Set.image_singleton]; simp

private lemma comap_regularChartToAffineSpace_coordStratum {Φ : Fan i}
    (J : Finset Φ.Ray) (σ : Φ.cones) (hle : ∀ ρ ∈ J, ρ.toCone ≤ σ)
    {r l : ℕ} {b : Module.Basis (ToricRay σ.val ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ))) (e : Fin r ≃ ToricRay σ.val) :
    let g : ToricRay σ.val → ULift.{u} (Fin (r + l)) :=
      fun τ ↦ ULift.up (Fin.castLE (Nat.le_add_right r l) (e.symm τ))
    (⨆ a ∈ (Φ.raySlice J σ).image g, AffineSpace.coordHyperplane (Spec (.of R)) a).comap
        (regularChartToAffineSpace Φ.lattice R (Φ.isToricCone σ.property) hb e) =
      (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) := by classical
  intro g; let hσ := Φ.isToricCone σ.property
  rw [Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hle]
  change (⨆ a ∈ (Φ.raySlice J σ).image g,
      AffineSpace.coordHyperplane (Spec (.of R)) a).comap _ =
    IdealSheafData.ofIdealSpec (R := .of (affineChartRing R Φ.lattice σ.val))
      (⨆ τ ∈ Φ.raySlice J σ, rayChartIdeal Φ.lattice hσ R τ)
  induction (Φ.raySlice J σ) using Finset.induction_on with
  | empty =>
    simp only [Finset.image_empty, Finset.notMem_empty, iSup_false, iSup_bot,
      IdealSheafData.comap_bot, IdealSheafData.ofIdealSpec, Ideal.map_bot]
    exact ((IdealSheafData.ofIdealTop_eq_bot_iff ⊥).mpr rfl).symm
  | insert τ s _ ih =>
    rw [Finset.image_insert, Finset.iSup_insert, Finset.iSup_insert, IdealSheafData.comap_sup,
      IdealSheafData.ofIdealSpec_sup, ih,
      show g τ = ULift.up (Fin.castLE (Nat.le_add_right r l) (e.symm τ)) from rfl,
      comap_regularChartToAffineSpace_coordHyperplane Φ.lattice R hσ hb e, Equiv.apply_symm_apply]

private lemma smoothOfRelativeDimension_comap_boundaryStratum {Φ : Fan i} (hΦ : Φ.IsRegular)
    (J : Finset Φ.Ray) (σ : Φ.cones) :
    SmoothOfRelativeDimension (Module.finrank ℤ N - J.card)
      (((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subschemeι ≫
        Spec.algebraMap R (affineChartRing R Φ.lattice σ.val)) := by classical
  by_cases hle : ∀ ρ ∈ J, ρ.toCone ≤ σ
  · let hσ := Fan.isRegular_iff.mp hΦ σ.val σ.property
    obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
    have := ToricRay.finite_of_fg hσ.fg; have := Fintype.ofFinite (ToricRay σ.val)
    let r := Fintype.card (ToricRay σ.val)
    let e : Fin r ≃ ToricRay σ.val := (Fintype.equivFin (ToricRay σ.val)).symm
    let g : ToricRay σ.val → ULift.{u} (Fin (r + l)) :=
      fun τ ↦ ULift.up (Fin.castLE (Nat.le_add_right r l) (e.symm τ))
    let K : Finset (ULift.{u} (Fin (r + l))) := (Φ.raySlice J σ).image g
    let f := regularChartToAffineSpace Φ.lattice R hσ.toIsToricCone hb e
    let S := ⨆ a ∈ K, AffineSpace.coordHyperplane (Spec (.of R)) a
    have hKcard : K.card = J.card := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦
        e.symm.injective (Fin.castLE_injective _ (ULift.up.inj h)), Φ.card_raySlice hle]
    have hcomap : S.comap f = (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) :=
      comap_regularChartToAffineSpace_coordStratum R J σ hle hb e
    have : Etale f := etale_regularChartToAffineSpace Φ.lattice R hσ.toIsToricCone hb e
    have hpb := S.isPullback_comap_subschemeι f
    have := AffineSpace.smoothOfRelativeDimension_coordStratum (Spec (.of R)) K
    have hdim : Fintype.card (ULift.{u} (Fin (r + l))) - K.card = Module.finrank ℤ N - J.card := by
      rw [Fintype.card_ulift, Fintype.card_fin, hKcard, Module.finrank_eq_card_basis b,
        Fintype.card_sum, Fintype.card_fin]
    have : Etale (IdealSheafData.subschemeMap (S.comap f) S f (S.le_map_comap f)) :=
      MorphismProperty.of_isPullback hpb (P := @Etale) inferInstance
    rw [← regularChartToAffineSpace_over Φ.lattice R hσ.toIsToricCone hb e]; refine hdim ▸ ?_
    change SmoothOfRelativeDimension _
      (((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subschemeι ≫ f ≫ _)
    rw [← IdealSheafData.eqToHom_subschemeι hcomap.symm, Category.assoc,
      ← Category.assoc _ f, hpb.w, Category.assoc, ← Category.assoc]
    have hsm : SmoothOfRelativeDimension (0 + (Fintype.card (ULift.{u} (Fin (r + l))) - K.card))
        ((eqToHom (congrArg IdealSheafData.subscheme hcomap.symm) ≫
          IdealSheafData.subschemeMap (S.comap f) S f (S.le_map_comap f)) ≫
          S.subschemeι ≫ (𝔸(ULift.{u} (Fin (r + l)); Spec (.of R)) ↘ Spec (.of R))) := inferInstance
    rwa [zero_add] at hsm
  · push Not at hle
    have : IsEmpty ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subscheme := by
      rw [Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ hle]
      exact not_nonempty_iff.mp ((nonempty_subscheme_iff_ne_top ⊤).not.mpr (not_not.mpr rfl))
    exact ⟨fun x ↦ isEmptyElim x⟩

private lemma card_le_finrank_of_forall_le {Φ : Fan i} (hΦ : Φ.IsRegular) {J : Finset Φ.Ray}
    {σ : Φ.cones} (hle : ∀ ρ ∈ J, ρ.toCone ≤ σ) : J.card ≤ Module.finrank ℤ N := by
  obtain ⟨l, b, _⟩ := (Fan.isRegular_iff.mp hΦ σ.val σ.property).exists_basis_sum
  have := ToricRay.finite_of_fg (Φ.isToricCone σ.property).fg
  have := Fintype.ofFinite (ToricRay σ.val)
  rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, ← Φ.card_raySlice hle]
  exact le_trans (Finset.card_le_univ _) (Nat.le_add_right _ _)

end RelativeSNCHelpers

section RelativeSNC

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- On a regular fan over any commutative ring `R`, `D_J` is smooth over `Spec R` of relative
dimension `Module.finrank ℤ N - J.card`. -/
theorem Fan.IsRegular.smoothOfRelativeDimension_boundaryStratum (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] (J : Finset Φ.Ray) :
    SmoothOfRelativeDimension (Module.finrank ℤ N - J.card)
      ((Φ.boundaryStratum R J).subschemeι ≫ Φ.finiteFanSchemeToSpec R) := by
  let D := Φ.boundaryStratum R J
  let 𝒰 : D.subscheme.OpenCover := (Φ.affineChartOpenCover R).pullback₁ D.subschemeι
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension _) 𝒰]; intro σ
  let σ' : Φ.cones := σ
  have hpb := (D.isPullback_comap_subschemeι (Φ.affineChartι R σ')).flip
  have hcov : (Φ.affineChartOpenCover R).f σ' = Φ.affineChartι R σ' := Φ.affineChartOpenCover_f R σ'
  have hX : 𝒰.X σ = pullback D.subschemeι (Φ.affineChartι R σ') := by
    change pullback D.subschemeι ((Φ.affineChartOpenCover R).f σ') = _
    generalize hcov = h; cases h; rfl
  let hiso : 𝒰.X σ ≅ (D.comap (Φ.affineChartι R σ')).subscheme := eqToIso hX ≪≫ hpb.isoPullback.symm
  have heq : 𝒰.f σ ≫ D.subschemeι ≫ Φ.finiteFanSchemeToSpec R =
      hiso.hom ≫ (D.comap (Φ.affineChartι R σ')).subschemeι ≫
        Spec.algebraMap R (affineChartRing R Φ.lattice σ'.val) := by
    rw [← Φ.affineChartι_finiteFanSchemeToSpec R σ']; simp only [← Category.assoc]; congr 1
    simp only [hiso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc hpb.isoPullback.inv, hpb.isoPullback_inv_snd, ← pullback.condition]
    change pullback.fst D.subschemeι ((Φ.affineChartOpenCover R).f σ') ≫ D.subschemeι =
      eqToHom hX ≫ pullback.fst D.subschemeι (Φ.affineChartι R σ') ≫ D.subschemeι
    generalize hcov = h; cases h; exact (Category.id_comp _).symm
  rw [heq]; have := smoothOfRelativeDimension_comap_boundaryStratum R hΦ J σ'
  have hsm : SmoothOfRelativeDimension (0 + (Module.finrank ℤ N - J.card))
      (hiso.hom ≫ (D.comap (Φ.affineChartι R σ')).subschemeι ≫
        Spec.algebraMap R (affineChartRing R Φ.lattice σ'.val)) := inferInstance
  rwa [zero_add] at hsm

/-- On a regular fan over any commutative ring `R`, `D_J` has smooth relative codimension `J.card`
over `Spec R`. -/
theorem Fan.IsRegular.isSmoothOfRelativeCodimension_boundaryStratum (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] (J : Finset Φ.Ray) :
    (Φ.boundaryStratum R J).IsSmoothOfRelativeCodimension (Φ.finiteFanSchemeToSpec R) J.card := by
  have := hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec R
  have := hΦ.smoothOfRelativeDimension_boundaryStratum R J
  rw [IdealSheafData.isSmoothOfRelativeCodimension_iff]
  refine ⟨SmoothOfRelativeDimension.smooth (Module.finrank ℤ N - J.card) _, fun y ↦
    ⟨⊤, Module.finrank ℤ N, Module.finrank ℤ N - J.card, trivial,
      IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (Module.finrank ℤ N)) ‹_› _,
      IsZariskiLocalAtSource.comp
        (P := @SmoothOfRelativeDimension (Module.finrank ℤ N - J.card)) ‹_› _, by
        obtain ⟨σ, _, hz⟩ := Φ.exists_affineChartι_apply_eq R ((Φ.boundaryStratum R J).subschemeι y)
        have := card_le_finrank_of_forall_le hΦ (forall_le_of_subscheme_point Φ R hz); omega⟩⟩

/-- On a regular fan, `Φ.boundarySNCData R` is relatively transverse over `Spec R`. -/
theorem Fan.IsRegular.isRelativeTransverse_boundarySNCData (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] :
    (Φ.boundarySNCData R).IsRelativeTransverse (Φ.finiteFanSchemeToSpec R) := by
  rw [SNCData.isRelativeTransverse_iff]; intro K _
  rw [Φ.boundarySNCData_stratum,
    show K.card = (K.map Φ.rayCardEquiv.toEmbedding).card from (Finset.card_map _).symm]
  exact hΦ.isSmoothOfRelativeCodimension_boundaryStratum R _

/-- Over any ring `R`, the toric boundary of a regular fan is relative SNC over `Spec R`. -/
theorem Fan.IsRegular.isRelativeStrictNormalCrossings_boundaryIdealSheaf (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] :
    (Φ.boundaryIdealSheaf R).IsRelativeStrictNormalCrossings (Φ.finiteFanSchemeToSpec R) := by
  rw [IdealSheafData.isRelativeStrictNormalCrossings_iff]
  exact ⟨hΦ.smooth_finiteFanSchemeToSpec R, Φ.boundarySNCData R,
    hΦ.boundaryIdealSheaf_eq_boundarySNCData_divisor R, hΦ.isRelativeTransverse_boundarySNCData R⟩

end RelativeSNC

/-! ### Ordered branch tuples and connected components -/

section BranchTuples

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private lemma iSup_mem_map_univ {J : Type} [Fintype J] (c : J ↪ Φ.Ray) :
    (⨆ ρ ∈ Finset.univ.map c, ρ.toCone.val) = ⨆ j : J, (c j).toCone.val := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, iSup_exists]
  rw [iSup_comm]; simp only [iSup_iSup_eq_right]

/-- On a regular fan over a nontrivial ring, `(Φ.boundarySNCData R).branchTuple J` decomposes as
the coproduct of the nonempty boundary strata indexed by injections `c : J ↪ Φ.Ray` whose images
span a cone of `Φ`. -/
noncomputable def Fan.IsRegular.branchTupleIsoSigma (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] [Nontrivial R] (J : Type) [Fintype J] :
    (∐ fun c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
      (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) ≅
      (Φ.boundarySNCData R).branchTuple J := by
  let eIdx : (J ↪ Φ.Ray) ≃ (J ↪ (Φ.boundarySNCData R).ι) :=
    Equiv.embeddingCongr (Equiv.refl J) Φ.rayCardEquiv.symm
  have hstr (c : J ↪ Φ.Ray) : (Φ.boundarySNCData R).stratum (Finset.univ.map (eIdx c)) =
      Φ.boundaryStratum R (Finset.univ.map c) := by
    dsimp only [Fan.boundarySNCData]; rw [Scheme.SNCData.stratum_def, Fan.boundaryStratum_def]
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun ρ hρ ↦ ?_)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
      change Φ.rayIdealSheaf R (Φ.rayCardEquiv (Φ.rayCardEquiv.symm (c k))) ≤ _
      rw [Φ.rayCardEquiv.apply_symm_apply]
      exact le_biSup (Φ.rayIdealSheaf R) (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hρ; dsimp only
      exact le_trans (le_of_eq (congrArg (Φ.rayIdealSheaf R)
        (Φ.rayCardEquiv.apply_symm_apply (c k)).symm))
        (le_biSup (fun j ↦ Φ.rayIdealSheaf R (Φ.rayCardEquiv j))
          (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩))
  exact sigmaIsoSubtypeOfIsEmpty
      (fun c : J ↪ Φ.Ray ↦ (Φ.boundaryStratum R (Finset.univ.map c)).subscheme)
      (fun c ↦ (⨆ j : J, (c j).toCone.val) ∈ Φ.cones)
      (fun c hc ↦ by
        rw [← not_nonempty_iff, hΦ.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones R,
          iSup_mem_map_univ]; exact hc) ≪≫
    (Sigma.mapIso fun c ↦ eqToIso (congrArg Scheme.IdealSheafData.subscheme (hstr c).symm)) ≪≫
    Limits.Sigma.reindex eIdx (fun c' : J ↪ (Φ.boundarySNCData R).ι ↦
      ((Φ.boundarySNCData R).stratum (Finset.univ.map c')).subscheme) ≪≫
    (Φ.boundarySNCData R).branchTupleIso J

/-- On a regular fan over a nontrivial ring, `(Φ.boundarySNCData R).branchTuple J` is nonempty iff
`J` injects into rays spanning a cone of `Φ`. -/
theorem Fan.IsRegular.nonempty_branchTuple_iff (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] [Nontrivial R] (J : Type) [Finite J] :
    Nonempty ((Φ.boundarySNCData R).branchTuple J) ↔
      ∃ c : J ↪ Φ.Ray, (⨆ j : J, (c j).toCone.val) ∈ Φ.cones := by
  have := Fintype.ofFinite J
  rw [← (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (hΦ.branchTupleIsoSigma R J))).nonempty_congr]
  refine ⟨fun ⟨x⟩ ↦ let ⟨c, _, _⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ x
    ⟨c.val, c.property⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hne : Nonempty (Φ.boundaryStratum R (Finset.univ.map c)).subscheme := by
    rw [hΦ.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones R, iSup_mem_map_univ]; exact hc
  exact ⟨(Sigma.ι (fun c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
    (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) ⟨c, hc⟩).base hne.some⟩

/-- On a regular fan over any ring, `branchTuple J` is empty when `Module.finrank ℤ N < #J`. -/
theorem Fan.IsRegular.isEmpty_branchTuple_of_finrank_lt (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] (J : Type) [Fintype J] (hlt : Module.finrank ℤ N < Fintype.card J) :
    IsEmpty ((Φ.boundarySNCData R).branchTuple J) := by
  by_cases hnt : Nontrivial R
  · rw [← not_nonempty_iff, hΦ.nonempty_branchTuple_iff R J]; rintro ⟨c, hc⟩
    have hcard := card_le_finrank_of_forall_le hΦ (J := Finset.univ.map c)
      (σ := ⟨⨆ j : J, (c j).toCone.val, hc⟩) fun ρ hρ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hρ
        exact Subtype.mk_le_mk.mpr (le_iSup (fun j' : J ↦ (c j').toCone.val) j)
    rw [Finset.card_map, Finset.card_univ] at hcard; omega
  · exact ⟨fun x ↦ (PrimeSpectrum.isEmpty_iff_subsingleton.mpr
      (not_nontrivial_iff_subsingleton.mp hnt)).false
      (((Φ.boundarySNCData R).branchTupleToBase J ≫ Φ.finiteFanSchemeToSpec R) x)⟩

/-- On a regular fan over a domain, the connected components of `branchTuple J` are indexed by
injections `c : J ↪ Φ.Ray` whose images span a cone of `Φ`. -/
noncomputable def Fan.IsRegular.connectedComponentsBranchTupleEquiv (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] [IsDomain R] (J : Type) [Fintype J] :
    ConnectedComponents ((Φ.boundarySNCData R).branchTuple J) ≃
      {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} := by
  let X := fun c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
    (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme
  let he := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (hΦ.branchTupleIsoSigma R J))
  let U (c) : Set ((Φ.boundarySNCData R).branchTuple J) := he '' Set.range (Sigma.ι X c)
  refine ConnectedComponents.equivOfIsClopenOfIsConnected (U := U)
    (fun c ↦ ⟨he.isClosedMap _ (TauCeti.AlgebraicGeometry.isClopen_range_sigmaι X c).isClosed,
      he.isOpenMap _ (TauCeti.AlgebraicGeometry.isClopen_range_sigmaι X c).isOpen⟩)
    (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, ⟨_, rfl⟩, h₁⟩ ⟨_, ⟨_, rfl⟩, h₂⟩ ↦ hne <| by
      simpa only [TauCeti.AlgebraicGeometry.sigmaIndex_ι] using
        congrArg (TauCeti.AlgebraicGeometry.sigmaIndex X) (he.injective (h₁.trans h₂.symm)))
    (Set.iUnion_eq_univ_iff.mpr fun y ↦ by
      obtain ⟨c, x, hx⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective X (he.symm y)
      exact ⟨c, Sigma.ι X c x, ⟨x, rfl⟩, by rw [hx, he.apply_symm_apply]⟩) fun c ↦ ?_
  have : IrreducibleSpace (X c) := ((isIntegral_iff_irreducibleSpace_and_isReduced (X c)).mp
    (hΦ.isIntegral_boundaryStratum_subscheme R (iSup_mem_map_univ c.val ▸ c.property))).1
  rw [show U c = (he ∘ Sigma.ι X c) '' Set.univ by ext y; simp [U, Set.mem_range, Function.comp]]
  exact isConnected_univ.image _ (he.continuous.comp (Sigma.ι X c).continuous).continuousOn

end BranchTuples

/-! ### Examples: rank-zero torus, `ℙ¹ × ℙ¹`, and `ℙ²` -/

section Examples

/-- The toric boundary of the rank-zero torus `pointFan` is empty (`⊤`). -/
@[simp] theorem pointFan_boundaryIdealSheaf (R : Type) [CommRing R] :
    pointFan.boundaryIdealSheaf R = ⊤ :=
  have : IsEmpty pointFan.Ray :=
    ⟨fun ρ ↦ ρ.toCone_ne_bot _ ((mem_pointFan_cones _).mp ρ.toCone.property)⟩
  by simp [Fan.boundaryIdealSheaf_def]

/-- For the rank-zero torus, `branchTuple (Fin 0)` is nonempty over any nontrivial ring. -/
theorem nonempty_branchTuple_zero_pointFan (R : Type) [CommRing R] [Nontrivial R] :
    Nonempty ((pointFan.boundarySNCData R).branchTuple (Fin 0)) :=
  (isRegular_pointFan.nonempty_branchTuple_iff R (Fin 0)).mpr
    ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, by simp [mem_pointFan_cones]⟩

/-- For the rank-zero torus, `branchTuple J` is empty for every nonempty finite type `J`. -/
theorem isEmpty_branchTuple_pointFan (R : Type) [CommRing R] (J : Type) [Finite J] [Nonempty J] :
    IsEmpty ((pointFan.boundarySNCData R).branchTuple J) :=
  have : IsEmpty pointFan.Ray :=
    ⟨fun ρ ↦ ρ.toCone_ne_bot _ ((mem_pointFan_cones _).mp ρ.toCone.property)⟩
  have : IsEmpty (pointFan.boundarySNCData R).ι := pointFan.rayCardEquiv.isEmpty
  (pointFan.boundarySNCData R).isEmpty_branchTuple_of_card_lt J
    (by simpa only [Nat.card_of_isEmpty] using (Nat.card_pos : 0 < Nat.card J))

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)

/-- The ray of the square fan `Fan.hirzebruch b 0 hi` corresponding to index `j : Fin 4`. -/
noncomputable def hirzebruchZeroRay (b : Module.Basis (Fin 2) ℤ N) (j : Fin 4) :
    (Fan.hirzebruch b 0 hi).Ray :=
  have hmem : hirzebruchCone b 0 i {j} ∈ (Fan.hirzebruch b 0 hi).cones :=
    (Fan.mem_hirzebruch_cones b 0 hi).mpr
      ⟨{j}, by fin_cases j <;> simp [hirzebruchAdmissible_iff], rfl⟩
  ⟨⟨hirzebruchCone b 0 i {j}, hmem⟩, by
    have hli := hi.linearIndependent_basis b
    have hne : i (hirzebruchGenerator b 0 j) ≠ 0 := by
      fin_cases j <;> simpa [hirzebruchGenerator_zero, hirzebruchGenerator_one,
        hirzebruchGenerator_two, hirzebruchGenerator_three] using hli.ne_zero _
    have hc : hirzebruchCone b 0 i {j} = PointedCone.hull ℝ {i (hirzebruchGenerator b 0 j)} := by
      simp [hirzebruchCone_def]
    exact (congrArg (fun C : PointedCone ℝ V ↦ Module.finrank ℝ (Submodule.span ℝ (C : Set V)))
      hc).trans (PointedCone.finrank_span_coe_hull_singleton hne)⟩

/-- On the square fan `ℙ¹ × ℙ¹` over any nontrivial ring (in particular `ZMod 2`), opposite
boundary rays (`0` and `3`) do not intersect. -/
theorem hirzebruch_zero_opposite_boundaryStratum_eq_top [Nontrivial R]
    (b : Module.Basis (Fin 2) ℤ N) :
    (Fan.hirzebruch b 0 hi).boundaryStratum R
        {hirzebruchZeroRay hi b 0, hirzebruchZeroRay hi b 3} = ⊤ := by
  rw [(Fan.hirzebruch b 0 hi).boundaryStratum_eq_top_iff R]; intro σ
  obtain ⟨S, hS, hσeq⟩ := (Fan.mem_hirzebruch_cones b 0 hi).mp σ.property
  have hli := hi.linearIndependent_basis b
  by_cases h0 : (0 : Fin 4) ∈ S
  · exact ⟨hirzebruchZeroRay hi b 3, by simp, fun hle ↦
      ((hirzebruchAdmissible_iff.mp hS).2).elim (fun h ↦ h h0) (fun h ↦ h
        (((hirzebruchCone_le_iff b 0 hli (S := {3}) hS).mp
          (hσeq.symm ▸ Subtype.coe_le_coe.mpr hle)) (by simp)))⟩
  · exact ⟨hirzebruchZeroRay hi b 0, by simp, fun hle ↦ h0
      (((hirzebruchCone_le_iff b 0 hli (S := {0}) hS).mp
        (hσeq.symm ▸ Subtype.coe_le_coe.mpr hle)) (by simp))⟩

/-- On the square fan `ℙ¹ × ℙ¹` over any domain (in particular `ZMod 2`), adjacent boundary rays
(`0` and `1`) intersect in a nonempty integral closed subscheme smooth of relative dimension `0`. -/
theorem hirzebruch_zero_adjacent_boundaryStratum [IsDomain R] (b : Module.Basis (Fin 2) ℤ N) :
    let Φ := Fan.hirzebruch b 0 hi
    let J : Finset Φ.Ray := {hirzebruchZeroRay hi b 0, hirzebruchZeroRay hi b 1}
    Nonempty (Φ.boundaryStratum R J).subscheme ∧ IsIntegral (Φ.boundaryStratum R J).subscheme ∧
      SmoothOfRelativeDimension 0
        ((Φ.boundaryStratum R J).subschemeι ≫ Φ.finiteFanSchemeToSpec R) := by
  intro Φ J
  have hsup : (⨆ ρ ∈ J, ρ.toCone.val) = hirzebruchCone b 0 i {0, 1} := by
    rw [← Finset.sup_eq_iSup, Finset.sup_insert, Finset.sup_singleton]
    simp only [hirzebruchZeroRay, hirzebruchCone_def, Set.image_pair, Set.image_singleton]
    exact (Submodule.span_union _ _).symm
  have hmem : (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones :=
    hsup ▸ (Fan.mem_hirzebruch_cones b 0 hi).mpr ⟨{0, 1}, by simp [hirzebruchAdmissible_iff], rfl⟩
  have hcard : J.card = 2 := Finset.card_pair fun heq ↦ by
    have hsub := (hirzebruchCone_le_iff b 0 (hi.linearIndependent_basis b) (S := {0}) (T := {1})
      (by simp [hirzebruchAdmissible_iff])).mp (congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) heq).le
    exact absurd (hsub (Set.mem_singleton 0)) (by decide)
  have hreg := Fan.isRegular_hirzebruch b 0 hi
  have hsm := hreg.smoothOfRelativeDimension_boundaryStratum R J
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, hcard, Nat.sub_self] at hsm
  exact ⟨(hreg.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones R J).mpr hmem,
    hreg.isIntegral_boundaryStratum_subscheme R hmem, hsm⟩

/-- On `ℙ²` over any nontrivial ring, `branchTuple (Fin 2)` is nonempty and `(Fin 3)` empty. -/
theorem projectivePlane_branchTuple_two_three [Nontrivial R] (b : Module.Basis (Fin 2) ℤ N) :
    Nonempty (((Fan.projectiveSpace b hi).boundarySNCData R).branchTuple (Fin 2)) ∧
      IsEmpty (((Fan.projectiveSpace b hi).boundarySNCData R).branchTuple (Fin 3)) := by
  let Φ := Fan.projectiveSpace b hi; have hreg := Fan.isRegular_projectiveSpace b hi
  have hne (j : Fin 2) : ({some j} : Set (Option (Fin 2))) ≠ Set.univ := fun he ↦ by
    simpa using Set.eq_univ_iff_forall.mp he none
  let hray (j : Fin 2) : Φ.Ray := ⟨⟨projectiveSpaceCone b i {some j},
    (Fan.mem_projectiveSpace_cones b hi).mpr ⟨{some j}, hne j, rfl⟩⟩, by
      have hnz : i (projectiveSpaceGenerator b (some j)) ≠ 0 := by
        rw [projectiveSpaceGenerator_some]; exact (hi.linearIndependent_basis b).ne_zero j
      have hc : projectiveSpaceCone b i {some j} =
          PointedCone.hull ℝ {i (projectiveSpaceGenerator b (some j))} := by
        simp [projectiveSpaceCone_def]
      exact (congrArg (fun C : PointedCone ℝ V ↦ Module.finrank ℝ (Submodule.span ℝ (C : Set V)))
        hc).trans (PointedCone.finrank_span_coe_hull_singleton hnz)⟩
  refine ⟨(hreg.nonempty_branchTuple_iff R (Fin 2)).mpr ?_,
    hreg.isEmpty_branchTuple_of_finrank_lt R (Fin 3)
      (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Fintype.card_fin]; decide)⟩
  let c : Fin 2 ↪ Φ.Ray := ⟨hray, fun j₁ j₂ h ↦ Option.some.inj <| Set.mem_singleton_iff.mp <|
    (projectiveSpaceCone_le_iff b (hi.linearIndependent_basis b) (hne j₁)).mp
      (show (hray j₁).toCone.val ≤ (hray j₂).toCone.val from
        (congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) h).le) (Set.mem_singleton _)⟩
  refine ⟨c, ?_⟩
  have hsup : (⨆ j : Fin 2, (c j).toCone.val) = projectiveSpaceCone b i {none}ᶜ := by
    have hset : ({none}ᶜ : Set (Option (Fin 2))) = {some 0, some 1} := by
      ext x; cases x with | none => simp | some j => fin_cases j <;> simp
    have htwo : (⨆ j : Fin 2, (c j).toCone.val) = (c 0).toCone.val ⊔ (c 1).toCone.val :=
      le_antisymm (iSup_le fun j ↦ by fin_cases j <;> simp)
        (sup_le (le_iSup (fun j : Fin 2 ↦ (c j).toCone.val) 0)
          (le_iSup (fun j : Fin 2 ↦ (c j).toCone.val) 1))
    rw [hset, htwo]
    simp only [c, hray, projectiveSpaceCone_def, Set.image_pair, Set.image_singleton]
    exact (Submodule.span_union _ _).symm
  exact hsup ▸ (Fan.mem_projectiveSpace_cones b hi).mpr
    ⟨{none}ᶜ, fun h ↦ by simpa using Set.eq_univ_iff_forall.mp h none, rfl⟩

end Examples

end TauCeti.Toric
