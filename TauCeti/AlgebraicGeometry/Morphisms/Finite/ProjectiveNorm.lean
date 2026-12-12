/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.RingTheory.Norm.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Basic opens defined by norms

For a finite morphism of schemes, on an affine open where the algebra of sections is
projective, the norm of a section is nonvanishing exactly on the fibres where the section
never vanishes. The norm open is the complement, within the affine open, of the image of
the section's vanishing locus.

For a finite locally free morphism, the section norm commutes with affine restriction
and preserves multiplication identities on overlaps. If the section algebras are projective,
the pairwise overlaps are basic opens, and the fibre-containment loci cover the target,
the inclusions of the fibre-containment loci are affine.

## References

* The Stacks Project, Tag 0BIF, norms of finite locally free algebras.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The norm of a section is nonvanishing precisely on fibres where the section never
vanishes. -/
theorem mem_basicOpen_projectiveNorm_iff {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
    {U : X.Opens} (hU : IsAffineOpen U)
    (hproj : letI := (f.app U).hom.toAlgebra; Module.Projective Γ(X, U) Γ(Y, f ⁻¹ᵁ U))
    (s : Γ(Y, f ⁻¹ᵁ U)) {x : X} (hx : x ∈ U) :
    letI := (f.app U).hom.toAlgebra
    letI : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := f.finite_app U hU
    letI := hproj
    x ∈ X.basicOpen (Algebra.projectiveNorm Γ(X, U) s) ↔
      ∀ y, f y = x → y ∈ Y.basicOpen s := by
  let := (f.app U).hom.toAlgebra
  let : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := f.finite_app U hU
  let := hproj
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let p := hU.primeIdealOf ⟨x, hx⟩
  have hnorm := not_congr (Algebra.projectiveNorm_mem_iff (p := p.asIdeal) (x := s))
  rw [hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩]
  refine hnorm.trans ⟨?_, ?_⟩
  · intro h y hy
    have hyU : y ∈ f ⁻¹ᵁ U := (Scheme.Hom.mem_preimage (f := f)).mpr (hy.symm ▸ hx)
    rw [hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hyU⟩]
    intro hs
    apply h
    refine ⟨(hV.primeIdealOf ⟨y, hyU⟩).asIdeal, ⟨inferInstance, ⟨?_⟩⟩, hs⟩
    have hcomap := IsAffineOpen.comap_primeIdealOf_appLE U hU (f ⁻¹ᵁ U) hV le_rfl hyU
    have hcomap' : (hV.primeIdealOf ⟨y, hyU⟩).comap (f.app U).hom = p := by
      convert! hcomap using 1
      · rw [Scheme.Hom.app_eq_appLE]
      · exact congrArg hU.primeIdealOf (Subtype.ext hy.symm)
    exact (congrArg PrimeSpectrum.asIdeal hcomap').symm
  · intro h
    rintro ⟨q, ⟨hq, hqp⟩, hs⟩
    let q' : Spec Γ(Y, f ⁻¹ᵁ U) := ⟨q, hq⟩
    have hqp' : PrimeSpectrum.comap (f.app U).hom q' = p :=
      PrimeSpectrum.ext hqp.over.symm
    have hmap : f (hV.fromSpec q') = x := by
      have hm := congrArg (fun g ↦ g q')
        (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl)
      simpa only [Scheme.Hom.comp_apply, Spec.map_apply, ← Scheme.Hom.app_eq_appLE,
        hqp', p, hU.fromSpec_primeIdealOf] using hm.symm
    have hmem := h (hV.fromSpec q') hmap
    -- `erw` crosses the semireducible identification of scheme opens with spectrum opens.
    erw [← Scheme.Hom.mem_preimage, hV.fromSpec_preimage_basicOpen,
      PrimeSpectrum.mem_basicOpen] at hmem
    exact hmem hs

/-- The norm open is the complement, within the affine open, of the image of the section's
vanishing locus. -/
theorem basicOpen_projectiveNorm_eq {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
    {U : X.Opens} (hU : IsAffineOpen U)
    (hproj : letI := (f.app U).hom.toAlgebra; Module.Projective Γ(X, U) Γ(Y, f ⁻¹ᵁ U))
    (s : Γ(Y, f ⁻¹ᵁ U)) :
    letI := (f.app U).hom.toAlgebra
    letI : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := f.finite_app U hU
    letI := hproj
    (X.basicOpen (Algebra.projectiveNorm Γ(X, U) s) : Set X) =
      (U : Set X) \ f '' ((f ⁻¹ᵁ U : Set Y) \ (Y.basicOpen s : Set Y)) := by
  let := (f.app U).hom.toAlgebra
  let : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := f.finite_app U hU
  let := hproj
  ext x
  constructor
  · intro hx
    have hxU := X.basicOpen_le (Algebra.projectiveNorm Γ(X, U) s) hx
    refine ⟨hxU, ?_⟩
    rintro ⟨y, ⟨_, hy⟩, hxy⟩
    exact hy ((f.mem_basicOpen_projectiveNorm_iff hU hproj s hxU).mp hx y hxy)
  · rintro ⟨hxU, hx⟩
    apply (f.mem_basicOpen_projectiveNorm_iff hU hproj s hxU).mpr
    intro y hy
    by_contra hs
    apply hx
    exact ⟨y, ⟨(Scheme.Hom.mem_preimage (f := f)).mpr (hy.symm ▸ hxU), hs⟩, hy⟩

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

variable [IsFinite f] in
private theorem basicOpen_projectiveNorm_restrict {U U' : Y.Opens} {V W : X.Opens}
    (hV : IsAffineOpen V)
    (hproj : letI := (f.app V).hom.toAlgebra; Module.Projective Γ(X, V) Γ(Y, f ⁻¹ᵁ V))
    (hle : f ⁻¹ᵁ V ≤ U) (hW : (W : Set X) = Set.kernImage f U')
    (s : Γ(Y, U)) (hs : Y.basicOpen s = U ⊓ U') :
    letI := (f.app V).hom.toAlgebra
    letI : Module.Finite Γ(X, V) Γ(Y, f ⁻¹ᵁ V) := f.finite_app V hV
    letI := hproj
    X.basicOpen (Algebra.projectiveNorm Γ(X, V) (Y.presheaf.map (homOfLE hle).op s)) =
      V ⊓ W := by
  let r := Y.presheaf.map (homOfLE hle).op s
  have hr : Y.basicOpen r = f ⁻¹ᵁ V ⊓ U' := by
    rw [Scheme.basicOpen_res, hs, ← inf_assoc, inf_eq_left.mpr hle]
  let := (f.app V).hom.toAlgebra
  let : Module.Finite Γ(X, V) Γ(Y, f ⁻¹ᵁ V) := f.finite_app V hV
  let := hproj
  ext x
  constructor
  · intro hx
    have hxV := X.basicOpen_le _ hx
    refine ⟨hxV, ?_⟩
    rw [hW]
    intro y hy
    have h := (f.mem_basicOpen_projectiveNorm_iff hV hproj r hxV).mp hx y hy
    rw [hr] at h
    exact h.2
  · rintro ⟨hxV, hxW⟩
    rw [hW] at hxW
    apply (f.mem_basicOpen_projectiveNorm_iff hV hproj r hxV).mpr
    intro y hy
    rw [hr]
    exact ⟨(Scheme.Hom.mem_preimage _).mpr (hy.symm ▸ hxV), hxW hy⟩

variable [IsFinite f] in
/-- If all overlaps of the upstairs opens are basic opens, the corresponding
fibre-containment loci have affine inclusions whenever they cover the base. -/
theorem isAffineHom_ι_of_kernImage_cover {I : Type*}
    (hproj : ∀ V : X.affineOpens,
      letI := (f.app V.val).hom.toAlgebra
      Module.Projective Γ(X, V.val) Γ(Y, f ⁻¹ᵁ V.val))
    (U : I → Y.Opens) (W : I → X.Opens) (s : ∀ i : I, I → Γ(Y, U i))
    (hW : ∀ i, (W i : Set X) = Set.kernImage f (U i))
    (hs : ∀ i j, Y.basicOpen (s i j) = U i ⊓ U j)
    (hcover : ⨆ i, W i = ⊤) (i : I) : IsAffineHom (W i).ι := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  have hx : x ∈ ⨆ j, W j := hcover.symm ▸ TopologicalSpace.Opens.mem_top x
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨V, hV, hxV, hVj⟩ := exists_isAffineOpen_mem_and_subset hj
  refine ⟨V, hxV, hV, ?_⟩
  apply ((W i).isAffineOpen_preimage_ι_iff V).mpr
  rw [inf_comm]
  have hle : f ⁻¹ᵁ V ≤ U j := Set.subset_kernImage_iff.mp ((hW j) ▸ hVj)
  let := (f.app V).hom.toAlgebra
  let : Module.Finite Γ(X, V) Γ(Y, f ⁻¹ᵁ V) := f.finite_app V hV
  let := hproj ⟨V, hV⟩
  rw [← f.basicOpen_projectiveNorm_restrict hV (hproj ⟨V, hV⟩) hle (hW i) (s j i) (hs j i)]
  exact hV.basicOpen _

variable (π : Y ⟶ X)

/-- The norm on sections over an affine open of a finite locally free morphism. -/
noncomputable def sectionProjectiveNorm [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (V : X.affineOpens) :
    Γ(Y, π ⁻¹ᵁ V.val) →* Γ(X, V.val) :=
  letI := (π.app V.val).hom.toAlgebra
  letI : Module.Finite Γ(X, V.val) Γ(Y, π ⁻¹ᵁ V.val) := π.finite_app V.val V.property
  letI := π.projective_app V
  Algebra.projectiveNorm _

/-- The section norm evaluates to the algebraic norm for the algebra of sections. -/
theorem sectionProjectiveNorm_apply [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (V : X.affineOpens) (a : Γ(Y, π ⁻¹ᵁ V.val)) :
    letI := (π.app V.val).hom.toAlgebra
    letI : Module.Finite Γ(X, V.val) Γ(Y, π ⁻¹ᵁ V.val) := π.finite_app V.val V.property
    letI := π.projective_app V
    π.sectionProjectiveNorm V a = Algebra.projectiveNorm Γ(X, V.val) a :=
  (rfl)

/-- The section norm is nonvanishing at a point precisely when the section
is nonvanishing everywhere in its fibre. -/
theorem mem_basicOpen_sectionProjectiveNorm_iff [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (V : X.affineOpens) (a : Γ(Y, π ⁻¹ᵁ V.val))
    {x : X} (hx : x ∈ V.val) :
    x ∈ X.basicOpen (π.sectionProjectiveNorm V a) ↔
      ∀ y, π y = x → y ∈ Y.basicOpen a := by
  rw [sectionProjectiveNorm_apply]
  exact π.mem_basicOpen_projectiveNorm_iff V.property (π.projective_app V) a hx

/-- Norms on sections commute with restriction to an affine subopen. -/
theorem sectionProjectiveNorm_restrict [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (V W : X.affineOpens) (hWV : W.val ≤ V.val)
    (a : Γ(Y, π ⁻¹ᵁ V.val)) :
    π.sectionProjectiveNorm W (Y.presheaf.map (homOfLE (π.preimage_mono hWV)).op a) =
      X.presheaf.map (homOfLE hWV).op (π.sectionProjectiveNorm V a) := by
  let r := X.presheaf.map (homOfLE hWV).op
  let s := Y.presheaf.map (homOfLE (π.preimage_mono hWV)).op
  have h := π.isPushout_app_restrict V.property W.property hWV
  let := (π.app V.val).hom.toAlgebra
  let := r.hom.toAlgebra
  let := (π.app W.val).hom.toAlgebra
  let := s.hom.toAlgebra
  let := (r ≫ π.app W.val).hom.toAlgebra
  have : IsScalarTower Γ(X, V.val) Γ(X, W.val) Γ(Y, π ⁻¹ᵁ W.val) :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, V.val) Γ(Y, π ⁻¹ᵁ V.val) Γ(Y, π ⁻¹ᵁ W.val) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout Γ(X, V.val) Γ(X, W.val) Γ(Y, π ⁻¹ᵁ V.val) Γ(Y, π ⁻¹ᵁ W.val) :=
    CommRingCat.isPushout_iff_isPushout.mp h
  have : Module.Finite Γ(X, V.val) Γ(Y, π ⁻¹ᵁ V.val) := π.finite_app V.val V.property
  have : Module.Finite Γ(X, W.val) Γ(Y, π ⁻¹ᵁ W.val) := π.finite_app W.val W.property
  have := π.projective_app V
  have := π.projective_app W
  exact Algebra.projectiveNorm_algebraMap_of_isPushout a

/-- The norm of a section after restriction to the inverse image of an affine open. -/
noncomputable def projectiveNormRestrict [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (V : X.affineOpens) {U : Y.Opens}
    (hV : π ⁻¹ᵁ V.val ≤ U) (a : Γ(Y, U)) : Γ(X, V.val) :=
  π.sectionProjectiveNorm V (Y.presheaf.map (homOfLE hV).op a)

/-- The restricted norm is obtained by restricting the section before applying its norm. -/
theorem projectiveNormRestrict_def [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (V : X.affineOpens) {U : Y.Opens} (hV : π ⁻¹ᵁ V.val ≤ U) (a : Γ(Y, U)) :
    π.projectiveNormRestrict V hV a =
      π.sectionProjectiveNorm V (Y.presheaf.map (homOfLE hV).op a) :=
  (rfl)

@[simp]
theorem projectiveNormRestrict_one [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (V : X.affineOpens) {U : Y.Opens} (hV : π ⁻¹ᵁ V.val ≤ U) :
    π.projectiveNormRestrict V hV 1 = 1 := by
  rw [projectiveNormRestrict_def, map_one, map_one]

/-- The basic open of a norm of a restricted section consists of the points whose fibers lie
in the basic open upstairs. -/
theorem basicOpen_projectiveNormRestrict [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (V : X.affineOpens) {W : X.Opens} {U U' : Y.Opens}
    (hV : π ⁻¹ᵁ V.val ≤ U) (hW : (W : Set X) = Set.kernImage π U')
    (a : Γ(Y, U)) (ha : Y.basicOpen a = U ⊓ U') :
    X.basicOpen (π.projectiveNormRestrict V hV a) = V.val ⊓ W :=
  π.basicOpen_projectiveNorm_restrict V.property (π.projective_app V) hV hW a ha

/-- Norms of restricted sections preserve a multiplication identity on an affine overlap. -/
theorem projectiveNormRestrict_mul_on_overlap [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] (V W T : X.affineOpens)
    (hTV : T.val ≤ V.val) (hTW : T.val ≤ W.val) {U U' : Y.Opens}
    (hV : π ⁻¹ᵁ V.val ≤ U) (hW : π ⁻¹ᵁ W.val ≤ U')
    (a c : Γ(Y, U)) (b : Γ(Y, U'))
    (h : Y.presheaf.map (homOfLE ((π.preimage_mono hTV).trans hV)).op a *
         Y.presheaf.map (homOfLE ((π.preimage_mono hTW).trans hW)).op b =
         Y.presheaf.map (homOfLE ((π.preimage_mono hTV).trans hV)).op c) :
    X.presheaf.map (homOfLE hTV).op (π.projectiveNormRestrict V hV a) *
      X.presheaf.map (homOfLE hTW).op (π.projectiveNormRestrict W hW b) =
      X.presheaf.map (homOfLE hTV).op (π.projectiveNormRestrict V hV c) := by
  rw [projectiveNormRestrict_def, projectiveNormRestrict_def, projectiveNormRestrict_def,
    ← π.sectionProjectiveNorm_restrict V T hTV, ← π.sectionProjectiveNorm_restrict W T hTW,
    ← π.sectionProjectiveNorm_restrict V T hTV, ← map_mul]
  exact congrArg (π.sectionProjectiveNorm T)
    (by simpa only [← RingHom.comp_apply, Scheme.presheaf_map_homOfLE_comp] using h)

end AlgebraicGeometry.Scheme.Hom
