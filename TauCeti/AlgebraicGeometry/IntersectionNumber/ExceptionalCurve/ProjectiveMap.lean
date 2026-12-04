/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.CartierFiber
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed

/-!
# Projective maps collapsing exceptional curves

A linear system for collapsing an exceptional curve has a section generating the bundle along the
curve, sections whose nonvanishing loci are affine, avoid the curve and cover its complement, and
sections of the twist by the ideal of the curve generating along the curve. The associated
morphism to projective space is proper, is quasi-finite off the curve, and has the curve as the
scheme-theoretic fibre over a closed point. This is the map to which one applies Stein
factorization in Castelnuovo contraction.

The construction adapts [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Contraction.lean`, to a scheme
proper over an arbitrary affine base, as in the
[Stacks Project, Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {E : X.IdealSheafData} (hE : E.IsExceptionalCurveOfFirstKind)
  {R : Type u} [CommRing R] {I : Type u}

private theorem exists_closedPoint_preimage_eq (hE : E.IsExceptionalCurveOfFirstKind)
    (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤)
    (i : I) (hi : (E.support : Set X) ⊆ L.obj.nonvanishingLocus (s i))
    {J : Type*} (a : J → I)
    (ha : ∀ x : X, x ∉ E.support ↔ ∃ j, x ∈ L.obj.nonvanishingLocus (s (a j)))
    (hproper : IsProper (L.projectiveMap s c hcover)) :
    ∃ p : Proj (MvPolynomial.homogeneousSubmodule I R),
      IsClosed ({p} : Set _) ∧ (L.projectiveMap s c hcover) ⁻¹' {p} = (E.support : Set X) := by
  let g := L.projectiveMap s c hcover
  let V (j : I) := Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X j)
  have hmem (j : I) (x : X) : g x ∈ V j ↔ x ∈ L.obj.nonvanishingLocus (s j) := by
    rw [← Scheme.Hom.mem_preimage, L.projectiveMap_preimage_basicOpen]
  have hV : IsAffineOpen (V i) :=
    Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos
  have hland : Set.range (E.subschemeι ≫ g) ⊆ V i := by
    rintro _ ⟨z, rfl⟩
    exact (hmem i _).mpr (hi z.property)
  have hsingle := (E.subschemeι ≫ g).subsingleton_range_of_isField_globalSections
    hE.isField_globalSections hV hland
  have := hE.isIntegral_subscheme
  let z : E.subscheme := Classical.choice (inferInstance : Nonempty E.subscheme)
  let p := g (E.subschemeι z)
  have hp (w : E.subscheme) : g (E.subschemeι w) = p :=
    hsingle (Set.mem_range_self w) (Set.mem_range_self z)
  have himage : g '' (E.support : Set X) = {p} := by
    rw [← E.range_subschemeι, ← Set.range_comp]
    exact Set.range_eq_singleton hp
  refine ⟨p, himage ▸ g.isClosedMap _ E.support.isClosed, ?_⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hout
    obtain ⟨j, hj⟩ := (ha x).mp hout
    have he : g x = p := hx
    have h := (hmem (a j) _).mp (he ▸ (hmem (a j) x).mpr hj)
    exact ((ha (E.subschemeι z)).mpr ⟨j, h⟩) z.property
  · obtain ⟨w, rfl⟩ := E.range_subschemeι.ge (show x ∈ (E.support : Set X) from hx)
    exact hp w

/-- A linear system with a section generating along an exceptional curve, coordinate sections whose
nonvanishing loci are affine, avoid the curve and cover its complement, and coordinates from
sections of the ideal twist generating along the curve defines a proper map to projective space
with the curve as the fibre over a closed point. The map is over the given affine base and is
quasi-finite away from the curve. -/
theorem exists_projective_morphism_with_exceptional_fiber_of_sections
    (f : X ⟶ Spec (.of R)) [IsProper f] (L : InvertibleSheaf X)
    (s : I → Γ(L.obj, ⊤)) (i : I)
    (hi : (E.support : Set X) ⊆ L.obj.nonvanishingLocus (s i))
    {J K : Type*} (a : J → I) (b : K → I)
    (ha : ∀ x : X, x ∉ E.support ↔ ∃ j, x ∈ L.obj.nonvanishingLocus (s (a j)))
    (haffine : ∀ j, IsAffineOpen (L.obj.nonvanishingLocus (s (a j))))
    (t : K → Γ(E.sheaf ⊗ L.obj, ⊤))
    (ht : ∀ j, s (b j) = ((E.sheafι ▷ L.obj) ≫ (λ_ L.obj).hom).app ⊤ (t j))
    (hgen : letI := L.property
      letI := hE.isEffectiveCartier.isInvertible_sheaf
      ∀ x ∈ E.support, ∃ j, x ∈ (E.sheaf ⊗ L.obj).nonvanishingLocus (t j)) :
    ∃ (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I R))
      (p : Proj (MvPolynomial.homogeneousSubmodule I R)),
      g ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) = f ∧
      IsProper g ∧ IsClosed ({p} : Set _) ∧
      (Scheme.fromSpecResidueField _ p).ker.comap g = E ∧
      ∀ x, x ∉ E.support → g.QuasiFiniteAt x := by
  let c : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  have hcover : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤ := by
    refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    by_cases hx : x ∈ E.support
    · exact ⟨i, hi hx⟩
    · obtain ⟨j, hj⟩ := (ha x).mp hx
      exact ⟨a j, hj⟩
  let g := L.projectiveMap s c hcover
  have hg : g ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) = f := by
    rw [L.projectiveMap_toSpecCoeff]
    -- The coefficient homomorphism is the global section map via the affine comparison.
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have : IsProper (g ≫ Proj.toSpecCoeff _) := hg ▸ ‹IsProper f›
  have hproper : IsProper g := IsProper.of_comp g (Proj.toSpecCoeff _)
  obtain ⟨p, hp, hpre⟩ := hE.exists_closedPoint_preimage_eq L s c hcover i hi a ha hproper
  have := hE.isIntegral_subscheme
  refine ⟨g, p, hg, hproper, hp,
    L.comap_ker_fromSpecResidueField_projectiveMap_eq s c hcover hE.isEffectiveCartier p hp hpre
      i hi b t ht hgen, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := (ha x).mp hx
  have hjpre := L.projectiveMap_preimage_basicOpen s c hcover (a j)
  exact g.quasiFiniteAt_of_isAffineOpen_preimage
    (Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.X_mem_homogeneousSubmodule (a j)) one_pos)
    (hjpre.symm ▸ haffine j)
    (g.mem_preimage.mp (hjpre.symm ▸ hj))

/-- Let `M = L(nE)` for `n > 0`, where sections of `L` cover the scheme by affine nonvanishing
loci. If a section of `M` generates along `E` and sections of its ideal twist generate there, a
finite linear system in `M` makes `E` the fibre over a closed point of a proper map to projective
space. This map is over the base and is quasi-finite away from `E`. -/
theorem exists_projective_morphism_with_exceptional_fiber_of_twist [IsIntegral X]
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Spec (.of R)) [IsProper f]
    (L M : InvertibleSheaf X) {n : ℕ} (hn : 0 < n)
    (hM : LineBundleClass.mk M =
      LineBundleClass.mk L * (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ n)
    (hL : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s))
    (a : Γ(M.obj, ⊤)) (ha : (E.support : Set X) ⊆ M.obj.nonvanishingLocus a)
    (hgen : letI := M.property
      letI := hE.isEffectiveCartier.isInvertible_sheaf
      ∀ x ∈ E.support, ∃ t : Γ(E.sheaf ⊗ M.obj, ⊤), x ∈ (E.sheaf ⊗ M.obj).nonvanishingLocus t) :
    ∃ (I : Type u) (_ : Finite I) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I R))
      (p : Proj (MvPolynomial.homogeneousSubmodule I R)),
      g ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) = f ∧
      IsProper g ∧ IsClosed ({p} : Set _) ∧
      (Scheme.fromSpecResidueField _ p).ker.comap g = E ∧
      ∀ x, x ∉ E.support → g.QuasiFiniteAt x := by
  classical
  have := M.property
  have := hE.isEffectiveCartier.isInvertible_sheaf
  have := QuasiCompact.compactSpace_of_compactSpace f
  choose s hs hsa using hL
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (L.obj.nonvanishingLocus (s x) : Set X))
    (fun x ↦ (L.obj.nonvanishingLocus (s x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hs x⟩)
  choose t ht using fun x : E.support ↦ hgen x.val x.property
  obtain ⟨B, hB⟩ := E.support.isClosed.isCompact.elim_finite_subcover
    (fun x ↦ ((E.sheaf ⊗ M.obj).nonvanishingLocus (t x) : Set X))
    (fun x ↦ ((E.sheaf ⊗ M.obj).nonvanishingLocus (t x)).isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ht ⟨x, hx⟩⟩)
  choose b hb using fun j : A ↦
    hE.isEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl hn hM (s j.val)
  -- The distinguished section gives the chart containing the entire curve.
  let sections : Option (A ⊕ B) → Γ(M.obj, ⊤) :=
    fun i ↦ i.elim a (Sum.elim b fun k ↦
      ((E.sheafι ▷ M.obj) ≫ (λ_ M.obj).hom).app ⊤ (t k.val))
  refine ⟨Option (A ⊕ B), inferInstance,
    hE.exists_projective_morphism_with_exceptional_fiber_of_sections f M sections none ha
      (some ∘ Sum.inl) (some ∘ Sum.inr) (fun x ↦ ?_) (fun j ↦ ?_)
      (fun k ↦ t k.val) (fun _ ↦ rfl) (fun x hx ↦ ?_)⟩
  · constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hA (Set.mem_univ x))
      exact ⟨⟨y, hy⟩, (hb ⟨y, hy⟩).symm ▸ ⟨hxy, hx⟩⟩
    · rintro ⟨j, hj⟩
      exact ((hb j) ▸ hj).2
  · exact (hb j).symm ▸ E.isAffineOpen_inf_support_compl_of_locallyPrincipal
      hE.isEffectiveCartier.locallyPrincipal (hsa j.val)
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hB hx)
    exact ⟨⟨y, hy⟩, hxy⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
