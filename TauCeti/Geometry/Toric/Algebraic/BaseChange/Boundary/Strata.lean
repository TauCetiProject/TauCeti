/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.BranchTuple
public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Boundary.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.InvariantDivisor
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
public import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Toric boundary strata, relative strict normal crossings, and branch tuples

For a finite fan `Φ` and commutative ring `R`, building on `Boundary.Basic`, this file proves:
* Over a Noetherian domain, `Φ.rayIdealSheaf R ρ` is the reduced vanishing ideal of
  `closure {Φ.rayGenericPoint R ρ}`.
* Over a nontrivial ring, `D_J` is nonempty iff all rays of `J` lie in a common cone (for a
  simplicial fan, iff they span a cone of `Φ`, which is then unique).
* Whenever the rays in `J` lie in a common cone, `D_J` is integral over a domain and geometrically
  integral over any commutative ring.
* For a regular fan over any ring `R`, `D_J` is smooth of relative dimension
  `Module.finrank ℤ N - J.card` and relative codimension `J.card`, so the toric boundary is
  relative strict normal crossings over `Spec R`.
* For a fan over any ring, `(Φ.boundarySNCData R).branchTuple J` splits as a
  coproduct of strata over injections `c : J ↪ Φ.Ray` whose images lie in a common cone.
  For simplicial fans it is empty when the tuple length exceeds the lattice rank. Over a domain
  the summands are connected.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§3.1–3.3.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.2 and 4.1.
* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra Scheme
open scoped AlgebraMonoidAlgebra

open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric

universe u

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
  exact Φ.idealSheaf_ext_of_comap_affineChartι R hchart

/-- Over a Noetherian domain, the support of `Φ.rayIdealSheaf R ρ` is the closure of
`Φ.rayGenericPoint R ρ`. -/
@[simp]
theorem Fan.support_rayIdealSheaf (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (ρ : Φ.Ray) : (Φ.rayIdealSheaf R ρ).support =
      ⟨closure {(Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R)}, isClosed_closure⟩ := by
  rw [Φ.rayIdealSheaf_eq_vanishingIdeal_rayGenericPoint R ρ, IdealSheafData.support_vanishingIdeal]

end RayDivisors

/-! ### Nonemptiness and cone-span characterization of boundary strata -/

section StrataNonempty

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- A proper boundary stratum is supported on at least one fan chart. -/
theorem Fan.exists_cone_of_boundaryStratum_ne_top (R : Type u) [CommRing R]
    {J : Finset Φ.Ray} (hne : Φ.boundaryStratum R J ≠ ⊤) :
    ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ := by
  by_contra h
  apply hne
  push Not at h
  have hchart (σ : Φ.cones) : (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) =
      (⊤ : (Φ.finiteFanScheme R).IdealSheafData).comap (Φ.affineChartι R σ) := by
    rw [IdealSheafData.comap_top]
    exact Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ (h σ)
  exact Φ.idealSheaf_ext_of_comap_affineChartι R hchart

/-- Over a nontrivial ring, `D_J` is proper exactly when all rays of `J` lie in a common cone. -/
theorem Fan.boundaryStratum_ne_top_iff (R : Type u) [CommRing R] [Nontrivial R]
    (J : Finset Φ.Ray) :
    Φ.boundaryStratum R J ≠ ⊤ ↔ ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ := by
  refine ⟨Φ.exists_cone_of_boundaryStratum_ne_top R, fun ⟨σ, hσ⟩ htop ↦ ?_⟩
  exact Φ.comap_affineChartι_boundaryStratum_ne_top_of_forall_le R J σ hσ
    (by rw [htop, IdealSheafData.comap_top])

/-- Over a nontrivial ring, `D_J` is nonempty exactly when all rays of `J` lie in a common cone. -/
theorem Fan.nonempty_boundaryStratum_subscheme_iff (R : Type u) [CommRing R] [Nontrivial R]
    (J : Finset Φ.Ray) :
    Nonempty (Φ.boundaryStratum R J).subscheme ↔ ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ :=
  (nonempty_subscheme_iff_ne_top _).trans (Φ.boundaryStratum_ne_top_iff R J)

/-- For a simplicial fan over a nontrivial ring, `D_J` is nonempty iff the rays of `J` span a cone
of `Φ`. -/
theorem Fan.IsSimplicial.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones {Φ : Fan i}
    (hΦ : Φ.IsSimplicial) (R : Type u) [CommRing R] [Nontrivial R] (J : Finset Φ.Ray) :
    Nonempty (Φ.boundaryStratum R J).subscheme ↔ (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones :=
  (Φ.nonempty_boundaryStratum_subscheme_iff R J).trans
    (hΦ.exists_cone_forall_le_iff_iSup_mem_cones J)

/-- On a simplicial fan, the cone spanned by a nonempty `D_J` is unique. -/
theorem Fan.IsSimplicial.existsUnique_cone_of_nonempty_boundaryStratum {Φ : Fan i}
    (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] {J : Finset Φ.Ray}
    (hJ : Nonempty (Φ.boundaryStratum R J).subscheme) :
    ∃! τ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J :=
  hΦ.existsUnique_cone_rays_eq_of_forall_le
    (Φ.exists_cone_of_boundaryStratum_ne_top R ((nonempty_subscheme_iff_ne_top _).mp hJ))

end StrataNonempty

/-! ### Irreducibility, integrality, and geometric integrality of boundary strata -/

section StrataIntegral

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- A boundary stratum over a reduced ring restricts to a reduced subscheme on every chart. -/
theorem Fan.isReduced_comap_affineChartι_boundaryStratum (R : Type u) [CommRing R] [IsReduced R]
    (J : Finset Φ.Ray) (σ : Φ.cones) :
    IsReduced ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subscheme := by
  by_cases hσ : ∀ ρ ∈ J, ρ.toCone ≤ σ
  · rw [Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hσ]
    have hr := (Φ.isToricCone σ.property).isRadical_biSup_rayChartIdeal Φ.lattice R
      (Φ.raySlice J σ : Set _)
    exact (Ideal.isReduced_ofIdealSpec_subscheme_iff
      (A := .of (affineChartRing R Φ.lattice σ.val)) _).mpr hr
  · push Not at hσ
    rw [Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ hσ]
    exact ⟨fun U ↦ by have : U = ⊥ := Subsingleton.elim _ _; subst this; infer_instance⟩

/-- Over a domain, the restriction of `D_J` to a chart containing its rays is integral. -/
theorem Fan.isIntegral_comap_affineChartι_boundaryStratum (R : Type u) [CommRing R] [IsDomain R]
    (J : Finset Φ.Ray) (σ : Φ.cones) (hσ : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    IsIntegral ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subscheme := by
  rw [Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hσ]
  have := (Φ.isToricCone σ.property).isPrime_biSup_rayChartIdeal Φ.lattice R
    (Φ.raySlice J σ : Set _)
  exact isIntegral_ofIdealSpec_subscheme _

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

private lemma isDominant_boundaryStratum_subschemeMap (R : Type u) [CommRing R] [IsDomain R]
    {J : Finset Φ.Ray} {τ : Φ.cones}
    (hτJ : IsLeast {σ : Φ.cones | ∀ ρ ∈ J, ρ.toCone ≤ σ} τ) :
    IsDominant (IdealSheafData.subschemeMap ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ))
      (Φ.boundaryStratum R J) (Φ.affineChartι R τ) ((Φ.boundaryStratum R J).le_map_comap _)) :=
  ⟨fun x ↦ by
    let D := Φ.boundaryStratum R J
    let ι (σ : Φ.cones) := IdealSheafData.subschemeMap (D.comap (Φ.affineChartι R σ)) D
      (Φ.affineChartι R σ) (D.le_map_comap _)
    obtain ⟨σ, z, hz⟩ := Φ.exists_affineChartι_apply_eq R (D.subschemeι x)
    have hτσ : τ ≤ σ :=
      hτJ.2 (forall_le_of_subscheme_point Φ R hz)
    have hpb := D.isPullback_comap_subschemeι (Φ.affineChartι R σ)
    obtain ⟨w, _, hιy⟩ := Scheme.exists_preimage_of_isPullback hpb z x hz
    have hface := Φ.isFaceOf_of_le σ.property τ.property hτσ
    obtain ⟨ψ, -, hcomp⟩ := hpb.exists_lift
      ((D.comap (Φ.affineChartι R τ)).subschemeι ≫ faceAffineChartMap R Φ.lattice hface) (ι τ)
      (by rw [Category.assoc, Φ.faceAffineChartMap_comp_affineChartι R hface,
        IdealSheafData.subschemeMap_subschemeι])
    have : IsOpenImmersion (ι τ) :=
      MorphismProperty.of_isPullback (D.isPullback_comap_subschemeι _) inferInstance
    have : IsOpenImmersion (ψ ≫ ι σ) := hcomp.symm ▸ ‹IsOpenImmersion (ι τ)›
    have : IsOpenImmersion (ι σ) := MorphismProperty.of_isPullback hpb inferInstance
    have := IsOpenImmersion.of_comp ψ (ι σ)
    have := Φ.isIntegral_comap_affineChartι_boundaryStratum R J τ hτJ.1
    have := Φ.isIntegral_comap_affineChartι_boundaryStratum R J σ fun ρ hρ ↦ (hτJ.1 ρ hρ).trans hτσ
    have hcl := mem_closure_image (ι σ).continuous.continuousAt
      ((inferInstance : IsDominant ψ).denseRange w)
    rwa [hιy, ← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hcomp] at hcl⟩

private lemma isEmpty_comap_boundaryStratum_subscheme_of_exists_not_le
    (R : Type u) [CommRing R] (J : Finset Φ.Ray) (σ : Φ.cones) (h : ∃ ρ ∈ J, ¬ ρ.toCone ≤ σ) :
    IsEmpty ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subscheme := by
  rw [Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ h]
  infer_instance

/-- Boundary strata over a reduced ring are reduced. -/
instance Fan.isReduced_boundaryStratum_subscheme (R : Type u) [CommRing R] [IsReduced R]
    (J : Finset Φ.Ray) : IsReduced (Φ.boundaryStratum R J).subscheme := by
  let D := Φ.boundaryStratum R J
  let 𝒰 : D.subscheme.OpenCover := (Φ.affineChartOpenCover R).pullback₂ D.subschemeι
  -- The pullback cover has the same index type as the original chart cover.
  have h (σ : (Φ.affineChartOpenCover R).I₀) : IsReduced
      (((Φ.affineChartOpenCover R).toPreZeroHypercover.pullback₂ D.subschemeι).X σ) := by
    rw [PreZeroHypercover.pullback₂_X, Φ.affineChartOpenCover_f R σ]
    have := Φ.isReduced_comap_affineChartι_boundaryStratum R J σ
    let e := (D.comapIso (Φ.affineChartι R σ)).symm
    exact (show IsReduced (pullback (Φ.affineChartι R σ) D.subschemeι) from
      isReduced_of_isOpenImmersion e.hom)
  exact (IsReduced.iff_of_openCover _ 𝒰).mpr h

/-- Over a domain, the boundary stratum is integral whenever its rays lie in a common cone. -/
theorem Fan.isIntegral_boundaryStratum_subscheme (R : Type u) [CommRing R] [IsDomain R]
    {J : Finset Φ.Ray} (hJ : ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    IsIntegral (Φ.boundaryStratum R J).subscheme := by
  obtain ⟨σ, hσ⟩ := hJ
  obtain ⟨τ, hτ⟩ := Φ.exists_isLeast_cone_subset (A := ⋃ ρ ∈ J, (ρ.toCone : Set V))
    ⟨σ, σ.property, Set.iUnion₂_subset hσ⟩
  simp only [Set.iUnion_subset_iff, SetLike.coe_subset_coe] at hτ
  lift τ to Φ.cones using hτ.1.1
  have hτJ : IsLeast {σ : Φ.cones | ∀ ρ ∈ J, ρ.toCone ≤ σ} τ :=
    ⟨hτ.1.2, fun σ hσ ↦ hτ.2 ⟨σ.property, hσ⟩⟩
  have := Φ.isIntegral_comap_affineChartι_boundaryStratum R J τ hτJ.1
  let ιτ := IdealSheafData.subschemeMap ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ))
    (Φ.boundaryStratum R J) (Φ.affineChartι R τ) ((Φ.boundaryStratum R J).le_map_comap _)
  have : IsDominant ιτ := isDominant_boundaryStratum_subschemeMap Φ R hτJ
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨ιτ.irreducibleSpace_of_isDominant, inferInstance⟩

/-- When the rays in `J` lie in a common cone, `D_J` has geometrically integral fibres. -/
theorem Fan.geometricallyIntegral_boundaryStratum (R : Type u) [CommRing R]
    {J : Finset Φ.Ray} (hJ : ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    GeometricallyIntegral ((Φ.boundaryStratum R J).subschemeι ≫ Φ.finiteFanSchemeToSpec R) where
  geometrically_isIntegral := by
    rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]; intro K _ _
    have hpb := IdealSheafData.isPullback_subschemeMap_of_eq
      (Φ.comap_finiteFanSchemeMap_boundaryStratum R K J).symm (Φ.isPullback_finiteFanSchemeMap R K)
    have := Φ.isIntegral_boundaryStratum_subscheme K hJ
    exact IsIntegral.of_isIso hpb.isoPullback.hom

end StrataIntegral

/-! ### Relative strict normal crossings of the toric boundary over `Spec R` -/

section RelativeSNCHelpers

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (hi : IsIntegralLattice i) (R : Type u) [CommRing R]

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
  rw [Finset.iSup_finset_image, (IdealSheafData.map_gc _).l_iSup₂]
  simp only [g, comap_regularChartToAffineSpace_coordHyperplane Φ.lattice R hσ hb e,
    Equiv.apply_symm_apply, IdealSheafData.ofIdealSpec, Ideal.map_iSup,
    IdealSheafData.ofIdealTop_iSup]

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
    have : Etale f := inferInstance
    have hover : f ≫ (𝔸(ULift.{u} (Fin (r + l)); Spec (.of R)) ↘ Spec (.of R)) =
        Spec.algebraMap R (affineChartRing R Φ.lattice σ.val) := by
      exact regularChartToAffineSpace_over Φ.lattice R hσ.toIsToricCone hb e
    have ht := (AffineSpace.isRelativeTransverse_coordHyperplaneSNCData (Spec (.of R)) K).comap f
    rw [hover] at ht
    have hdim := hσ.smoothOfRelativeDimension_affineChart R Φ.lattice
    rw [specOverSpec_over] at hdim
    have : SmoothOfRelativeDimension (Module.finrank ℤ N)
        (Spec.algebraMap R (affineChartRing R Φ.lattice σ.val)) := hdim
    have hs := ht.smoothOfRelativeDimension_stratum (Module.finrank ℤ N) K.attach
    rw [SNCData.stratum_comap, AffineSpace.coordHyperplaneSNCData_stratum,
      Finset.attach_map_val, Finset.card_attach, hKcard] at hs
    rw [← hcomap]
    exact hs
  · push Not at hle
    have := isEmpty_comap_boundaryStratum_subscheme_of_exists_not_le Φ R J σ hle
    exact ⟨fun x ↦ isEmptyElim x⟩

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
  let 𝒰 : D.subscheme.OpenCover := (Φ.affineChartOpenCover R).pullback₂ D.subschemeι
  -- Work over the index type of the original cover to rewrite the pullback projections.
  have h (σ : (Φ.affineChartOpenCover R).I₀) :
      SmoothOfRelativeDimension (Module.finrank ℤ N - J.card)
        (((Φ.affineChartOpenCover R).toPreZeroHypercover.pullback₂ D.subschemeι).f σ ≫
          D.subschemeι ≫ Φ.finiteFanSchemeToSpec R) := by
    -- The pullback source depends on the chart map, so transport the entire property.
    let P (f : affineChart R Φ.lattice σ.val ⟶ Φ.finiteFanScheme R) :=
      SmoothOfRelativeDimension (Module.finrank ℤ N - J.card)
        (pullback.snd f D.subschemeι ≫ D.subschemeι ≫ Φ.finiteFanSchemeToSpec R)
    have hP : P (Φ.affineChartι R σ) := by
      dsimp only [P]
      rw [← Category.assoc, ← pullback.condition, ← D.comapIso_inv_subschemeι_assoc,
        Category.assoc, Category.assoc, Φ.affineChartι_finiteFanSchemeToSpec R σ]
      exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension _)
        (D.comapIso (Φ.affineChartι R σ)).inv _).mpr
          (smoothOfRelativeDimension_comap_boundaryStratum R hΦ J σ)
    rw [PreZeroHypercover.pullback₂_f]
    exact (congrArg P (Φ.affineChartOpenCover_f R σ)).mpr hP
  exact (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension _) 𝒰).mpr h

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
        have := Fan.card_le_finrank_of_forall_le
          (Fan.isSimplicial_iff.mp hΦ.isSimplicial σ.property)
          (forall_le_of_subscheme_point Φ R hz)
        exact (Nat.sub_add_cancel this).symm⟩⟩

/-- On a regular fan, `Φ.boundarySNCData R` is relatively transverse over `Spec R`. -/
theorem Fan.IsRegular.isRelativeTransverse_boundarySNCData (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] :
    (Φ.boundarySNCData R).IsRelativeTransverse (Φ.finiteFanSchemeToSpec R) := by
  rw [SNCData.isRelativeTransverse_iff]; intro K _
  rw [Φ.boundarySNCData_stratum,
    show K.card = (K.map (Φ.boundarySNCIndexEquiv R).toEmbedding).card from
      (Finset.card_map _).symm]
  exact hΦ.isSmoothOfRelativeCodimension_boundaryStratum R _

/-- Over any ring `R`, the toric boundary of a regular fan is relative SNC over `Spec R`. -/
theorem Fan.IsRegular.isRelativeStrictNormalCrossings_boundaryIdealSheaf (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] :
    (Φ.boundaryIdealSheaf R).IsRelativeStrictNormalCrossings (Φ.finiteFanSchemeToSpec R) := by
  rw [IdealSheafData.isRelativeStrictNormalCrossings_iff]
  exact ⟨hΦ.smooth_finiteFanSchemeToSpec R, Φ.boundarySNCData R,
    hΦ.boundaryIdealSheaf_eq_boundarySNCData_divisor R, hΦ.isRelativeTransverse_boundarySNCData R⟩

/-- Over a regular ring the toric boundary data are transverse. -/
theorem Fan.IsRegular.isTransverse_boundarySNCData (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] [IsRegularRing R] : (Φ.boundarySNCData R).IsTransverse :=
  (hΦ.isRelativeTransverse_boundarySNCData R).isTransverse

/-- Over a regular ring the toric boundary is a strict normal crossings divisor. -/
theorem Fan.IsRegular.isStrictNormalCrossings_boundaryIdealSheaf (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] [IsRegularRing R] :
    (Φ.boundaryIdealSheaf R).IsStrictNormalCrossings :=
  (hΦ.isRelativeStrictNormalCrossings_boundaryIdealSheaf R).isStrictNormalCrossings

end RelativeSNC

/-! ### Ordered branch tuples and connected components -/

section BranchTuples

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Index the branch tuple summands by rays instead of the enumerated components. -/
noncomputable def Fan.rayBranchEquiv (Φ : Fan i) (R : Type u) [CommRing R] (J : Type) :
    (J ↪ Φ.Ray) ≃ (J ↪ (Φ.boundarySNCData R).ι) :=
  Equiv.embeddingCongr (Equiv.refl J) (Φ.boundarySNCIndexEquiv R).symm

@[simp] theorem Fan.rayBranchEquiv_apply (Φ : Fan i) (R : Type u) [CommRing R] {J : Type}
    (c : J ↪ Φ.Ray) (j : J) :
    Φ.rayBranchEquiv R J c j = (Φ.boundarySNCIndexEquiv R).symm (c j) := by
  simp [Fan.rayBranchEquiv]

@[simp] theorem Fan.rayBranchEquiv_symm_apply (Φ : Fan i) (R : Type u) [CommRing R] {J : Type}
    (c : J ↪ (Φ.boundarySNCData R).ι) (j : J) :
    (Φ.rayBranchEquiv R J).symm c j = Φ.boundarySNCIndexEquiv R (c j) := by
  simp [Fan.rayBranchEquiv]

@[simp] theorem Fan.rayBranchEquiv_trans (Φ : Fan i) (R : Type u) [CommRing R] {J K : Type}
    (e : K ↪ J) (c : J ↪ Φ.Ray) :
    Φ.rayBranchEquiv R K (e.trans c) = e.trans (Φ.rayBranchEquiv R J c) := by
  ext j
  exact Φ.rayBranchEquiv_apply R (e.trans c) j |>.trans (Φ.rayBranchEquiv_apply R c (e j)).symm

/-- Under `rayBranchEquiv`, the SNC stratum of a ray tuple is its toric boundary stratum. -/
theorem Fan.stratum_rayBranchEquiv (Φ : Fan i) (R : Type u) [CommRing R]
    {J : Type} [Fintype J] (c : J ↪ Φ.Ray) :
    (Φ.boundarySNCData R).stratum (Finset.univ.map (Φ.rayBranchEquiv R J c)) =
      Φ.boundaryStratum R (Finset.univ.map c) := by
  rw [Φ.boundarySNCData_stratum, Finset.map_map]
  congr 2
  ext j : 1
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Fan.rayBranchEquiv_apply, Equiv.apply_symm_apply]

/-- Over any commutative ring, `(Φ.boundarySNCData R).branchTuple J` decomposes as
the coproduct of the boundary strata indexed by injections `c : J ↪ Φ.Ray` whose images
lie in a common cone of `Φ`. -/
noncomputable def Fan.sigmaIsoBranchTuple (Φ : Fan i)
    (R : Type u) [CommRing R] (J : Type) [Fintype J] :
    (∐ fun c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} ↦
      (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) ≅
      (Φ.boundarySNCData R).branchTuple J :=
  Limits.Sigma.subtypeIsoOfIsInitial
      (fun c : J ↪ Φ.Ray ↦ (Φ.boundaryStratum R (Finset.univ.map c)).subscheme)
      (fun c ↦ ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ)
      (fun c hc ↦
        letI : IsEmpty (Φ.boundaryStratum R (Finset.univ.map c)).subscheme := by
          rw [← not_nonempty_iff, nonempty_subscheme_iff_ne_top]
          intro h
          exact hc ((Φ.exists_cone_forall_le_univ_map_iff_forall c).mp
            (Φ.exists_cone_of_boundaryStratum_ne_top R h))
        AlgebraicGeometry.isInitialOfIsEmpty) ≪≫
    Sigma.whiskerEquiv (Φ.rayBranchEquiv R J) (fun c ↦
      eqToIso (congrArg Scheme.IdealSheafData.subscheme (Φ.stratum_rayBranchEquiv R c))) ≪≫
    (Φ.boundarySNCData R).branchTupleIso J

@[reassoc]
theorem Fan.sigmaι_sigmaIsoBranchTuple_hom (Φ : Fan i)
    (R : Type u) [CommRing R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ}) :
    Sigma.ι _ c ≫ (Φ.sigmaIsoBranchTuple R J).hom =
      eqToHom (congrArg IdealSheafData.subscheme (Φ.stratum_rayBranchEquiv R c.val).symm) ≫
        Sigma.ι (fun b ↦ ((Φ.boundarySNCData R).stratum (Finset.univ.map b)).subscheme)
          (Φ.rayBranchEquiv R J c.val) ≫ ((Φ.boundarySNCData R).branchTupleIso J).hom := by
  simp only [sigmaIsoBranchTuple, Iso.trans_hom]
  rw [Limits.Sigma.ι_subtypeIsoOfIsInitial_hom_assoc
      (fun c : J ↪ Φ.Ray ↦ (Φ.boundaryStratum R (Finset.univ.map c)).subscheme)
      (fun c ↦ ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ) _ c,
    Sigma.whiskerEquiv_hom, Sigma.ι_comp_map'_assoc, eqToIso.inv]

@[reassoc (attr := simp)]
theorem Fan.sigmaι_sigmaIsoBranchTuple_hom_toBase (Φ : Fan i)
    (R : Type u) [CommRing R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ}) :
    Sigma.ι _ c ≫ (Φ.sigmaIsoBranchTuple R J).hom ≫ (Φ.boundarySNCData R).branchTupleToBase J =
      (Φ.boundaryStratum R (Finset.univ.map c.val)).subschemeι := by
  rw [Φ.sigmaι_sigmaIsoBranchTuple_hom_assoc, Scheme.SNCData.sigmaι_branchTupleIso_hom_toBase]
  exact IdealSheafData.eqToHom_subschemeι (Φ.stratum_rayBranchEquiv R c.val).symm

@[reassoc (attr := simp)]
theorem Fan.sigmaι_sigmaIsoBranchTuple_hom_π (Φ : Fan i)
    (R : Type u) [CommRing R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ}) (j : J) :
    Sigma.ι _ c ≫ (Φ.sigmaIsoBranchTuple R J).hom ≫
        TauCeti.AlgebraicGeometry.distinctFiberProduct.π
          (Φ.boundarySNCData R).componentUnionToBase J j =
      IdealSheafData.inclusion (show
        (Φ.boundarySNCData R).comp ((Φ.boundarySNCIndexEquiv R).symm (c.val j)) ≤
          Φ.boundaryStratum R (Finset.univ.map c.val) from by
        rw [Φ.boundarySNCData_comp, Equiv.apply_symm_apply]
        exact Φ.rayIdealSheaf_le_boundaryStratum R
          (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)) ≫
        Sigma.ι (fun i ↦ ((Φ.boundarySNCData R).comp i).subscheme)
          ((Φ.boundarySNCIndexEquiv R).symm (c.val j)) := by
  rw [Φ.sigmaι_sigmaIsoBranchTuple_hom_assoc, Scheme.SNCData.sigmaι_branchTupleIso_hom_π]
  let b := Φ.rayBranchEquiv R J c.val
  let C := Φ.boundarySNCData R
  let D := Φ.boundaryStratum R (Finset.univ.map c.val)
  have he : D = C.stratum (Finset.univ.map b) := (Φ.stratum_rayBranchEquiv R c.val).symm
  have h (k : C.ι) (hk : b j = k) (hle : C.comp k ≤ D) :
      eqToHom (congrArg IdealSheafData.subscheme he) ≫
          IdealSheafData.inclusion (C.comp_le_stratum_map b j) ≫
          Sigma.ι (fun l ↦ (C.comp l).subscheme) (b j) =
        IdealSheafData.inclusion hle ≫ Sigma.ι (fun l ↦ (C.comp l).subscheme) k := by
    subst k
    rw [← Category.assoc]
    congr 1
    apply (cancel_mono (C.comp (b j)).subschemeι).mp
    rw [Category.assoc, IdealSheafData.inclusion_subschemeι,
      IdealSheafData.eqToHom_subschemeι he, IdealSheafData.inclusion_subschemeι]
  exact h _ (Φ.rayBranchEquiv_apply R c.val j) _

/-- Forgetting branches restricts the component indexing injection. -/
@[reassoc (attr := simp)]
theorem Fan.sigmaι_sigmaIsoBranchTuple_hom_map (Φ : Fan i)
    (R : Type u) [CommRing R] {J J' : Type} [Fintype J] [Fintype J']
    (e : J' ↪ J) (c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ}) :
    Sigma.ι _ c ≫ (Φ.sigmaIsoBranchTuple R J).hom ≫
        TauCeti.AlgebraicGeometry.distinctFiberProduct.map
          (Φ.boundarySNCData R).componentUnionToBase e =
      IdealSheafData.inclusion (show
        Φ.boundaryStratum R (Finset.univ.map (e.trans c.val)) ≤
          Φ.boundaryStratum R (Finset.univ.map c.val) from by
        rw [← Φ.stratum_rayBranchEquiv R (e.trans c.val), ← Φ.stratum_rayBranchEquiv R c.val,
          Φ.rayBranchEquiv_trans]
        exact (Φ.boundarySNCData R).stratum_univ_map_trans_le e (Φ.rayBranchEquiv R J c.val)) ≫
        Sigma.ι (fun a : {a : J' ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (a j).toCone ≤ σ} ↦
          (Φ.boundaryStratum R (Finset.univ.map a.val)).subscheme) ⟨e.trans c.val, by
          obtain ⟨σ, hσ⟩ := c.property
          exact ⟨σ, fun j ↦ hσ (e j)⟩⟩ ≫
        (Φ.sigmaIsoBranchTuple R J').hom := by
  ext1
  · simp
  · simp only [Category.assoc, TauCeti.AlgebraicGeometry.distinctFiberProduct.map_π,
      Φ.sigmaι_sigmaIsoBranchTuple_hom_π]
    rw [← Category.assoc, IdealSheafData.inclusion_comp]
    -- Both summand indices are the SNC index of the ray `c.val (e j)`.
    rfl

/-- Over a nontrivial ring, `(Φ.boundarySNCData R).branchTuple J` is nonempty iff
`J` injects into rays lying in a common cone of `Φ`. -/
theorem Fan.nonempty_branchTuple_iff (Φ : Fan i)
    (R : Type u) [CommRing R] [Nontrivial R] (J : Type) [Finite J] :
    Nonempty ((Φ.boundarySNCData R).branchTuple J) ↔
      ∃ c : J ↪ Φ.Ray, ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ := by
  have := Fintype.ofFinite J
  rw [← (Scheme.homeoOfIso (Φ.sigmaIsoBranchTuple R J)).nonempty_congr]
  refine ⟨fun ⟨x⟩ ↦ let ⟨c, _, _⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ x
    ⟨c.val, c.property⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hne : Nonempty (Φ.boundaryStratum R (Finset.univ.map c)).subscheme :=
    (Φ.nonempty_boundaryStratum_subscheme_iff R _).mpr
      ((Φ.exists_cone_forall_le_univ_map_iff_forall c).mpr hc)
  exact ⟨(Sigma.ι (fun c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} ↦
    (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) ⟨c, hc⟩).base hne.some⟩

/-- For a simplicial fan, lying in one cone is equivalent to spanning a cone. -/
noncomputable def Fan.IsSimplicial.branchTupleIndexEquiv (hΦ : Φ.IsSimplicial)
    (J : Type) [Finite J] :
    {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} ≃
      {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} :=
  letI := Fintype.ofFinite J
  Equiv.subtypeEquivRight fun c ↦
    (Φ.exists_cone_forall_le_univ_map_iff_forall c).symm.trans
      (hΦ.exists_cone_forall_le_univ_map_iff_iSup_mem_cones c)

@[simp] theorem Fan.IsSimplicial.branchTupleIndexEquiv_apply_val (hΦ : Φ.IsSimplicial)
    (J : Type) [Finite J] (c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ}) :
    (hΦ.branchTupleIndexEquiv J c).val = c.val := by
  rw [branchTupleIndexEquiv, Equiv.subtypeEquivRight_apply]

@[simp] theorem Fan.IsSimplicial.branchTupleIndexEquiv_symm_apply_val (hΦ : Φ.IsSimplicial)
    (J : Type) [Finite J] (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones}) :
    ((hΦ.branchTupleIndexEquiv J).symm c).val = c.val := by
  rw [branchTupleIndexEquiv, Equiv.subtypeEquivRight_symm_apply]

/-- On a simplicial fan, index the strata by the injections spanning a cone. -/
noncomputable def Fan.IsSimplicial.sigmaIsoBranchTuple (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] (J : Type) [Fintype J] :
    (∐ fun c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
      (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) ≅
      (Φ.boundarySNCData R).branchTuple J :=
  Sigma.whiskerEquiv (g := fun c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} ↦
    (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme)
      (hΦ.branchTupleIndexEquiv J).symm
      (fun c ↦ eqToIso (congrArg (fun a : J ↪ Φ.Ray ↦
        (Φ.boundaryStratum R (Finset.univ.map a)).subscheme)
        (hΦ.branchTupleIndexEquiv_symm_apply_val J c))) ≪≫
    Φ.sigmaIsoBranchTuple R J

@[reassoc (attr := simp)]
theorem Fan.IsSimplicial.sigmaι_sigmaIsoBranchTuple_hom (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones}) :
    Sigma.ι _ c ≫ (hΦ.sigmaIsoBranchTuple R J).hom =
      eqToHom (congrArg (fun a : J ↪ Φ.Ray ↦ (Φ.boundaryStratum R (Finset.univ.map a)).subscheme)
        (hΦ.branchTupleIndexEquiv_symm_apply_val J c).symm) ≫
        Sigma.ι (fun a : {a : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (a j).toCone ≤ σ} ↦
          (Φ.boundaryStratum R (Finset.univ.map a.val)).subscheme)
          ((hΦ.branchTupleIndexEquiv J).symm c) ≫ (Φ.sigmaIsoBranchTuple R J).hom := by
  rw [sigmaIsoBranchTuple, Iso.trans_hom, Sigma.whiskerEquiv_hom,
    Sigma.ι_comp_map'_assoc, eqToIso.inv]

/-- On a simplicial fan over a nontrivial ring a branch tuple exists precisely when its
indices inject into rays spanning a cone. -/
theorem Fan.IsSimplicial.nonempty_branchTuple_iff (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [Nontrivial R] (J : Type) [Finite J] :
    Nonempty ((Φ.boundarySNCData R).branchTuple J) ↔
      ∃ c : J ↪ Φ.Ray, (⨆ j : J, (c j).toCone.val) ∈ Φ.cones := by
  let := Fintype.ofFinite J
  rw [Φ.nonempty_branchTuple_iff]
  exact exists_congr fun c ↦
    (Φ.exists_cone_forall_le_univ_map_iff_forall c).symm.trans
      (hΦ.exists_cone_forall_le_univ_map_iff_iSup_mem_cones c)

/-- On a simplicial fan over any ring, `branchTuple J` is empty when `Module.finrank ℤ N < #J`. -/
theorem Fan.IsSimplicial.isEmpty_branchTuple_of_finrank_lt (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] (J : Type) [Finite J] (hlt : Module.finrank ℤ N < Nat.card J) :
    IsEmpty ((Φ.boundarySNCData R).branchTuple J) := by
  let := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card] at hlt
  rw [← not_nonempty_iff,
    ← (Scheme.homeoOfIso (hΦ.sigmaIsoBranchTuple R J)).nonempty_congr]
  rintro ⟨x⟩
  obtain ⟨⟨c, hc⟩, _, _⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ x
  have hcard := Fan.card_le_finrank_of_forall_le (J := Finset.univ.map c)
    (σ := ⟨⨆ j : J, (c j).toCone.val, hc⟩) (Fan.isSimplicial_iff.mp hΦ hc) fun ρ hρ ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hρ
      exact Subtype.mk_le_mk.mpr (le_iSup (fun j' : J ↦ (c j').toCone.val) j)
  rw [Finset.card_map, Finset.card_univ] at hcard; omega

private noncomputable def Fan.connectedComponentsBranchTupleEquivAux
    (Φ : Fan i)
    (R : Type u) [CommRing R] [IsDomain R] (J : Type) [Fintype J] :
    ConnectedComponents ((Φ.boundarySNCData R).branchTuple J) ≃
      {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} := by
  let X := fun c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} ↦
    (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme
  let he := Scheme.homeoOfIso (Φ.sigmaIsoBranchTuple R J)
  let U (c) : Set ((Φ.boundarySNCData R).branchTuple J) := he '' Set.range (Sigma.ι X c)
  refine ConnectedComponents.equivOfIsClopenOfIsConnected (U := U)
    (fun c ↦ ⟨he.isClosedMap _ (TauCeti.AlgebraicGeometry.isClopen_range_sigmaι X c).isClosed,
      he.isOpenMap _ (TauCeti.AlgebraicGeometry.isClopen_range_sigmaι X c).isOpen⟩)
    (fun a b hne ↦ Set.disjoint_image_of_injective he.injective
      (TopologicalSpace.Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι X a b hne)))
    (Set.iUnion_eq_univ_iff.mpr fun y ↦ by
      obtain ⟨c, x, hx⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective X (he.symm y)
      exact ⟨c, Sigma.ι X c x, ⟨x, rfl⟩, by rw [hx, he.apply_symm_apply]⟩) fun c ↦ ?_
  have : IrreducibleSpace (X c) := ((isIntegral_iff_irreducibleSpace_and_isReduced (X c)).mp
    (Φ.isIntegral_boundaryStratum_subscheme R
      ((Φ.exists_cone_forall_le_univ_map_iff_forall c.val).mpr c.property))).1
  rw [show U c = Set.range (he ∘ Sigma.ι X c) from (Set.range_comp _ _).symm]
  exact isConnected_range (he.continuous.comp (Sigma.ι X c).continuous)

/-- On a fan over a domain, the connected components of `branchTuple J` are indexed by
injections `c : J ↪ Φ.Ray` whose images lie in a common cone of `Φ`. -/
noncomputable def Fan.connectedComponentsBranchTupleEquiv (Φ : Fan i)
    (R : Type u) [CommRing R] [IsDomain R] (J : Type) [Finite J] :
    ConnectedComponents ((Φ.boundarySNCData R).branchTuple J) ≃
      {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} := by
  let := Fintype.ofFinite J
  exact Φ.connectedComponentsBranchTupleEquivAux R J

@[simp] theorem Fan.connectedComponentsBranchTupleEquiv_mk
    (Φ : Fan i) (R : Type u) [CommRing R] [IsDomain R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ})
    (x : (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) :
    Φ.connectedComponentsBranchTupleEquiv R J
      (ConnectedComponents.mk ((Φ.sigmaIsoBranchTuple R J).hom (Sigma.ι
        (fun a : {c : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ} ↦
          (Φ.boundaryStratum R (Finset.univ.map a.val)).subscheme) c x))) = c := by
  unfold connectedComponentsBranchTupleEquiv
  have he : Fintype.ofFinite J = ‹Fintype J› := Subsingleton.elim _ _
  -- Abstract the instance so rewriting changes only the enumeration in the equivalence.
  -- The chosen summand and its point still use the original Fintype instance.
  let g (t : Fintype J) := letI := t; Φ.connectedComponentsBranchTupleEquivAux R J
  change g (Fintype.ofFinite J) _ = _
  rw [he]
  unfold g
  unfold connectedComponentsBranchTupleEquivAux
  apply ConnectedComponents.equivOfIsClopenOfIsConnected_mk
  exact ⟨_, ⟨x, rfl⟩, by simp only [Scheme.homeoOfIso_apply]⟩

/-- Forgetting branches restricts the component's ray injection along the indexing embedding. -/
@[simp] theorem Fan.connectedComponentsBranchTupleEquiv_map
    (Φ : Fan i) (R : Type u) [CommRing R] [IsDomain R]
    {J J' : Type} [Finite J] [Finite J'] (e : J' ↪ J)
    (z : ConnectedComponents ((Φ.boundarySNCData R).branchTuple J)) :
    (Φ.connectedComponentsBranchTupleEquiv R J'
      ((TauCeti.AlgebraicGeometry.distinctFiberProduct.map
        (Φ.boundarySNCData R).componentUnionToBase e).continuous.connectedComponentsMap z)).val =
      e.trans (Φ.connectedComponentsBranchTupleEquiv R J z).val := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite J'
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  obtain ⟨c, y, hy⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _
    ((Φ.sigmaIsoBranchTuple R J).inv x)
  have hx : (Φ.sigmaIsoBranchTuple R J).hom (Sigma.ι
      (fun a : {a : J ↪ Φ.Ray // ∃ σ : Φ.cones, ∀ j, (a j).toCone ≤ σ} ↦
        (Φ.boundaryStratum R (Finset.univ.map a.val)).subscheme) c y) = x := by
    rw [hy, Scheme.inv_hom_apply]
  rw [Continuous.connectedComponentsMap_mk, ← hx, Φ.connectedComponentsBranchTupleEquiv_mk,
    ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Φ.sigmaι_sigmaIsoBranchTuple_hom_map]
  simp only [Scheme.Hom.comp_apply]
  rw [Φ.connectedComponentsBranchTupleEquiv_mk]

/-- For a simplicial fan over a domain the connected components are indexed by ray
injections spanning a cone. -/
noncomputable def Fan.IsSimplicial.connectedComponentsBranchTupleEquiv (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [IsDomain R] (J : Type) [Finite J] :
    ConnectedComponents ((Φ.boundarySNCData R).branchTuple J) ≃
      {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} :=
  (Φ.connectedComponentsBranchTupleEquiv R J).trans (hΦ.branchTupleIndexEquiv J)

@[simp] theorem Fan.IsSimplicial.connectedComponentsBranchTupleEquiv_mk
    (hΦ : Φ.IsSimplicial) (R : Type u) [CommRing R] [IsDomain R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones})
    (x : (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) :
    hΦ.connectedComponentsBranchTupleEquiv R J
      (ConnectedComponents.mk ((hΦ.sigmaIsoBranchTuple R J).hom (Sigma.ι
        (fun a : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
          (Φ.boundaryStratum R (Finset.univ.map a.val)).subscheme) c x))) = c := by
  rw [← Scheme.Hom.comp_apply, hΦ.sigmaι_sigmaIsoBranchTuple_hom,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  simp only [connectedComponentsBranchTupleEquiv, Equiv.trans_apply,
    Φ.connectedComponentsBranchTupleEquiv_mk, Equiv.apply_symm_apply]

@[simp] theorem Fan.IsSimplicial.connectedComponentsBranchTupleEquiv_map
    (hΦ : Φ.IsSimplicial) (R : Type u) [CommRing R] [IsDomain R]
    {J J' : Type} [Finite J] [Finite J'] (e : J' ↪ J)
    (z : ConnectedComponents ((Φ.boundarySNCData R).branchTuple J)) :
    (hΦ.connectedComponentsBranchTupleEquiv R J'
      ((TauCeti.AlgebraicGeometry.distinctFiberProduct.map
        (Φ.boundarySNCData R).componentUnionToBase e).continuous.connectedComponentsMap z)).val =
      e.trans (hΦ.connectedComponentsBranchTupleEquiv R J z).val := by
  simpa only [connectedComponentsBranchTupleEquiv, Equiv.trans_apply,
    branchTupleIndexEquiv_apply_val] using Φ.connectedComponentsBranchTupleEquiv_map R e z

end BranchTuples

end TauCeti.Toric
