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
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.AffineSubscheme
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Toric boundary strata, relative strict normal crossings, and branch tuples

For a finite fan `Φ` and commutative ring `R`, building on `Boundary.Basic`, this file proves:
* Over a Noetherian domain, `Φ.rayIdealSheaf R ρ` is the reduced vanishing ideal of
  `closure {Φ.rayGenericPoint R ρ}`; over a nontrivial ring these sheaves are proper and distinct.
* Over a nontrivial ring, `D_J` is nonempty iff all rays of `J` lie in a common cone (for a
  simplicial fan, iff they span a cone of `Φ`, which is then unique).
* Whenever the rays in `J` lie in a common cone, `D_J` is integral over a domain and geometrically
  integral over any commutative ring.
* For a regular fan over any ring `R`, `D_J` is smooth of relative dimension
  `Module.finrank ℤ N - J.card` and relative codimension `J.card`, so the toric boundary is
  relative strict normal crossings over `Spec R`.
* For a simplicial fan over a nontrivial ring, `(Φ.boundarySNCData R).branchTuple J` splits as a
  coproduct of strata over injections `c : J ↪ Φ.Ray` whose images span a cone, is empty when
  the tuple length exceeds the lattice rank. Over a domain the summands are connected.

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

private lemma isDominant_subschemeMap_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y}
    {I I' : X.IdealSheafData} {J J' : Y.IdealSheafData} (hf : f = g) (hI : I = I') (hJ : J = J')
    (hle : J ≤ I.map f) (hle' : J' ≤ I'.map g)
    (hdom : IsDominant (IdealSheafData.subschemeMap I' J' g hle')) :
    IsDominant (IdealSheafData.subschemeMap I J f hle) := by
  subst hf; subst hI; subst hJ; exact hdom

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
  refine IdealSheafData.ext_of_comap_openCover (Φ.affineChartOpenCover R) fun σ ↦ ?_
  rw [Φ.affineChartOpenCover_f R σ]; exact hchart σ

/-- Over a nontrivial ring, `D_J` is proper exactly when all rays of `J` lie in a common cone. -/
theorem Fan.boundaryStratum_ne_top_iff (R : Type u) [CommRing R] [Nontrivial R]
    (J : Finset Φ.Ray) :
    Φ.boundaryStratum R J ≠ ⊤ ↔ ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ := by
  refine ⟨Φ.exists_cone_of_boundaryStratum_ne_top R, fun ⟨σ, hσ⟩ htop ↦ ?_⟩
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

/-- For a simplicial fan over a nontrivial ring, `D_J` is nonempty iff `J` span a cone. -/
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
    ∃! τ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J := by
  obtain ⟨τ, hτ⟩ := (hΦ.exists_cone_forall_le_iff_exists_cone_rays_eq J).mp
    (Φ.exists_cone_of_boundaryStratum_ne_top R ((nonempty_subscheme_iff_ne_top _).mp hJ))
  exact ⟨τ, hτ, fun τ' hτ' ↦ le_antisymm
    (Φ.le_iff_forall_ray_le.mpr fun ρ hρ ↦ (hτ ρ).mpr ((hτ' ρ).mp hρ))
    (Φ.le_iff_forall_ray_le.mpr fun ρ hρ ↦ (hτ' ρ).mpr ((hτ ρ).mp hρ))⟩

end StrataNonempty

/-! ### Irreducibility, integrality, and geometric integrality of boundary strata -/

section StrataIntegral

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

private lemma image_raySlice_eq_of_forall_le {J : Finset Φ.Ray} {τ σ : Φ.cones}
    (hτJ : ∀ ρ ∈ J, ρ.toCone ≤ τ) (hτσ : τ.val.IsFaceOf σ.val) :
    ToricRay.faceEmbedding hτσ '' (Φ.raySlice J τ : Set (ToricRay τ.val)) =
      (Φ.raySlice J σ : Set (ToricRay σ.val)) := by
  ext ν; constructor
  · rintro ⟨μ, hμ, rfl⟩
    rw [Finset.mem_coe, Φ.mem_raySlice] at hμ ⊢
    convert hμ using 1; apply Subtype.ext; apply Subtype.ext
    rw [Fan.Ray.toCone_ofToricRay, Fan.Ray.toCone_ofToricRay, ToricRay.toPointedCone_faceEmbedding]
  · intro hν; have hνJ : Fan.Ray.ofToricRay Φ σ ν ∈ J := Φ.mem_raySlice.mp (Finset.mem_coe.mp hν)
    have hle : (Fan.Ray.ofToricRay Φ σ ν).toCone ≤ τ := hτJ _ hνJ
    refine ⟨(Fan.Ray.ofToricRay Φ σ ν).toToricRay Φ τ hle,
      by rw [Finset.mem_coe, Φ.mem_raySlice, Fan.Ray.ofToricRay_toToricRay]; exact hνJ,
      ToricRay.toPointedCone_injective <| (ToricRay.toPointedCone_faceEmbedding hτσ _).trans <|
        (Fan.Ray.toPointedCone_toToricRay Φ _ τ hle).trans (Fan.Ray.toCone_ofToricRay Φ σ ν)⟩

theorem Fan.isIntegral_comap_boundaryStratum (R : Type u) [CommRing R] [IsDomain R]
    (J : Finset Φ.Ray) (σ : Φ.cones) (hσ : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    IsIntegral ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subscheme := by
  rw [Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hσ]
  have := (Φ.isToricCone σ.property).isPrime_biSup_rayChartIdeal Φ.lattice R
    (Φ.raySlice J σ : Set _); exact isIntegral_ofIdealSpec_subscheme _

private lemma isDominant_boundaryStratum_faceMap (R : Type u) [CommRing R]
    {J : Finset Φ.Ray} {τ σ : Φ.cones}
    (hτJ : ∀ ρ ∈ J, ρ.toCone ≤ τ) (hτσ : τ ≤ σ)
    (hle : (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) ≤
      ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ)).map
        (faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property hτσ))) :
    IsDominant (Scheme.IdealSheafData.subschemeMap
      ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ))
      ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ))
      (faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property hτσ)) hle) := by
  let hface := Φ.isFaceOf_of_le σ.property τ.property hτσ
  have hσ_le : ∀ ρ ∈ J, ρ.toCone ≤ σ := fun ρ hρ ↦ (hτJ ρ hρ).trans hτσ
  have hcom : (⨆ μ ∈ (Φ.raySlice J τ : Set _),
      rayChartIdeal Φ.lattice (Φ.isToricCone τ.property) R μ).comap
        (faceAffineChartRingMap R Φ.lattice hface) =
      ⨆ ν ∈ (Φ.raySlice J σ : Set _), rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ν := by
    rw [comap_faceAffineChartRingMap_biSup_rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R
      hface, ← image_raySlice_eq_of_forall_le Φ hτJ hface, iSup_image]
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
    (Φ.comap_affineChartι_boundaryStratum_of_forall_le R J τ hτJ)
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
      ((isDominant_boundaryStratum_faceMap Φ R hτJ.1 hτσ hle).denseRange (hpb.isoPullback.inv w))
    rwa [hιy, ← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hcomp] at hcl⟩

private lemma isEmpty_comap_boundaryStratum_subscheme_of_exists_not_le
    (R : Type u) [CommRing R] (J : Finset Φ.Ray) (σ : Φ.cones) (h : ∃ ρ ∈ J, ¬ ρ.toCone ≤ σ) :
    IsEmpty ((Φ.boundaryStratum R J).comap (Φ.affineChartι R σ)).subscheme := by
  rw [Φ.comap_affineChartι_boundaryStratum_of_exists_not_le R J σ h]
  infer_instance

private lemma exists_chartSubschemeIso (R : Type u) [CommRing R]
    (D : (Φ.finiteFanScheme R).IdealSheafData) (σ : Φ.cones) :
    let 𝒰 := (Φ.affineChartOpenCover R).pullback₁ D.subschemeι
    ∃ e : 𝒰.X σ ≅ (D.comap (Φ.affineChartι R σ)).subscheme,
      𝒰.f σ ≫ D.subschemeι = e.hom ≫ (D.comap (Φ.affineChartι R σ)).subschemeι ≫
        Φ.affineChartι R σ := by
  intro 𝒰
  -- Pullback of a cover uses the first pullback projection on each chart.
  change ∃ e : pullback D.subschemeι ((Φ.affineChartOpenCover R).f σ) ≅ _,
    pullback.fst D.subschemeι ((Φ.affineChartOpenCover R).f σ) ≫ D.subschemeι =
      e.hom ≫ (D.comap (Φ.affineChartι R σ)).subschemeι ≫ Φ.affineChartι R σ
  erw [Φ.affineChartOpenCover_f R σ]
  have hpb := (D.isPullback_comap_subschemeι (Φ.affineChartι R σ)).flip
  exact ⟨hpb.isoPullback.symm, by
    erw [Iso.symm_hom, ← Category.assoc, hpb.isoPullback_inv_snd]
    exact pullback.condition⟩

private lemma isReduced_boundaryStratum_subscheme (R : Type u) [CommRing R] [IsDomain R]
    (J : Finset Φ.Ray) : IsReduced (Φ.boundaryStratum R J).subscheme := by
  let D := Φ.boundaryStratum R J
  let 𝒰 : D.subscheme.OpenCover := (Φ.affineChartOpenCover R).pullback₁ D.subschemeι
  refine (IsReduced.iff_of_openCover _ 𝒰).mpr fun σ ↦ ?_
  let σ' : Φ.cones := σ
  obtain ⟨hiso, _⟩ := exists_chartSubschemeIso Φ R D σ'
  by_cases hσ_le : ∀ ρ ∈ J, ρ.toCone ≤ σ'
  · have := Φ.isIntegral_comap_boundaryStratum R J σ' hσ_le
    have : IsIntegral (𝒰.X σ) := IsIntegral.of_isIso hiso.inv; infer_instance
  · push Not at hσ_le
    have := isEmpty_comap_boundaryStratum_subscheme_of_exists_not_le Φ R J σ' hσ_le
    have : IsEmpty (𝒰.X σ) := Function.isEmpty hiso.hom.base
    exact ⟨fun U ↦ by have : U = ⊥ := Subsingleton.elim _ _; subst this; infer_instance⟩

/-- The least chart containing the given rays maps densely to the stratum. Over a domain
this identifies a dense integral open in a reduced scheme. -/
theorem Fan.isIntegral_boundaryStratum_subscheme (R : Type u) [CommRing R] [IsDomain R]
    {J : Finset Φ.Ray} (hJ : ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    IsIntegral (Φ.boundaryStratum R J).subscheme := by
  let S := {σ : Φ.cones | ∀ ρ ∈ J, ρ.toCone ≤ σ}
  obtain ⟨τ, hτ, hmin⟩ := S.toFinite.exists_minimal hJ
  have hτJ : IsLeast S τ := by
    refine ⟨hτ, fun σ hσ ↦ ?_⟩
    have hinf : τ ⊓ σ ∈ S := fun ρ hρ ↦ le_inf (hτ ρ hρ) (hσ ρ hρ)
    exact (hmin hinf inf_le_left).trans inf_le_right
  have := Φ.isIntegral_comap_boundaryStratum R J τ hτ
  let ιτ := IdealSheafData.subschemeMap ((Φ.boundaryStratum R J).comap (Φ.affineChartι R τ))
    (Φ.boundaryStratum R J) (Φ.affineChartι R τ) ((Φ.boundaryStratum R J).le_map_comap _)
  have : IsDominant ιτ := isDominant_boundaryStratum_subschemeMap Φ R hτJ
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨ιτ.irreducibleSpace_of_isDominant, isReduced_boundaryStratum_subscheme Φ R J⟩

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
    have := isEmpty_comap_boundaryStratum_subscheme_of_exists_not_le Φ R J σ hle
    exact ⟨fun x ↦ isEmptyElim x⟩

private lemma card_le_finrank_of_forall_le {Φ : Fan i} (hΦ : Φ.IsSimplicial) {J : Finset Φ.Ray}
    {σ : Φ.cones} (hle : ∀ ρ ∈ J, ρ.toCone ≤ σ) : J.card ≤ Module.finrank ℤ N := by
  have := Φ.lattice.finiteDimensional
  rw [← Φ.card_raySlice hle, Φ.lattice.finrank_eq]
  have := ToricRay.finite_of_fg (Φ.isToricCone σ.property).fg
  refine (Finset.card_le_natCard _).trans ?_
  have h := finrank_span_face_eq_card_rays_of_isSimplicial ((Fan.isSimplicial_iff.mp hΦ) σ)
    ⟨σ.val, PointedCone.IsFaceOf.refl _⟩
  exact h.ge.trans (Submodule.finrank_le _)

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
  obtain ⟨hiso, heq⟩ := exists_chartSubschemeIso Φ R D σ'
  rw [← Category.assoc, heq, Category.assoc, Category.assoc,
    Φ.affineChartι_finiteFanSchemeToSpec R σ']
  have := smoothOfRelativeDimension_comap_boundaryStratum R hΦ J σ'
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
        have := card_le_finrank_of_forall_le hΦ.isSimplicial (forall_le_of_subscheme_point Φ R hz)
        omega⟩⟩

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

/-- Index the branch tuple summands by rays instead of the enumerated components. -/
noncomputable def Fan.rayBranchEquiv (Φ : Fan i) (R : Type u) [CommRing R] (J : Type) :
    (J ↪ Φ.Ray) ≃ (J ↪ (Φ.boundarySNCData R).ι) :=
  Equiv.embeddingCongr (Equiv.refl J) Φ.rayCardEquiv.symm

theorem Fan.stratum_rayBranchEquiv (Φ : Fan i) (R : Type u) [CommRing R]
    {J : Type} [Fintype J] (c : J ↪ Φ.Ray) :
    (Φ.boundarySNCData R).stratum (Finset.univ.map (Φ.rayBranchEquiv R J c)) =
      Φ.boundaryStratum R (Finset.univ.map c) := by
  rw [Φ.boundarySNCData_stratum]
  -- The SNC index type reduces to the lifted finite domain of the ray enumeration.
  erw [Finset.map_map]
  congr 2
  ext j : 1
  exact Φ.rayCardEquiv.apply_symm_apply (c j)

/-- On a simplicial fan over a nontrivial ring, `(Φ.boundarySNCData R).branchTuple J` decomposes as
the coproduct of the nonempty boundary strata indexed by injections `c : J ↪ Φ.Ray` whose images
span a cone of `Φ`. -/
noncomputable def Fan.IsSimplicial.sigmaIsoBranchTuple (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [Nontrivial R] (J : Type) [Fintype J] :
    (∐ fun c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
      (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) ≅
      (Φ.boundarySNCData R).branchTuple J := by
  exact sigmaSubtypeIsoOfIsEmpty
      (fun c : J ↪ Φ.Ray ↦ (Φ.boundaryStratum R (Finset.univ.map c)).subscheme)
      (fun c ↦ (⨆ j : J, (c j).toCone.val) ∈ Φ.cones)
      (fun c hc ↦ by
        rw [← not_nonempty_iff, hΦ.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones R,
          iSup_mem_map_univ]; exact hc) ≪≫
    (Sigma.mapIso fun c ↦ eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (Φ.stratum_rayBranchEquiv R c).symm)) ≪≫
    Limits.Sigma.reindex (Φ.rayBranchEquiv R J) (fun c' : J ↪ (Φ.boundarySNCData R).ι ↦
      ((Φ.boundarySNCData R).stratum (Finset.univ.map c')).subscheme) ≪≫
    (Φ.boundarySNCData R).branchTupleIso J

@[reassoc]
theorem Fan.IsSimplicial.sigmaι_sigmaIsoBranchTuple_hom (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [Nontrivial R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones}) :
    Sigma.ι _ c ≫ (hΦ.sigmaIsoBranchTuple R J).hom =
      eqToHom (congrArg IdealSheafData.subscheme (Φ.stratum_rayBranchEquiv R c.val).symm) ≫
        Sigma.ι (fun b ↦ ((Φ.boundarySNCData R).stratum (Finset.univ.map b)).subscheme)
          (Φ.rayBranchEquiv R J c.val) ≫ ((Φ.boundarySNCData R).branchTupleIso J).hom := by
  simp only [sigmaIsoBranchTuple, Iso.trans_hom]
  -- The middle coproduct is indexed by the composite of the ray and component enumerations.
  erw [ι_sigmaSubtypeIsoOfIsEmpty_hom_assoc, Sigma.ι_mapIso_hom_assoc,
    Sigma.ι_reindex_hom_assoc (Φ.rayBranchEquiv R J)
      (fun b ↦ ((Φ.boundarySNCData R).stratum (Finset.univ.map b)).subscheme) c.val, eqToIso.hom]

@[reassoc (attr := simp)]
theorem Fan.IsSimplicial.sigmaι_sigmaIsoBranchTuple_hom_toBase (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [Nontrivial R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones}) :
    Sigma.ι _ c ≫ (hΦ.sigmaIsoBranchTuple R J).hom ≫ (Φ.boundarySNCData R).branchTupleToBase J =
      (Φ.boundaryStratum R (Finset.univ.map c.val)).subschemeι := by
  rw [hΦ.sigmaι_sigmaIsoBranchTuple_hom_assoc, Scheme.SNCData.sigmaι_branchTupleIso_hom_toBase]
  exact IdealSheafData.eqToHom_subschemeι (Φ.stratum_rayBranchEquiv R c.val).symm

@[reassoc (attr := simp)]
theorem Fan.IsSimplicial.sigmaι_sigmaIsoBranchTuple_hom_π (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [Nontrivial R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones}) (j : J) :
    Sigma.ι _ c ≫ (hΦ.sigmaIsoBranchTuple R J).hom ≫
        TauCeti.AlgebraicGeometry.distinctFiberProduct.π
          (Φ.boundarySNCData R).componentUnionToBase J j =
      eqToHom (congrArg IdealSheafData.subscheme (Φ.stratum_rayBranchEquiv R c.val).symm) ≫
        IdealSheafData.inclusion ((Φ.boundarySNCData R).comp_le_stratum
          (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)) ≫
        Sigma.ι (fun i ↦ ((Φ.boundarySNCData R).comp i).subscheme)
          (Φ.rayBranchEquiv R J c.val j) := by
  rw [hΦ.sigmaι_sigmaIsoBranchTuple_hom_assoc, Scheme.SNCData.sigmaι_branchTupleIso_hom_π]

/-- Forgetting branches restricts the component indexing injection. -/
@[reassoc (attr := simp)]
theorem Fan.IsSimplicial.sigmaι_sigmaIsoBranchTuple_hom_map (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [Nontrivial R] {J J' : Type} [Fintype J] [Fintype J']
    (e : J' ↪ J) (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones}) :
    Sigma.ι _ c ≫ (hΦ.sigmaIsoBranchTuple R J).hom ≫
        TauCeti.AlgebraicGeometry.distinctFiberProduct.map
          (Φ.boundarySNCData R).componentUnionToBase e =
      eqToHom (congrArg IdealSheafData.subscheme (Φ.stratum_rayBranchEquiv R c.val).symm) ≫
        IdealSheafData.inclusion ((Φ.boundarySNCData R).stratum_univ_map_trans_le e
          (Φ.rayBranchEquiv R J c.val)) ≫
        Sigma.ι (fun b ↦ ((Φ.boundarySNCData R).stratum (Finset.univ.map b)).subscheme)
          (e.trans (Φ.rayBranchEquiv R J c.val)) ≫
          ((Φ.boundarySNCData R).branchTupleIso J').hom := by
  rw [hΦ.sigmaι_sigmaIsoBranchTuple_hom_assoc, Scheme.SNCData.sigmaι_branchTupleIso_hom_map]


/-- On a simplicial fan, `(Φ.boundarySNCData R).branchTuple J` is nonempty iff
`J` injects into rays spanning a cone of `Φ`. -/
theorem Fan.IsSimplicial.nonempty_branchTuple_iff (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [Nontrivial R] (J : Type) [Finite J] :
    Nonempty ((Φ.boundarySNCData R).branchTuple J) ↔
      ∃ c : J ↪ Φ.Ray, (⨆ j : J, (c j).toCone.val) ∈ Φ.cones := by
  have := Fintype.ofFinite J
  rw [← (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (hΦ.sigmaIsoBranchTuple R J))).nonempty_congr]
  refine ⟨fun ⟨x⟩ ↦ let ⟨c, _, _⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ x
    ⟨c.val, c.property⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hne : Nonempty (Φ.boundaryStratum R (Finset.univ.map c)).subscheme := by
    rw [hΦ.nonempty_boundaryStratum_subscheme_iff_iSup_mem_cones R, iSup_mem_map_univ]; exact hc
  exact ⟨(Sigma.ι (fun c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
    (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) ⟨c, hc⟩).base hne.some⟩

/-- On a simplicial fan over any ring, `branchTuple J` is empty when `Module.finrank ℤ N < #J`. -/
theorem Fan.IsSimplicial.isEmpty_branchTuple_of_finrank_lt (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] (J : Type) [Finite J] (hlt : Module.finrank ℤ N < Nat.card J) :
    IsEmpty ((Φ.boundarySNCData R).branchTuple J) := by
  let := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card] at hlt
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

/-- On a simplicial fan over a domain, the connected components of `branchTuple J` are indexed by
injections `c : J ↪ Φ.Ray` whose images span a cone of `Φ`. -/
noncomputable def Fan.IsSimplicial.connectedComponentsBranchTupleEquiv (hΦ : Φ.IsSimplicial)
    (R : Type u) [CommRing R] [IsDomain R] (J : Type) [Fintype J] :
    ConnectedComponents ((Φ.boundarySNCData R).branchTuple J) ≃
      {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} := by
  let X := fun c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
    (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme
  let he := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (hΦ.sigmaIsoBranchTuple R J))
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
    (Φ.isIntegral_boundaryStratum_subscheme R
      ((hΦ.exists_cone_forall_le_iff_iSup_mem_cones _).mpr
        (iSup_mem_map_univ c.val ▸ c.property)))).1
  rw [show U c = (he ∘ Sigma.ι X c) '' Set.univ by ext y; simp [U, Set.mem_range, Function.comp]]
  exact isConnected_univ.image _ (he.continuous.comp (Sigma.ι X c).continuous).continuousOn

@[simp] theorem Fan.IsSimplicial.connectedComponentsBranchTupleEquiv_mk
    (hΦ : Φ.IsSimplicial) (R : Type u) [CommRing R] [IsDomain R] {J : Type} [Fintype J]
    (c : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones})
    (x : (Φ.boundaryStratum R (Finset.univ.map c.val)).subscheme) :
    hΦ.connectedComponentsBranchTupleEquiv R J
      (ConnectedComponents.mk ((hΦ.sigmaIsoBranchTuple R J).hom (Sigma.ι
        (fun a : {c : J ↪ Φ.Ray // (⨆ j : J, (c j).toCone.val) ∈ Φ.cones} ↦
          (Φ.boundaryStratum R (Finset.univ.map a.val)).subscheme) c x))) = c := by
  unfold connectedComponentsBranchTupleEquiv
  apply ConnectedComponents.equivOfIsClopenOfIsConnected_mk
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

end BranchTuples

end TauCeti.Toric
