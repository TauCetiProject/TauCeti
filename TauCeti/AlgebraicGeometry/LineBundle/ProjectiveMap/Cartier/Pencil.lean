/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem.ComponentDegree
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Pencil

/-!
# Pencils through an effective Cartier divisor

If `H¹(X, 𝒪_X) = 0`, a section cutting out an effective Cartier divisor `D` extends
to a base-point-free pair precisely when the normal bundle on `D` is trivial.
The two sections then define a morphism to the projective line. The point `[0:1]` cut out
by the first coordinate pulls back to `D` as a closed subscheme.

For a reduced preconnected divisor, a second criterion uses growth of global sections
and nonpositive degree on a locally finite closed cover by proper integral curves.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules _root_.TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

variable {I : X.IdealSheafData}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A trivial normal bundle and vanishing first structure-sheaf cohomology yield
a morphism to the relative projective line pulling the first coordinate hyperplane
back to the prescribed divisor scheme-theoretically. -/
theorem exists_projectiveMap_of_mk_pullback_eq_one
    (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    (h : LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1)
    {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R)) :
    ∃ (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤))
      (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤),
      L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f ∧
      (Proj.coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
        (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc) = I := by
  obtain ⟨u, z, hu, hz⟩ :=
    (L.mk_pullback_eq_one_iff_exists_zeroIdealSheaf_eq_and_sup_eq_top hI hL hvan).mp h
  exact ⟨_, L.iSup_nonvanishingLocus_pair_eq_top hz, L.projectiveMap_appTop_toSpecCoeff _ _ f,
    (L.comap_ker_coordinatePoint_one_projectiveMap_pair _ _
      (L.iSup_nonvanishingLocus_pair_eq_top hz)).trans hu⟩

open _root_.AlgebraicGeometry.Scheme.IdealSheafData
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A reduced, preconnected effective Cartier divisor is a fibre of a pencil if the
space of sections grows and the associated line bundle has nonpositive degree on a
locally finite closed cover of the divisor by proper integral curves. -/
theorem exists_comap_ker_eq_of_finrank_lt_of_cover
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : InvertibleSheaf X) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [PreconnectedSpace I.subscheme] [IsReduced I.subscheme]
    {ι : Type v} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ I.subscheme)
    [∀ i, (Y i).Over (Spec (.of k))] [∀ i, IsIntegral (Y i)]
    [∀ i, IsProper (Y i ↘ Spec (.of k))] [∀ i, RelativeDimensionLE 1 (Y i ↘ Spec (.of k))]
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : I.subscheme, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((InvertibleSheaf.pullback (f i)).obj
      ((InvertibleSheaf.pullback I.subschemeι).obj L)).eulerDegree k ≤ 0)
    (h : Module.finrank k (Cohomology (𝟙_ X.Modules) 0) < Module.finrank k (Cohomology L.obj 0)) :
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) k
    let r := ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop).hom
    ∃ (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤)) (hs : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤),
      L.projectiveMap s r hs ≫ Proj.toSpecCoeff A = X ↘ Spec (.of k) ∧
      (Proj.coordinatePoint (R := k) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
          (L.projectiveMap s r hs) =
        I := by
  obtain ⟨z, hz⟩ := exists_pullbackSectionsLE_ne_zero_of_finrank_unit_lt k L hI hL h
  have ht : I.subschemeι ⁻¹ᵁ L.obj.nonvanishingLocus z = ⊤ := by
    rw [← I.subschemeι.nonvanishingLocus_pullbackSectionsLE_top (M := L.obj) z]
    -- By pullback_obj_obj the section in hz is also a section of the pulled back line bundle.
    let N := (InvertibleSheaf.pullback I.subschemeι).obj L
    exact N.nonvanishingLocus_eq_top_of_eulerDegree_pullback_nonpos
      f k hc hl hcover hd _ hz
  obtain ⟨u, hu⟩ := L.exists_zeroIdealSheaf_eq hI hL
  have hsup : L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤ := by
    rw [sup_nonvanishingLocus_eq_top_iff, hu, ← I.range_subschemeι,
      ← Scheme.Hom.preimage_eq_top_iff_range_subset]
    exact ht
  exact ⟨_, L.iSup_nonvanishingLocus_pair_eq_top hsup,
    L.projectiveMap_appTop_toSpecCoeff _ _ (X ↘ Spec (.of k)),
    (L.comap_ker_coordinatePoint_one_projectiveMap_pair _ _
      (L.iSup_nonvanishingLocus_pair_eq_top hsup)).trans hu⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
