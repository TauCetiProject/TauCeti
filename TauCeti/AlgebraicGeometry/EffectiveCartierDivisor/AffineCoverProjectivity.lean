/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding

/-!
# Affine Cartier covers from a common line-bundle class

If complements of effective Cartier ideals cover a scheme by affine opens and their
associated divisor line bundles have the same class, those opens come from global
sections of one line bundle. This gives ampleness on a quasi-compact scheme and
projectivity on a proper scheme over an affine base.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §6, Theorem 6.4.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- A line bundle of the class of the dual Cartier ideal has a section whose
nonvanishing locus is the complement of the support of the ideal. -/
theorem IsEffectiveCartier.exists_nonvanishingLocus_eq_support_compl
    (hI : I.IsEffectiveCartier) (L : InvertibleSheaf X)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf.dual = LineBundleClass.mk L) :
    ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = I.support.compl := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL
  have hobj : I.sheaf.dual = hI.toInvertibleSheaf.dual.obj := by
    rw [InvertibleSheaf.dual_obj, IsEffectiveCartier.toInvertibleSheaf_obj]
  let e' : (I.sheaf.dual : X.Modules) ≅ L.obj := eqToIso hobj ≪≫ e
  exact ⟨Scheme.Modules.Hom.app e'.hom ⊤ I.dualSheafSection,
    (@Scheme.Modules.nonvanishingLocus_hom_app X I.sheaf.dual hI.isInvertible_dual_sheaf
      L.obj inferInstance e' ⊤ I.dualSheafSection).trans
      hI.nonvanishingLocus_dualSheafSection⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {ι : Type v} (L : InvertibleSheaf X) (I : ι → X.IdealSheafData)
  (hI : ∀ i, (I i).IsEffectiveCartier)
  (hL : ∀ i, LineBundleClass.mk (hI i).toInvertibleSheaf.dual = LineBundleClass.mk L)
  (ha : ∀ i, IsAffineOpen (I i).support.compl) (hc : (⨆ i, (I i).support.compl) = ⊤)

include I hI hL ha hc

/-- A common divisor line-bundle class of an affine Cartier cover is ample. -/
theorem isAmple_of_isAffineOpen_support_compl [CompactSpace X] :
    (LineBundleClass.mk L).IsAmple := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  have hx : x ∈ (⨆ i, (I i).support.compl) := hc ▸ Opens.mem_top x
  obtain ⟨i, hx⟩ := Opens.mem_iSup.mp hx
  obtain ⟨s, hs⟩ := (hI i).exists_nonvanishingLocus_eq_support_compl L (hL i)
  exact ⟨1, Nat.one_pos, L, (pow_one _).symm, s, hs ▸ hx, hs ▸ ha i⟩

/-- A proper scheme over an affine base with an affine Cartier cover whose divisor line bundles
have one class is projective. -/
theorem isProjectiveOver_of_isAffineOpen_support_compl {R : Type u} [CommRing R]
    [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] : X.IsProjectiveOver R := by
  classical
  choose s hs using fun i ↦ (hI i).exists_nonvanishingLocus_eq_support_compl L (hL i)
  -- Index the same opens by sections in the universe of the scheme.
  refine L.isProjectiveOver_of_isAffineOpen (I := Set.range s) Subtype.val ?_ ?_
  · rintro ⟨_, i, rfl⟩
    exact hs i ▸ ha i
  · refine top_unique ?_
    calc
      ⊤ = ⨆ i, (I i).support.compl := hc.symm
      _ ≤ ⨆ t : Set.range s, L.obj.nonvanishingLocus t.val := by
        refine iSup_le fun i ↦ ?_
        exact hs i ▸ le_iSup (fun t : Set.range s ↦ L.obj.nonvanishingLocus t.val) ⟨s i, i, rfl⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
