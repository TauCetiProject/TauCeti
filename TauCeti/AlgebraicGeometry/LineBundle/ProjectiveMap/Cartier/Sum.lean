/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Pencil
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
public import TauCeti.AlgebraicGeometry.IdealSheaf.Product.Reduced

/-!
# Pencils cut out by reduced effective Cartier divisors

The general criterion tests degrees on any locally finite closed cover by proper integral
curves, including the maps from normalized components. In particular, let D be a sum of
integral effective Cartier divisors with pairwise distinct ideals
and connected support. Suppose each summand is a proper curve over k on which
L = 𝒪_X(D) has nonpositive degree. If h⁰(X, 𝒪_X) < h⁰(X, L), there exists a morphism
over k from X to the projective line whose scheme-theoretic fibre over the coordinate
point `[0:1]` is D.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v
namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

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
  obtain ⟨hs, hg, heq⟩ :=
    L.exists_projectiveMap_of_sup_eq_top u z hsup (X ↘ Spec (.of k))
  exact ⟨fun j ↦ ![u, z] j.down, hs, hg, heq.trans hu⟩

/-- Suppose D has connected support and is a sum of integral effective Cartier divisors
with pairwise distinct ideals. Assume each summand is a proper curve over k on
which L = 𝒪_X(D) has nonpositive degree. If h⁰(X, 𝒪_X) < h⁰(X, L), there is a morphism
over k from X to the projective line with D as its scheme-theoretic fibre over
`[0:1]`. -/
theorem exists_comap_ker_eq_prod_of_finrank_lt
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : InvertibleSheaf X) {ι : Type v} [Fintype ι] (J : ι → X.IdealSheafData)
    (hJ : ∀ i, (J i).IsEffectiveCartier) (hn : Pairwise fun i j ↦ J i ≠ J j)
    (hL : LineBundleClass.mk (TauCeti.isEffectiveCartier_prod (s := Finset.univ)
      (I := J) (fun i _ ↦ hJ i)).toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [PreconnectedSpace (∏ i, J i).subscheme]
    [∀ i, IsIntegral (J i).subscheme]
    [∀ i, IsProper ((J i).subscheme ↘ Spec (.of k))]
    [∀ i, RelativeDimensionLE 1 ((J i).subscheme ↘ Spec (.of k))]
    (hd : ∀ i, ((InvertibleSheaf.pullback
      (inclusion (finset_prod_le_of_mem J (Finset.mem_univ i)))).obj
      ((InvertibleSheaf.pullback (∏ i, J i).subschemeι).obj L)).eulerDegree k ≤ 0)
    (h : Module.finrank k (Cohomology (𝟙_ X.Modules) 0) < Module.finrank k (Cohomology L.obj 0)) :
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) k
    let r := ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop).hom
    ∃ (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤)) (hs : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤),
      L.projectiveMap s r hs ≫ Proj.toSpecCoeff A = X ↘ Spec (.of k) ∧
      (Proj.coordinatePoint (R := k) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
          (L.projectiveMap s r hs) =
        ∏ i, J i := by
  classical
  let I := ∏ i, J i
  have hD : I.IsEffectiveCartier := TauCeti.isEffectiveCartier_prod (fun i _ ↦ hJ i)
  let : IsReduced I.subscheme :=
    isReduced_subscheme_prod J Finset.univ (fun i _ ↦ inferInstance)
      (fun i _ ↦ (hJ i).locallyPrincipal) (fun i _ j _ hij hle ↦
        hn hij ((hJ i).eq_of_le_of_isIntegral (hJ j).locallyPrincipal hle))
  let f := fun i ↦ inclusion (finset_prod_le_of_mem J (Finset.mem_univ i))
  exact exists_comap_ker_eq_of_finrank_lt_of_cover k L hD hL
    (Y := fun i ↦ (J i).subscheme) f
    (fun i ↦ (f i).isClosedEmbedding.isClosed_range) (locallyFinite_of_finite _)
    (exists_mem_range_inclusion_prod J) hd h

end TauCeti.AlgebraicGeometry.InvertibleSheaf
