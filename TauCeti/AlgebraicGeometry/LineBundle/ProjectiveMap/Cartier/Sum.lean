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
# Pencils cut out by sums of integral divisors

Let D be a sum of integral effective Cartier divisors with pairwise distinct ideals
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
    ∃ g : X ⟶ Proj A, g ≫ Proj.toSpecCoeff A = X ↘ Spec (.of k) ∧
      (Proj.coordinatePoint (R := k) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap g =
        ∏ i, J i := by
  classical
  let I := ∏ i, J i
  have hD : I.IsEffectiveCartier := TauCeti.isEffectiveCartier_prod (fun i _ ↦ hJ i)
  let : IsReduced I.subscheme :=
    isReduced_subscheme_prod J Finset.univ (fun i _ ↦ inferInstance)
      (fun i _ ↦ (hJ i).locallyPrincipal) (fun i _ j _ hij hle ↦
        hn hij ((hJ i).eq_of_le_of_isIntegral (hJ j).locallyPrincipal hle))
  obtain ⟨z, hz⟩ := exists_pullbackSectionsLE_ne_zero_of_finrank_unit_lt k L hD hL h
  let f := fun i ↦ inclusion (finset_prod_le_of_mem J (Finset.mem_univ i))
  have ht : I.subschemeι ⁻¹ᵁ L.obj.nonvanishingLocus z = ⊤ := by
    rw [← I.subschemeι.nonvanishingLocus_pullbackSectionsLE_top (M := L.obj) z]
    let N := (InvertibleSheaf.pullback I.subschemeι).obj L
    exact N.nonvanishingLocus_eq_top_of_eulerDegree_pullback_nonpos f k
        (fun i ↦ (f i).isClosedEmbedding.isClosed_range) (locallyFinite_of_finite _)
        (exists_mem_range_inclusion_prod J) hd _ hz
  obtain ⟨u, hu⟩ := L.exists_zeroIdealSheaf_eq hD hL
  have hc : L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤ := by
    rw [sup_nonvanishingLocus_eq_top_iff, hu, ← I.range_subschemeι,
      ← Scheme.Hom.preimage_eq_top_iff_range_subset]
    exact ht
  obtain ⟨_, hg, heq⟩ :=
    L.exists_projectiveMap_of_sup_eq_top u z hc (X ↘ Spec (.of k))
  exact ⟨_, hg, heq.trans hu⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
