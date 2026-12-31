/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sections
import TauCeti.AlgebraicGeometry.IntersectionNumber.Blowup

/-!
# Vanishing of `H¹` in degree `2g - 2` on a smooth curve

Let `C` be a smooth proper geometrically connected curve of genus `g` over a field `k`. A line
bundle `N` on `C` of degree larger than `2g - 2` has no `H¹`, but in degree `2g - 2` the canonical
bundle has one. This file proves the vanishing from degree `2g - 2` on if, for some reduced
effective divisor `D` on `C`, the line bundle `N(D)` has a section that is nonzero at exactly one
point of `D`, and this point has residue field `k`. For this it is enough that `C` is connected, as
a connected curve with a rational point is geometrically connected.

For the canonical bundle such a section would be a differential form whose only pole is a simple one
at a rational point, which the residue theorem forbids. The proof uses no differentials. If the
section `s` is nonzero at `q` and at no other point of `D`, it is a section of `N(q)`. This has
degree larger than `2g - 2`, hence no `H¹`. As `s` generates its fibre at `q`, neither has `N`.

## Main result

* `InvertibleSheaf.subsingleton_cohomology_one_of_twist_of_mem_nonvanishingLocus`: this vanishing,
  with the ideal `J` of `D` in place of `D`, for `N ≅ L ⊗ J` and a section of `L`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Example 1.3.4: vanishing above degree `2g - 2`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- **Vanishing of `H¹` from degree `2g - 2` on.** Let `C` be a smooth proper connected curve of
genus `g` over a field `k`, `J` the invertible ideal of a reduced closed subscheme, and `N ≅ L ⊗ J`
line bundles on `C` with `deg N ≥ 2g - 2`. If a section of `L` does not vanish at one point `q` of
the support of `J`, of residue degree one over `k`, and vanishes at all other points of the support,
then `H¹(C, N) = 0`. -/
theorem subsingleton_cohomology_one_of_twist_of_mem_nonvanishingLocus
    {k : Type u} [Field k] {C : Scheme.{u}} [ConnectedSpace C] [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {J : C.IdealSheafData} (hJ : J.IsEffectiveCartier) [IsReduced J.subscheme]
    {L N : InvertibleSheaf C}
    (hN : LineBundleClass.mk N = LineBundleClass.mk L * LineBundleClass.mk hJ.toInvertibleSheaf)
    (hdeg : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 ≤
      N.eulerDegree k)
    {s : Γ(L.obj, ⊤)} {q : C} (hq : q ∈ J.support)
    (hqdeg : (C ↘ Spec (.of k)).residueDegree q = 1) (hqs : q ∈ L.obj.nonvanishingLocus s)
    (hs : ∀ z ∈ J.support, z ≠ q → z ∉ L.obj.nonvanishingLocus s) :
    Subsingleton (Cohomology N.obj 1) := by
  obtain ⟨_, hσ, -⟩ := exists_section_of_residueDegree_eq_one hqdeg
  have := geometricallyConnected_of_section hσ
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k))
  have hdim : topologicalKrullDim C ≤ 1 :=
    (relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mp inferInstance
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hdim
  -- The support of `J` is discrete, so all its subsets are closed.
  have := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have := hJ.isLocallyArtinian_subscheme hdim
  have hcl {A : Set C} (hA : A ⊆ J.support) : IsClosed A :=
    (J.subschemeι.isClosedEmbedding.isClosed_iff_preimage_isClosed
      (hA.trans J.range_subschemeι.ge)).mpr (isClosed_discrete _)
  have hqc : IsClosed ({q} : Set C) := hcl (Set.singleton_subset_iff.mpr hq)
  let I := IdealSheafData.vanishingIdeal ⟨(J.support : Set C) \ {q}, hcl Set.sdiff_subset⟩
  have hI : (I.support : Set C) = (J.support : Set C) \ {q} :=
    IdealSheafData.coe_support_vanishingIdeal _
  have hJm : J = I * (C.fromSpecResidueField q).ker :=
    J.eq_vanishingIdeal_mul_ker_fromSpecResidueField hq hqc _
  have hIm := isEffectiveCartier_mul_iff.mp (hJm ▸ hJ)
  -- The section `s` is a section of `B = L ⊗ I`, and `N` is the twist of `B` by the ideal of `q`.
  obtain ⟨B, hB⟩ := LineBundleClass.mk_surjective
    (LineBundleClass.mk L * LineBundleClass.mk hIm.1.toInvertibleSheaf)
  have hN' : LineBundleClass.mk N =
      LineBundleClass.mk B * LineBundleClass.mk hIm.2.toInvertibleSheaf := by
    rw [hB, hN, LineBundleClass.mk_toInvertibleSheaf_congr hJ
      (isEffectiveCartier_mul hIm.1 hIm.2) hJm, LineBundleClass.mk_toInvertibleSheaf_mul, mul_assoc]
  obtain ⟨u, hu⟩ := hIm.1.exists_nonvanishingLocus_inf_eq hB (s := s) (by
    refine (Scheme.Modules.nonvanishingLocus_eq_bot_iff _).mp (eq_bot_iff.mpr fun z hz ↦ ?_)
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections] at hz
    have hz' := hI.le (I.range_subschemeι.le ⟨z, rfl⟩)
    exact (hs _ hz'.1 hz'.2 hz).elim)
  have hd : N.eulerDegree k = B.eulerDegree k - 1 := by
    have h := LineBundleClass.intersectionNumber_id_inv_mk_ker_fromSpecResidueField_eq_residueDegree
      k hqc hIm.2
    have h' := congrArg (LineBundleClass.intersectionNumber k (𝟙 C)) hN'
    rw [LineBundleClass.intersectionNumber_inv_of_isIntegral, hqdeg] at h
    rw [LineBundleClass.intersectionNumber_mul_of_isIntegral, neg_eq_iff_eq_neg.mp h] at h'
    simpa only [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id,
      LineBundleClass.eulerDegree_mk, Nat.cast_one, ← sub_eq_add_neg] using h'
  have : Subsingleton (Cohomology B.obj 1) :=
    subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
      (k := k) B (by linarith)
  exact hIm.2.subsingleton_cohomology_one_of_support_subset hN'
    ((C ↘ Spec (.of k)).appTop_subschemeι_ker_fromSpecResidueField_surjective hqdeg) (s₀ := u)
    (support_ker_fromSpecResidueField_of_isClosed hqc ▸
      Set.singleton_subset_iff.mpr (hu.ge hqs).1) ‹_›

end TauCeti.AlgebraicGeometry.InvertibleSheaf
