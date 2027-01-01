/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Big.ExceptionalLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Frobenius
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Union
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
import TauCeti.Topology.Sober

/-!
# Keel's criterion for semiampleness

Let `X` be a scheme of characteristic `p`, proper over a Noetherian ring and with an ample class.
Let `b` be any line-bundle class on `X`. Its exceptional locus is the union of the integral closed
subschemes of `X` on which `b` is not big (`LineBundleClass.exceptionalLocus`). Keel's criterion
says that `b` is semiample exactly when its restriction to the exceptional locus is. In the geometry
of Schubert varieties in the Witt vector affine Grassmannian it reduces the semiampleness of a
determinant line bundle on a resolution to its restriction to the boundary, where the resolution
contracts curves.

Keel states the criterion for a nef class on a projective scheme over a field. Nefness is not needed
when the exceptional locus is defined through bigness: a class which is semiample on its exceptional
locus is nonnegative on the curves in it, and it is positive on the other curves because it is big
on them. The ample class is used to write a power of `b` on a component as the product of an ample
class and the class of an effective divisor.

The criterion fails in characteristic zero, by an example of Keel: a nef and big class on a surface
can be trivial on its exceptional curve without being torsion on the thickenings of the curve. It
also fails if `X` is not proper. For instance, let `b` be a nef and big class on a smooth projective
surface whose exceptional locus is an elliptic curve `E`, and suppose that `b` is not torsion on
`E`. Then all sections of the positive powers of `b` vanish on `E`. Removing a point of `E` makes
the exceptional locus empty, but `b` does not become semiample.

**The proof** is by Noetherian induction over the closed subsets of `X`. If `b` is big on a
component of `X`, then a power of `b` on this component is the product of an ample class and the
class of an effective Cartier divisor `D`. The divisor can be chosen to contain the intersection
with the other components. By induction `b` is semiample on the union of `D` and the other
components, and this extends to `X` by lifting high Frobenius powers of sections
(`LineBundleClass.isSemiample_iff_pullback_subschemeι_of_isAmple_pow_mul`). If `b` is big on no
component of `X`, then `X` is the exceptional locus.

## Main results

All are in the namespace `TauCeti.AlgebraicGeometry.LineBundleClass`.

* `isSemiample_iff_pullback_exceptionalLocus`: Keel's criterion.
* `isSemiample_iff_pullback_subschemeι_of_exceptionalLocus_le`: the same for any closed subscheme
  containing the exceptional locus.
* `isSemiample_prod_pow_iff_pullback_subschemeι`: the criterion for a product of positive powers of
  classes `d i`, some product of powers of which is ample, and a closed subscheme outside of which
  the `d i` have nonvanishing sections.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. 149 (1999), 253–286, Theorem 0.2 for the criterion and Section 3 for the example in
  characteristic zero.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.4, where the criterion is applied to determinant line bundles.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
  {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
  {b c : LineBundleClass X} (hc : c.IsAmple)

include hX f hc

/-- The inductive step of Keel's criterion. Let `η` be the generic point of an irreducible component
of `X` on which `b` is big. If `b` is semiample on the reduced closed subschemes of `X` which do not
contain `η`, then `b` is semiample. -/
private theorem isSemiample_of_forall_notMem {η : X} (hη : η ∈ genericPoints X)
    (hbig : (pullback (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subschemeι b).IsBig)
    (h : ∀ C : Closeds X, η ∉ C → (pullback (vanishingIdeal C).subschemeι b).IsSemiample) :
    b.IsSemiample := by
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType f
  let J := vanishingIdeal (X := X) ⟨closure {η}, isClosed_closure⟩
  have hgen : J.subschemeι (genericPoint J.subscheme) = η :=
    subschemeι_genericPoint_vanishingIdeal_closure_singleton η
  -- An open set `o` of `X` containing `η` and contained in its closure.
  obtain ⟨o, ho, hne, hoη⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent (closure {η}) hη
  have hηo : η ∈ o := (isGenericPoint_closure.mem_open_set_iff ho).mpr
    (hne.mono (Set.subset_inter hoη subset_rfl))
  -- The zeros `D` of a section on the closure of `η`, containing all points outside `o`.
  have hcJ := hc.pullback J.subschemeι
  have := hcJ.compactSpace
  have := hcJ.quasiSeparatedSpace
  obtain ⟨n, -, M, hM, s, hs, hso⟩ := hbig.exists_nonvanishingLocus_le (pullback J.subschemeι c)
    (U := J.subschemeι ⁻¹ᵁ ⟨o, ho⟩) ⟨genericPoint J.subscheme, by simpa [hgen] using hηo⟩
  have hs₀ : s ≠ 0 := by
    rintro rfl
    simpa [Modules.nonvanishingLocus_zero] using hs.nonempty
  have hD := M.isEffectiveCartier_zeroIdealSheaf hs₀
  have hDs (x : J.subscheme) :
      x ∈ (M.zeroIdealSheaf s).support ↔ x ∉ M.obj.nonvanishingLocus s :=
    (not_iff_comm.mp (M.notMem_support_zeroIdealSheaf_iff s x)).symm
  let C : Closeds X := ⟨oᶜ ∪ J.subschemeι '' (M.zeroIdealSheaf s).support,
    ho.isClosed_compl.union (J.subschemeι.isClosedMap _ (M.zeroIdealSheaf s).support.isClosed)⟩
  have hηC : η ∉ C := by
    rintro (hη | ⟨x, hx, hxη⟩)
    · exact hη hηo
    · obtain rfl : x = genericPoint _ := J.subschemeι.injective (hxη.trans hgen.symm)
      have : Nonempty (M.obj.nonvanishingLocus s) := hs.nonempty.to_subtype
      exact (hDs _).mp hx (Scheme.genericPoint_mem (M.obj.nonvanishingLocus s))
  refine (isSemiample_iff_pullback_subschemeι_of_isAmple_pow_mul hX f (I := vanishingIdeal C)
    (J := J) ?_ hD ?_ (n := n) ?_).mpr (h C hηC)
  · rw [support_vanishingIdeal, support_vanishingIdeal, eq_top_iff]
    exact fun x _ ↦ (em (x ∈ o)).symm.imp Or.inl fun hx ↦ hoη hx
  · ext x
    rw [support_vanishingIdeal]
    refine ⟨?_, fun hx ↦ .inr ⟨x, hx, rfl⟩⟩
    rintro (hx | ⟨y, hy, hyx⟩)
    · exact (hDs x).mpr fun hxs ↦ hx (hso hxs)
    · rwa [← J.subschemeι.injective hyx]
  · rwa [hM, M.mk_toInvertibleSheaf_zeroIdealSheaf hs₀, mul_inv_cancel_right]

/-- **Keel's criterion.** Let `X` be a scheme of characteristic `p`, proper over a Noetherian ring
and with an ample class, and `V(J)` a closed subscheme containing the exceptional locus of `b` as a
set. Then `b` is semiample exactly when its restriction to `V(J)` is. -/
theorem isSemiample_iff_pullback_subschemeι_of_exceptionalLocus_le {J : X.IdealSheafData}
    (hJ : b.exceptionalLocus ≤ J.support) :
    b.IsSemiample ↔ (pullback J.subschemeι b).IsSemiample := by
  refine ⟨fun hb ↦ hb.pullback _, fun hb ↦ ?_⟩
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType f
  suffices H : ∀ C : Closeds X, (pullback (vanishingIdeal C).subschemeι b).IsSemiample from
    (isSemiample_pullback_subschemeι_iff_of_isNilpotent hX
      ((vanishingIdeal ⊤).isNilpotent_of_support_eq_top (support_vanishingIdeal ⊤))).mp (H ⊤)
  intro C
  induction C using WellFoundedLT.induction with
  | ind C ih =>
  by_cases hC : C ≤ b.exceptionalLocus
  · -- On subschemes of the exceptional locus, `b` is semiample by assumption.
    have hle : J ≤ vanishingIdeal C := le_support_iff_le_vanishingIdeal.mp (hC.trans hJ)
    simpa only [pullback_comp, inclusion_subschemeι] using hb.pullback (inclusion hle)
  -- Otherwise `b` is big on some component of `C`.
  obtain ⟨x, hxC, hx⟩ := not_le_iff_exists_mem_notMem.mp hC
  obtain ⟨z, hzC, hzx, hz⟩ := C.isClosed.exists_maximal_specializes hxC
  let i := (vanishingIdeal C).subschemeι
  have hi : Set.range i = C := by rw [range_subschemeι, support_vanishingIdeal]
  obtain ⟨η, rfl⟩ := hi.ge hzC
  refine isSemiample_of_forall_notMem (natCast_eq_zero_of_hom i hX) (i ≫ f)
    (hc.pullback i) (η := η) ?_ ?_ fun C' hC' ↦ ?_
  · exact mem_genericPoints_iff.mpr fun y hy ↦
      i.injective (hz _ (hi.le ⟨y, rfl⟩) (hy.map i.continuous))
  · rw [pullback_comp]
    refine not_not.mp fun hbig ↦ hx (b.exceptionalLocus.isClosed.stableUnderSpecialization hzx
      (range_subset_exceptionalLocus _ hbig ?_))
    exact ⟨genericPoint _, by
      rw [Scheme.Hom.comp_apply, subschemeι_genericPoint_vanishingIdeal_closure_singleton]⟩
  · -- A closed subset of `C` not containing `η` is smaller than `C`.
    let C'' : Closeds X := ⟨i '' C', i.isClosedMap _ C'.isClosed⟩
    have hlt : C'' < C := by
      refine lt_of_le_of_ne ((Set.image_subset_range _ _).trans hi.le) fun h ↦ ?_
      obtain ⟨y, hy, hyη⟩ := h.ge hzC
      exact hC' (i.injective hyη ▸ hy)
    have := (ih C'' hlt).pullback (subschemeMap (vanishingIdeal C') (vanishingIdeal C'') i
      (vanishingIdeal_le_map_vanishingIdeal i (Set.mapsTo_image _ _)))
    rwa [pullback_comp, subschemeMap_subschemeι, ← pullback_comp] at this

/-- **Keel's criterion**, for the exceptional locus with its reduced structure: `b` is semiample
exactly when its restriction to the exceptional locus is. -/
theorem isSemiample_iff_pullback_exceptionalLocus :
    b.IsSemiample ↔
      (pullback (vanishingIdeal b.exceptionalLocus).subschemeι b).IsSemiample :=
  isSemiample_iff_pullback_subschemeι_of_exceptionalLocus_le hX f hc (support_vanishingIdeal _).ge

omit hc in
/-- **Keel's criterion for an unweighted product.** Let `X` be a scheme of characteristic `p`,
proper over a Noetherian ring, and let `d i` be finitely many classes on `X` such that one product
of powers of the `d i` is ample. Let `J` define a closed subscheme such that all the `d i` are
semiample at every point outside of it, for instance because each has a global section that does not
vanish there. Then a product of positive powers of the `d i` is semiample exactly when its
restriction to this closed subscheme is.

For the determinants of the graded pieces of the universal filtration on a resolution of a Schubert
variety, the closed subscheme is the boundary, where the type of the lattice drops. -/
theorem isSemiample_prod_pow_iff_pullback_subschemeι {ι : Type*} {s : Finset ι}
    {d : ι → LineBundleClass X} {v w : ι → ℕ} (hv : ∀ i ∈ s, 0 < v i)
    (hw : (∏ i ∈ s, d i ^ w i).IsAmple) {J : X.IdealSheafData}
    (hJ : ∀ x ∉ J.support, ∀ i ∈ s, d i ∈ semiampleClassesAt x) :
    (∏ i ∈ s, d i ^ v i).IsSemiample ↔
      (pullback J.subschemeι (∏ i ∈ s, d i ^ v i)).IsSemiample :=
  isSemiample_iff_pullback_subschemeι_of_exceptionalLocus_le hX f hw fun x hx ↦
    by_contra fun hxJ ↦ notMem_exceptionalLocus_prod_pow hv
      (hw.notMem_exceptionalLocus x) (hJ x hxJ) hx

end TauCeti.AlgebraicGeometry.LineBundleClass
