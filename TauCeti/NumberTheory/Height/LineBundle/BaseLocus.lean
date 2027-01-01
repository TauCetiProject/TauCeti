/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.NumberTheory.Height.LineBundle.WeilHeight
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Presentation
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Sets.Closeds
import TauCeti.Topology.Sets.OpenCover

/-!
# Lower bounds for Weil heights off the base locus

Let `X` be a projective scheme over a generalized global field `K`, let `Ω` be an algebraic
extension of `K`, and let `L` be a line bundle on `X`. The *base locus* of `L` is the closed set of
common zeros of all global sections of `L`, the support of the base ideal
`TauCeti.AlgebraicGeometry.InvertibleSheaf.baseIdeal` of the family of all global sections; it is
empty if `L` is globally generated, and all of `X` if `L` has no nonzero section. This file shows
that every height function of `L` is bounded below on the points of `X` with values in `Ω` that lie
off the base locus (`TauCeti.AlgebraicGeometry.weilHeight_bddBelow_off_baseLocus`).

More precisely, for finitely many sections `s i` of `L`, a height function of `L` is, up to a
constant, at least the height for the `s i` at the points where the `s i` are not all zero
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_sectionsHeight_le_add_of_mk_eq_weilHeight`).
If the `s i` have no common zero, the two functions differ by a bounded function
(`TauCeti.AlgebraicGeometry.weilHeight_mk`).

If some positive power of the line bundle is globally generated, for instance if the line bundle is
ample, its height functions are bounded below at all points
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsSemiample.exists_neg_le_of_mk_eq_weilHeight`).

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.SchemePointTopology

universe u

namespace TauCeti.AlgebraicGeometry

variable {K : Type u} [Field K] [Height.GeneralizedGlobalField K]
  {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K] {Ω : Type u} [Field Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **A height function of a line bundle dominates the height for finitely many sections off their
common zeros.** Let `h` be a height function of `L`, and let `s i` be finitely many global sections
of `L`, which may have common zeros. There is a constant `C` such that the height for the `s i` is
at most `h x + C` at all points `x` of `X` with values in `Ω` at which some `s i` does not
vanish. -/
theorem InvertibleSheaf.exists_sectionsHeight_le_add_of_mk_eq_weilHeight (L : InvertibleSheaf X)
    {ι : Type*} [Finite ι] (s : ι → Γ(L.obj, ⊤))
    {h : Points (R := Ω) (X ↘ Spec (.of K)) → ℝ}
    (hh : HeightClass.mk h = weilHeight K Ω (Additive.ofMul (LineBundleClass.mk L))) :
    ∃ C : ℝ, ∀ x : Points (R := Ω) (X ↘ Spec (.of K)),
      (∃ i, x.val (IsLocalRing.closedPoint Ω) ∈ L.obj.nonvanishingLocus (s i)) →
        L.sectionsHeight K s x.val ≤ h x + C := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
  -- Choose `M` such that `M` and `L ⊗ M` are globally generated, by the `t j` and the `u k`.
  obtain ⟨b, c, hb, hc, hbc⟩ :=
    LineBundleClass.exists_isGloballyGenerated_eq_div K (LineBundleClass.mk L)
  obtain ⟨M, rfl, hM⟩ := LineBundleClass.isGloballyGenerated_iff.mp hc
  rw [eq_div_iff_mul_eq', ← LineBundleClass.mk_tensorProduct] at hbc
  rw [← hbc, LineBundleClass.isGloballyGenerated_mk_iff] at hb
  obtain ⟨m, t, ht⟩ := hM.exists_finite_iSup_nonvanishingLocus_eq_top
  obtain ⟨n, u, hu⟩ := hb.exists_finite_iSup_nonvanishingLocus_eq_top
  -- The products `s i ⊗ t j` are sections of `L ⊗ M`, so their height is at most that of the `u k`.
  obtain ⟨C₁, -, hC₁⟩ := (L.tensorProduct M).exists_sectionsHeight_le_add K Ω hu
    fun p : ι × Fin m ↦ (InvertibleSheaf.tensorProductObjIso L M).inv.app ⊤
      (Scheme.Modules.tmulRight L.obj (t p.2) (s p.1))
  have hadd : HeightClass.mk (h + fun x ↦ M.sectionsHeight K t x.val) =
      HeightClass.mk fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦
        (L.tensorProduct M).sectionsHeight K u x.val := by
    rw [← weilHeight_mk K Ω _ hu, LineBundleClass.mk_tensorProduct, ofMul_mul, map_add, ← hh,
      weilHeight_mk K Ω M ht, ← Submodule.Quotient.mk_add]
  obtain ⟨C₂, hC₂⟩ := HeightClass.mk_eq_mk_iff.mp hadd
  refine ⟨C₁ + C₂, fun x hx ↦ ?_⟩
  have h₁ := hC₁ x
  have h₂ := (abs_le.mp (hC₂ x)).1
  rw [Pi.add_apply] at h₂
  rw [InvertibleSheaf.sectionsHeight_tensorProduct K hx
    ((TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem _).mp ht _)] at h₁
  linarith

/-- **Weil heights are bounded below off the base locus.** Every height function `h` of a line
bundle `L` is bounded below on the points of `X` with values in `Ω` that do not lie in the base
locus of `L`, the set of common zeros of all global sections of `L`. -/
theorem weilHeight_bddBelow_off_baseLocus (L : InvertibleSheaf X)
    {h : Points (R := Ω) (X ↘ Spec (.of K)) → ℝ}
    (hh : HeightClass.mk h = weilHeight K Ω (Additive.ofMul (LineBundleClass.mk L))) :
    BddBelow (h '' {x | x.val (IsLocalRing.closedPoint Ω) ∉
      (L.baseIdeal fun s : Γ(L.obj, ⊤) ↦ s).support}) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  -- Finitely many sections `t p` have no common zero off the base locus.
  have hmem (p : X) : p ∉ (L.baseIdeal fun s : Γ(L.obj, ⊤) ↦ s).support ↔
      ∃ s : Γ(L.obj, ⊤), p ∈ L.obj.nonvanishingLocus s := by
    rw [← TopologicalSpace.Closeds.mem_compl, L.compl_support_baseIdeal,
      TopologicalSpace.Opens.mem_iSup]
  choose! t ht using fun p ↦ (hmem p).mp
  obtain ⟨T, -, hT⟩ := (TopologicalSpace.NoetherianSpace.isCompact
    {p : X | p ∉ (L.baseIdeal fun s : Γ(L.obj, ⊤) ↦ s).support}).exists_finset_subset_iSup_opens ht
  obtain ⟨C, hC⟩ := L.exists_sectionsHeight_le_add_of_mk_eq_weilHeight (fun p : T ↦ t p) hh
  refine ⟨-C, Set.forall_mem_image.mpr fun x hx ↦ ?_⟩
  linarith [hC x (TopologicalSpace.Opens.mem_iSup.mp (hT hx)),
    L.sectionsHeight_nonneg K (fun p : T ↦ t p) x.val]

end TauCeti.AlgebraicGeometry
