/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Line bundles as differences of globally generated ones

On a scheme projective over a commutative ring, every line bundle class is a quotient of two
globally generated classes
(`TauCeti.AlgebraicGeometry.LineBundleClass.exists_isGloballyGenerated_eq_div`): for an ample `A`
and large `n`, both `L ⊗ A ^ n` and `A ^ n` are globally generated. So a homomorphism from the
group of line bundle classes is determined by its values on globally generated ones
(`TauCeti.AlgebraicGeometry.LineBundleClass.addMonoidHom_ext_of_isGloballyGenerated`).

On a quasi-compact scheme a globally generated line bundle has finitely many global sections without
common zero, and the products of two such families have no common zero.

## References

* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

/-- A globally generated line bundle on a quasi-compact scheme has finitely many global sections
without common zero. -/
theorem InvertibleSheaf.IsGloballyGenerated.exists_finite_iSup_nonvanishingLocus_eq_top
    {X : Scheme.{u}} [CompactSpace X] {L : InvertibleSheaf X} (hL : L.IsGloballyGenerated) :
    ∃ (n : ℕ) (s : Fin n → Γ(L.obj, ⊤)), ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤ := by
  choose t ht using InvertibleSheaf.isGloballyGenerated_iff.mp hL
  obtain ⟨T, hT⟩ := L.obj.exists_finset_iSup_nonvanishingLocus_eq_top t ht
  refine ⟨T.card, fun i ↦ t (T.equivFin.symm i), ?_⟩
  exact (T.equivFin.symm.iSup_comp (g := fun x : T ↦ L.obj.nonvanishingLocus (t x))).trans hT

/-- If the sections `s i` of `L` have no common zero and the sections `t j` of `M` have none, then
the products `s i ⊗ t j` have none. -/
theorem InvertibleSheaf.iSup_nonvanishingLocus_tensorProduct_eq_top {X : Scheme.{u}} {ι κ : Type*}
    {L M : InvertibleSheaf X} {s : ι → Γ(L.obj, ⊤)} {t : κ → Γ(M.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (ht : ⨆ j, M.obj.nonvanishingLocus (t j) = ⊤) :
    ⨆ p : ι × κ, (L.tensorProduct M).obj.nonvanishingLocus ((tensorProductObjIso L M).inv.app ⊤
      (Scheme.Modules.tmulRight L.obj (t p.2) (s p.1))) = ⊤ := by
  have h (p : ι × κ) : (L.tensorProduct M).obj.nonvanishingLocus
      ((tensorProductObjIso L M).inv.app ⊤ (Scheme.Modules.tmulRight L.obj (t p.2) (s p.1))) =
        L.obj.nonvanishingLocus (s p.1) ⊓ M.obj.nonvanishingLocus (t p.2) :=
    (Scheme.Modules.nonvanishingLocus_hom_app (tensorProductObjIso L M).symm _).trans
      (Scheme.Modules.nonvanishingLocus_tmulRight _ _)
  simp_rw [h, iSup_prod, ← inf_iSup_eq, ht, inf_top_eq, hs]

/-- **Generated difference presentations.** On a scheme projective over a commutative ring, every
line bundle class is a quotient `b / c` of two globally generated classes. -/
theorem LineBundleClass.exists_isGloballyGenerated_eq_div (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] (a : LineBundleClass X) :
    ∃ b c : LineBundleClass X, b.IsGloballyGenerated ∧ c.IsGloballyGenerated ∧ a = b / c := by
  obtain ⟨A, hA⟩ := Scheme.IsProjectiveOver.exists_isAmple R X
  obtain ⟨n, h₁, h₂⟩ := ((hA.eventually_isGloballyGenerated_mul_pow a).and
    (hA.eventually_isGloballyGenerated_mul_pow 1)).exists
  exact ⟨_, _, h₁, h₂, by rw [one_mul, mul_div_cancel_right]⟩

/-- Two homomorphisms from the group of line bundle classes on a projective scheme that agree on
globally generated line bundles are equal. -/
theorem LineBundleClass.addMonoidHom_ext_of_isGloballyGenerated (R : Type u)
    [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] {G : Type*}
    [AddCommGroup G]
    {φ ψ : Additive (LineBundleClass X) →+ G}
    (h : ∀ a : LineBundleClass X, a.IsGloballyGenerated →
      φ (Additive.ofMul a) = ψ (Additive.ofMul a)) : φ = ψ := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨b, c, hb, hc, h'⟩ := LineBundleClass.exists_isGloballyGenerated_eq_div R a.toMul
  rw [← ofMul_toMul a, h', ofMul_div, map_sub, map_sub, h b hb, h c hc]

end TauCeti.AlgebraicGeometry
