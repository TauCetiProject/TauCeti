/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Presentation
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-!
# Global generation of tensor products and tensor powers

The tensor product of two globally generated line bundles is globally generated, and so is every
tensor power `L^{⊗n}` of a globally generated line bundle `L`. These closure properties apply to
`InvertibleSheaf.tensorProduct` and `TauCeti.tensorPow` and support the study of global
generation of ample twists `L^{⊗n} ⊗ K`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.tensorProduct`: `L ⊗ K` is
  globally generated when `L` and `K` are;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.iSup_nonvanishingLocus_tensorProduct_eq_top`: the
  products `s i ⊗ t j` of two families of sections without common zero have no common zero;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.tensorPow`: `L^{⊗n}` is globally
  generated when `L` is.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 7.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

/-- The tensor product of two globally generated line bundles is globally generated. -/
theorem IsGloballyGenerated.tensorProduct {L K : InvertibleSheaf X} (hL : L.IsGloballyGenerated)
    (hK : K.IsGloballyGenerated) : (L.tensorProduct K).IsGloballyGenerated := by
  obtain ⟨σ⟩ := isGloballyGenerated_iff_nonempty_generatingSections.mp hL
  obtain ⟨τ⟩ := isGloballyGenerated_iff_nonempty_generatingSections.mp hK
  -- Read the comparison in the category of sheaves of modules used by `GeneratingSections`.
  let e : (L.obj ⊗ K.obj : SheafOfModules X.ringCatSheaf) ≅ (L.tensorProduct K).obj :=
    (tensorProductObjIso L K).symm
  have : Epi e.hom := @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom e)
  exact isGloballyGenerated_iff_nonempty_generatingSections.mpr
    ⟨(σ.tensor (R := X.sheaf) τ).ofEpi e.hom⟩

/-- If the sections `s i` of `L` have no common zero and the sections `t j` of `M` have none, then
the products `s i ⊗ t j` have none. -/
theorem iSup_nonvanishingLocus_tensorProduct_eq_top {ι κ : Type*}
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

/-- Every tensor power of a globally generated line bundle is globally generated. -/
theorem IsGloballyGenerated.tensorPow {L : InvertibleSheaf X} (hL : L.IsGloballyGenerated)
    (n : ℕ) : (TauCeti.tensorPow L n).IsGloballyGenerated := by
  induction n with
  | zero =>
    exact (isGloballyGenerated_iff_of_iso (trivialObjIsoUnit X)).mp
      (isGloballyGenerated_trivial X)
  | succ n ih =>
    exact (isGloballyGenerated_iff_of_iso (tensorProductObjIso L (TauCeti.tensorPow L n))).mp
      (hL.tensorProduct ih)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
