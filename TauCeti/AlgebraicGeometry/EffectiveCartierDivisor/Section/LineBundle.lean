/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.CanonicalSection
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Sum
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity

/-!
# The line bundle of a multiple of a section of a smooth curve

Let `π : X ⟶ S` be a separated smooth morphism of relative dimension one and `s` a section of `π`.
Its image is a relative effective Cartier divisor (`Scheme.Hom.ker s`), and so is every multiple
`n s`, cut out by the power `(ker s)ⁿ`. The line bundle `𝒪(n s)` is the dual of the invertible
ideal sheaf of `n s` (`TauCeti.AlgebraicGeometry.sectionDivisorLineBundle`); for the zero section
of an elliptic curve it is the pole sheaf `𝒪(n[0])`. Its class in the Picard group is the `n`-th
power of the class of `𝒪(s)` (`TauCeti.AlgebraicGeometry.mk_sectionDivisorLineBundle`).

On every base change `Y = X ×_S T` with `Y` integral, the pullback of `𝒪(s)` has a nonzero
global section vanishing exactly on the pullback of the image of `s`, the canonical section of
the divisor
(`TauCeti.AlgebraicGeometry.exists_section_nonvanishingLocus_pullback_sectionDivisorLineBundle`).
On every proper fibre over a field `k`, the pullback of `𝒪(n s)` has degree `n`
(`TauCeti.AlgebraicGeometry.eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback`): the
divisor `n s` is finite of rank `n` over the base, and degree is computed by Euler
characteristics. Nothing here assumes that the curve has genus one.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1–2.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} {π : X ⟶ S} [IsSeparated π] [SmoothOfRelativeDimension 1 π]
  {s : S ⟶ X} (hs : s ≫ π = 𝟙 _) (n : ℕ)

/-- The line bundle `𝒪(n s)` of the multiple `n s` of a section of a separated smooth curve: the
dual of the invertible ideal sheaf `(ker s)ⁿ` of the divisor `n s`. -/
noncomputable def sectionDivisorLineBundle : InvertibleSheaf X :=
  (isRelativeEffectiveCartier_pow
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs)
      n).isEffectiveCartier.toInvertibleSheaf.dual

/-- The line bundle `𝒪(n s)` is the dual of the invertible ideal sheaf `(ker s)ⁿ`, whichever
proof of its invertibility is used. -/
theorem sectionDivisorLineBundle_eq_dual (hD : (s.ker ^ n).IsEffectiveCartier) :
    sectionDivisorLineBundle hs n = hD.toInvertibleSheaf.dual :=
  (rfl)

/-- The class of the line bundle of a multiple of the section is the inverse of the
corresponding power of its ideal class. -/
theorem mk_sectionDivisorLineBundle_eq_inv_pow :
    LineBundleClass.mk (sectionDivisorLineBundle hs n) = (LineBundleClass.mk
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s
        hs).isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ n := by
  have hI :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
  rw [sectionDivisorLineBundle_eq_dual hs n (isEffectiveCartier_pow hI n), ← LineBundleClass.inv_mk,
    LineBundleClass.mk_toInvertibleSheaf_pow hI, inv_pow]

/-- The line bundle of the multiple of a section has class the corresponding power of
the line bundle of the section. -/
theorem mk_sectionDivisorLineBundle :
    LineBundleClass.mk (sectionDivisorLineBundle hs n) =
      (LineBundleClass.mk (sectionDivisorLineBundle hs 1)) ^ n := by
  rw [mk_sectionDivisorLineBundle_eq_inv_pow, mk_sectionDivisorLineBundle_eq_inv_pow, pow_one]

/-- On an integral base change `Y` of a separated smooth curve, the pullback of `𝒪(s)` has a
nonzero global section vanishing exactly on the pullback of the image of `s`. -/
theorem exists_section_nonvanishingLocus_pullback_sectionDivisorLineBundle
    {Y T : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ X} {f : Y ⟶ T} {t : T ⟶ S}
    (H : IsPullback g f π t) :
    ∃ z : Γ(((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)).obj, ⊤), z ≠ 0 ∧
      ((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)).obj.nonvanishingLocus z =
        g ⁻¹ᵁ s.ker.support.compl := by
  have hD := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs
  have hD' := hD.comap_of_isPullback H
  set L := (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1) with hLdef
  have hL : LineBundleClass.mk L =
      (LineBundleClass.mk hD'.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
    rw [hLdef, ← LineBundleClass.pullback_mk, mk_sectionDivisorLineBundle_eq_inv_pow, pow_one,
      LineBundleClass.pullback_inv,
      hD.isEffectiveCartier.pullback_mk_toInvertibleSheaf hD'.isEffectiveCartier]
  -- The unit section `1` of the trivial bundle vanishes nowhere.
  let σ := InvertibleSheaf.trivialObjIsoUnit Y
  have hσ : (InvertibleSheaf.trivial Y).obj.nonvanishingLocus (σ.inv.app ⊤ (1 : Γ(Y, ⊤))) = ⊤ :=
    (nonvanishingLocus_hom_app σ.symm _).trans
      ((nonvanishingLocus_unit (1 : Γ(Y, ⊤))).trans (Y.basicOpen_one (U := ⊤)))
  obtain ⟨z, hz⟩ := hD'.isEffectiveCartier.exists_nonvanishingLocus_eq_inf_support_compl
    (L := InvertibleSheaf.trivial Y) (M := L) (n := 1) (by decide)
    (by rw [LineBundleClass.mk_trivial, one_mul, pow_one]; exact hL) (σ.inv.app ⊤ (1 : Γ(Y, ⊤)))
  rw [hσ, top_inf_eq] at hz
  refine ⟨z, fun h ↦ ?_, ?_⟩
  · rw [h, nonvanishingLocus_zero] at hz
    obtain ⟨p, hp⟩ := hD'.isEffectiveCartier.dense_support_compl.nonempty
    rw [← hz] at hp
    simp at hp
  · rw [hz, s.ker.support_comap]
    ext x
    simp

/-- **The degree of `𝒪(n s)` on a fibre.** On each proper fibre `Y` of the curve over a field
`k`, the pullback of `𝒪(n s)` has degree `n`. -/
theorem eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback (k : Type u) [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S} (H : IsPullback g (Y ↘ Spec (.of k)) π t) :
    ((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs n)).eulerDegree k = n := by
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance
  have := Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 0
  have := Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial Y).obj 1
  let D := s.ker ^ n
  have hD : D.IsRelativeEffectiveCartier π := isRelativeEffectiveCartier_pow
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs) n
  have hD' := hD.comap_of_isPullback H
  have := hD'.isFinite
  have : Flat (D.subschemeι ≫ π) := hD.flat
  have := SmoothOfRelativeDimension.smooth 1 π
  have hprod : (∏ _i : Fin n, s.ker) = D := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : IsFinite (D.subschemeι ≫ π) := by
    rw [← hprod]
    exact isFinite_prod_ker (x := fun _ : Fin n ↦ s) (fun _ ↦ hs)
  rw [sectionDivisorLineBundle_eq_dual hs n hD.isEffectiveCartier, ← LineBundleClass.eulerDegree_mk,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    hD.isEffectiveCartier.pullback_mk_toInvertibleSheaf hD'.isEffectiveCartier,
    hD'.isEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf k _ default,
    D.finrank_comap_of_isPullback π g _ t H]
  exact_mod_cast (show (D.subschemeι ≫ π).finrank (t default) = n by
    rw [← hprod]
    simpa only [Fintype.card_fin] using finrank_prod_ker
      (x := fun _ : Fin n ↦ s) (fun _ ↦ hs) (t default))

end TauCeti.AlgebraicGeometry
