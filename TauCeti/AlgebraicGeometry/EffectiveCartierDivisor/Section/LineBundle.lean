/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Sum
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# The line bundle of a multiple of a section of a smooth curve

Let `π : X ⟶ S` be a separated smooth morphism of relative dimension one and `s` a section of `π`.
Its image is a relative effective Cartier divisor (`Scheme.Hom.ker s`), and so is every multiple
`n s`, cut out by the power `(ker s)ⁿ`. The line bundle `𝒪(n s)` is the dual of the invertible
ideal sheaf of `n s` (`TauCeti.AlgebraicGeometry.sectionDivisorLineBundle`); for the zero section
of an elliptic curve it is the pole sheaf `𝒪(n[0])`. Its class in the Picard group is the `n`-th
power of the class of `𝒪(s)` (`TauCeti.AlgebraicGeometry.mk_sectionDivisorLineBundle`).

The line bundle commutes with base change: if `X' = X ×_S S'` and `s'` is the base change of `s`,
then the pullback of `𝒪(n s)` to `X'` is `𝒪(n s')`
(`TauCeti.AlgebraicGeometry.pullbackSectionDivisorLineBundleIso`).

On every nonempty base change `Y = X ×_S T`, the pullback of `𝒪(s)` has a nonzero global section
whose zero scheme is the pullback of the image of `s`, the canonical section of the divisor
(`exists_ne_zero_and_zeroIdealSheaf_pullback_sectionDivisorLineBundle_eq_comap_ker`).
On every proper fibre over a field `k`, the pullback of `𝒪(n s)` has degree `n`
(`TauCeti.AlgebraicGeometry.eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback`): the
divisor `n s` is finite of rank `n` over the base, and degree is computed by Euler
characteristics. Over an affine base, `eulerDegree_residueFiber_sectionDivisorLineBundle`
gives this formula for the residue fibre at every prime. Neither statement requires genus one.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1–2.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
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

/-- The line bundle `𝒪(n s)` is isomorphic to the nth tensor power of `𝒪(s)`. -/
theorem nonempty_iso_sectionDivisorLineBundle_tensorPow :
    Nonempty ((sectionDivisorLineBundle hs n).obj ≅
      TauCeti.tensorPow (C := X.Modules) (sectionDivisorLineBundle hs 1).obj n) :=
  LineBundleClass.mk_eq_mk_iff.mp ((mk_sectionDivisorLineBundle hs n).trans
    (LineBundleClass.mk_objTensorPow (sectionDivisorLineBundle hs 1) n).symm)

section BaseChange

variable {S' X' : Scheme.{u}} {π' : X' ⟶ S'} {g : X' ⟶ X} {t : S' ⟶ S} {s' : S' ⟶ X'}

/-- The ideal sheaf of the multiple `n s` of a section that is a closed immersion pulls back to the
ideal sheaf of the multiple `n s'` of the base change `s'` of the section. Every section of a
separated morphism is a closed immersion
(`AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id`). -/
theorem comap_ker_pow_of_isPullback {π : X ⟶ S} {s : S ⟶ X} [IsClosedImmersion s]
    (hs : s ≫ π = 𝟙 _) (n : ℕ) (H : IsPullback g π' π t) (hs' : s' ≫ π' = 𝟙 _)
    (hg : s' ≫ g = t ≫ s) :
    (s.ker ^ n).comap g = s'.ker ^ n := by
  rw [Scheme.IdealSheafData.comap_pow, H.ker_eq_comap_of_comp_eq_id hs hs' hg]

variable [IsSeparated π'] [SmoothOfRelativeDimension 1 π']

/-- **The line bundle `𝒪(n s)` commutes with base change.** Let `X' = X ×_S S'` with projection
`g : X' ⟶ X`, and let `s'` be the base change of the section `s`. Then `g^* 𝒪(n s) ≅ 𝒪(n s')`: it is
the dual of the identification of the pulled-back ideal sheaf `(ker s)ⁿ` with `(ker s')ⁿ`. -/
noncomputable def pullbackSectionDivisorLineBundleIso (H : IsPullback g π' π t)
    (hs' : s' ≫ π' = 𝟙 _) (hg : s' ≫ g = t ≫ s) :
    (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs n) ≅
      sectionDivisorLineBundle hs' n :=
  have := s.isClosedImmersion_of_comp_eq_id hs
  have hI := comap_ker_pow_of_isPullback hs n H hs' hg
  have hD := (isRelativeEffectiveCartier_pow
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs)
      n).isEffectiveCartier
  have hD' := (isRelativeEffectiveCartier_pow
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s' hs')
      n).isEffectiveCartier
  eqToIso (congrArg (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle_eq_dual hs n hD)) ≪≫
    InvertibleSheaf.pullbackDualIso g hD.toInvertibleSheaf ≪≫
    InvertibleSheaf.dualCongr (hD.pullbackToInvertibleSheafIso (hI ▸ hD') ≪≫
      eqToIso (by simp only [hI])) ≪≫
    eqToIso (sectionDivisorLineBundle_eq_dual hs' n hD').symm

/-- The base-change isomorphism of `𝒪(n s)` is the comparison of pullback with duals, followed by
the dual of the comparison `g^* (ker s)ⁿ ≅ (ker s')ⁿ` of invertible ideal sheaves, whichever proofs
of invertibility are used. -/
theorem pullbackSectionDivisorLineBundleIso_def (H : IsPullback g π' π t)
    (hs' : s' ≫ π' = 𝟙 _) (hg : s' ≫ g = t ≫ s) (hD : (s.ker ^ n).IsEffectiveCartier)
    (hD' : ((s.ker ^ n).comap g).IsEffectiveCartier) (hD'' : (s'.ker ^ n).IsEffectiveCartier) :
    pullbackSectionDivisorLineBundleIso hs n H hs' hg =
      eqToIso (congrArg (InvertibleSheaf.pullback g).obj
        (sectionDivisorLineBundle_eq_dual hs n hD)) ≪≫
      InvertibleSheaf.pullbackDualIso g hD.toInvertibleSheaf ≪≫
      InvertibleSheaf.dualCongr (hD.pullbackToInvertibleSheafIso hD' ≪≫
        eqToIso (by
          have := s.isClosedImmersion_of_comp_eq_id hs
          simp only [comap_ker_pow_of_isPullback hs n H hs' hg])) ≪≫
      eqToIso (sectionDivisorLineBundle_eq_dual hs' n hD'').symm :=
  (rfl)

end BaseChange

/-- **The canonical section of `𝒪(s)`.** On a nonempty base change `Y` of a separated smooth curve,
the pullback of `𝒪(s)` has a nonzero global section whose zero scheme is the pullback of the image
of `s`: its zero ideal sheaf is the pullback of the ideal sheaf of `s`. In particular it vanishes
exactly on the preimage of the image of `s`. -/
theorem exists_ne_zero_and_zeroIdealSheaf_pullback_sectionDivisorLineBundle_eq_comap_ker
    {Y T : Scheme.{u}} [Nonempty Y] {g : Y ⟶ X} {f : Y ⟶ T} {t : T ⟶ S}
    (H : IsPullback g f π t) :
    ∃ z : Γ(((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)).obj, ⊤), z ≠ 0 ∧
      ((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)).zeroIdealSheaf z =
        s.ker.comap g ∧
      ((InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1)).obj.nonvanishingLocus z =
        g ⁻¹ᵁ s.ker.support.compl := by
  have hD := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs
  have hD' := (hD.comap_of_isPullback H).isEffectiveCartier
  set L := (InvertibleSheaf.pullback g).obj (sectionDivisorLineBundle hs 1) with hLdef
  have hL : LineBundleClass.mk hD'.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
    rw [hLdef, ← LineBundleClass.pullback_mk, mk_sectionDivisorLineBundle_eq_inv_pow, pow_one,
      LineBundleClass.pullback_inv, inv_inv,
      hD.isEffectiveCartier.pullback_mk_toInvertibleSheaf hD']
  obtain ⟨z, hz⟩ := L.exists_zeroIdealSheaf_eq hD' hL
  have hlocus : L.obj.nonvanishingLocus z = g ⁻¹ᵁ s.ker.support.compl := by
    ext x
    rw [SetLike.mem_coe, ← L.notMem_support_zeroIdealSheaf_iff, hz, s.ker.support_comap]
    simp [← SetLike.mem_coe]
  refine ⟨z, fun h ↦ ?_, hz, hlocus⟩
  -- The complement of the divisor is dense, so it is not empty.
  obtain ⟨p, hp⟩ := hD'.dense_support_compl.nonempty
  rw [← hz] at hp
  have hp' := (L.notMem_support_zeroIdealSheaf_iff z p).mp hp
  rw [h, nonvanishingLocus_zero] at hp'
  exact hp'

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
  have hrank : (D.subschemeι ≫ π).finrank (t default) = n := by
    rw [← hprod]
    simpa only [Fintype.card_fin] using finrank_prod_ker (x := fun _ : Fin n ↦ s) (fun _ ↦ hs)
      (t default)
  rw [sectionDivisorLineBundle_eq_dual hs n hD.isEffectiveCartier, ← LineBundleClass.eulerDegree_mk,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    hD.isEffectiveCartier.pullback_mk_toInvertibleSheaf hD'.isEffectiveCartier,
    hD'.isEffectiveCartier.eulerDegree_inv_mk_toInvertibleSheaf k _ default,
    D.finrank_comap_of_isPullback π g _ t H]
  exact_mod_cast hrank

/-- On the residue fibre at any prime of the affine base of a smooth proper curve,
the line bundle of the multiple `n s` of a section has degree `n`. -/
@[simp]
theorem eulerDegree_residueFiber_sectionDivisorLineBundle
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]
    {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _) (n : ℕ) (p : PrimeSpectrum R) :
    ((sectionDivisorLineBundle hs n).residueFiber p).eulerDegree p.asIdeal.ResidueField = n := by
  let K := p.asIdeal.ResidueField
  let Y := pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.algebraMap R K) := IsPullback.of_hasPullback _ _
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  rw [InvertibleSheaf.residueFiber_def]
  exact eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs n K H

/-- On every proper field-valued fibre, the nth tensor power of `𝒪(s)` has degree `n`. -/
theorem eulerDegree_pullback_objTensorPow_sectionDivisorLineBundle_of_isPullback
    (k : Type u) [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    {g : Y ⟶ X} {t : Spec (.of k) ⟶ S} (H : IsPullback g (Y ↘ Spec (.of k)) π t) :
    ((InvertibleSheaf.pullback g).obj
      ((sectionDivisorLineBundle hs 1).objTensorPow n)).eulerDegree k = n := by
  obtain ⟨e⟩ := nonempty_iso_sectionDivisorLineBundle_tensorPow hs n
  have he := eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs n k H
  exact (InvertibleSheaf.eulerDegree_congr k ((Scheme.Modules.pullback g).mapIso e)).symm.trans he

end TauCeti.AlgebraicGeometry
