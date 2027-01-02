/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Derivative
public import TauCeti.RingTheory.Etale.Coordinates.Contact
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.RingTheory.Etale.Coordinates.Hyperplane
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Étale maximal-contact coordinates

This module defines maximal contact and proves containment of the marked cosupport and
preservation by base-compatible smooth pullback.

At an arbitrary point of positive finite order on a smooth scheme in characteristic zero,
an affine neighborhood admits étale coordinates with one coordinate in the iterated
derivative ideal. The convention for the chart is a polynomial ring over a polynomial
ring in the distinguished variable.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997),
  Proposition 4.12 and Remarks 4.13.
* J. Kollár, *Lectures on Resolution of Singularities*, Annals of Math. Studies 166,
  §§3.8–3.9.
-/

public section

open CategoryTheory Opposite Function TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]

/-- On a smooth scheme over a field of characteristic zero, a point of order `n + 1` has
an affine étale coordinate neighborhood with a coordinate in the `n`-fold derivative ideal. -/
theorem exists_etaleCoordinates_mem_iterate_derivativeIdeal (I : X.IdealSheafData) (x : X)
    (n : ℕ) (hx : I.stalkOrder x = (n + 1 : ℕ)) :
    ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ h ∈ ((derivativeIdeal k)^[n] I).ideal U,
      letI := X.algebraOfOver k U.val
      ∃ (d : ℕ) (φ : MvPolynomial (Fin d) (Polynomial k) →ₐ[k] Γ(X, U)),
        φ.toRingHom.Etale ∧ φ (MvPolynomial.C Polynomial.X) = h := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : X.affineOpens := ⟨U, hU⟩
  let : Algebra k Γ(X, U) := X.algebraOfOver k U
  have : Algebra.Smooth k Γ(X, U) := smooth_baseRingToStructurePresheaf_app k hU
  let p := hU.primeIdealOf ⟨x, hxU⟩
  have hp : (I.ideal W).orderAt p = (n + 1 : ℕ) :=
    (I.stalkOrder_eq_orderAt W x hxU).symm.trans hx
  obtain ⟨h, hh, f, hf, d, φ, hφ, hφX⟩ :=
    (I.ideal W).exists_etaleCoordinates_mem_iterate_derivativeIdeal k p n hp
  let V := X.basicOpen f
  let V' : X.affineOpens := X.affineBasicOpen f
  let ρ := X.presheaf.map (homOfLE (X.basicOpen_le f)).op
  let : Algebra k Γ(X, V) := X.algebraOfOver k V
  let : Algebra Γ(X, U) Γ(X, V) := ρ.hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, V) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_restrict k (X.basicOpen_le f)
  have : IsLocalization.Away f Γ(X, V) := hU.isLocalization_basicOpen f
  let e := IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) Γ(X, V)
  have he : x ∈ V'.val := by
    exact (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩ f).mpr hf
  have hh' : ρ h ∈ ((derivativeIdeal k)^[n] I).ideal V' := by
    rw [← ((derivativeIdeal k)^[n] I).map_ideal_basicOpen W f, ideal_iterate_derivativeIdeal]
    exact Ideal.mem_map_of_mem ρ.hom hh
  let ψ := (e.restrictScalars k).toAlgHom.comp φ
  refine ⟨V', he, ρ h, hh', d, ψ, ?_, ?_⟩
  · have hcomp : ψ.toRingHom = e.toRingHom.comp φ.toRingHom := by
      -- Restricting scalars preserves the underlying function of the equivalence.
      have heRing : (e.restrictScalars k).toAlgHom.toRingHom = e.toRingHom :=
        RingHom.ext fun x ↦ by
          change (e.restrictScalars k).toAlgHom x = e.toAlgHom x
          rw [AlgEquiv.toAlgHom_restrictScalars, AlgHom.restrictScalars_apply]
      exact (AlgHom.comp_toRingHom (e.restrictScalars k).toAlgHom φ).trans
        (congrArg (fun g : Localization.Away f →+* Γ(X, V) ↦ g.comp φ.toRingHom) heRing)
    rw [hcomp]
    have he' : e.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
    exact RingHom.Etale.stableUnderComposition _ _ hφ he'
  · exact (congrArg e hφX).trans (e.commutes h)

/-- On an affine open of a smooth scheme over a field of characteristic zero, a section of
the `n`-fold derivative ideal vanishes on the cosupport at mark `n + 1`. -/
theorem cosupport_inter_subset_zeroLocus_of_mem_iterate_derivativeIdeal
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ) {h : Γ(X, U)}
    (hh : h ∈ ((derivativeIdeal k)^[n] I).ideal U) :
    I.cosupport (n + 1) ∩ U.val ⊆ X.zeroLocus ({h} : Set Γ(X, U)) := by
  intro x hx
  have hs : x ∈ (((derivativeIdeal k)^[n] I).support : Set X) :=
    (Set.ext_iff.mp (I.cosupport_succ_eq_support_iterate_derivativeIdeal (K := k) n) x).mp hx.1
  have hz := (mem_support_iff_of_mem hx.2).mp hs
  rw [Scheme.mem_zeroLocus_iff] at hz ⊢
  intro b hb
  rw [Set.mem_singleton_iff.mp hb]
  exact hz h hh

/-- On a smooth scheme over a characteristic-zero field, a point of order n + 1 admits an
affine étale chart with a coordinate in the nth derivative ideal. Its zero scheme is étale
over affine d-space, smooth of relative dimension d, and contains the marked cosupport
on the chart -/
theorem exists_etaleCoordinates_mem_iterate_derivativeIdeal_quotient (I : X.IdealSheafData) (x : X)
    (n : ℕ) (hx : I.stalkOrder x = (n + 1 : ℕ)) :
    ∃ (U : X.affineOpens) (h : Γ(X, U)),
      x ∈ U.val ∧ h ∈ ((derivativeIdeal k)^[n] I).ideal U ∧
      I.cosupport (n + 1) ∩ U.val ⊆ X.zeroLocus ({h} : Set Γ(X, U)) ∧
      letI := X.algebraOfOver k U.val
      ∃ (d : ℕ) (φ : MvPolynomial (Fin d) (Polynomial k) →ₐ[k] Γ(X, U)),
        φ.toRingHom.Etale ∧ φ (MvPolynomial.C Polynomial.X) = h ∧
        ∃ ψ : MvPolynomial (Fin d) k →ₐ[k] Γ(X, U) ⧸ Ideal.span {h},
          ψ.toRingHom.Etale ∧
            SmoothOfRelativeDimension d
              (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X, U) ⧸ Ideal.span {h})))) := by
  obtain ⟨U, hxU, h, hh, d, φ, hφ, hφX⟩ :=
    I.exists_etaleCoordinates_mem_iterate_derivativeIdeal k x n hx
  subst h
  let : Algebra k Γ(X, U) := X.algebraOfOver k U.val
  obtain ⟨ψ, hψ, _⟩ := hφ.exists_etale_quotient_span_C_X
  refine ⟨U, _, hxU, hh, I.cosupport_inter_subset_zeroLocus_of_mem_iterate_derivativeIdeal
    k U n hh, d, φ, hφ, rfl, ψ, hψ, ?_⟩
  let Q := Γ(X, U) ⧸ Ideal.span {φ (MvPolynomial.C Polynomial.X)}
  let f := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin d) k)))
  have : Etale f := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hψ
  have : Algebra.IsStandardSmoothOfRelativeDimension d k (MvPolynomial (Fin d) k) :=
    inferInstance
  have : SmoothOfRelativeDimension d g :=
    smoothOfRelativeDimension_SpecMap_algebraMap d k (MvPolynomial (Fin d) k)
  have heq : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k Q)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ψ.commutes))
  have hfg : SmoothOfRelativeDimension (0 + d) (f ≫ g) := inferInstance
  simpa only [zero_add, heq] using hfg


/-- On a smooth scheme over a field, maximal contact at mark n + 1 means that the divisor
is effective Cartier and smooth over the field, and its ideal lies in the nth derivative
ideal. -/
structure IsMaximalContact (H I : X.IdealSheafData) (n : ℕ) : Prop where
  isEffectiveCartier : H.IsEffectiveCartier
  smooth_subschemeι_comp : Smooth (H.subschemeι ≫ X ↘ Spec (.of k))
  le_iterate_derivativeIdeal : H ≤ (derivativeIdeal k)^[n] I

omit [CharZero k] [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] in
/-- Equal smooth structure maps to the ground field give the same maximal-contact predicate -/
theorem isMaximalContact_iff_of_structureMap_eq {f g : X ⟶ Spec (.of k)} (h : f = g)
    (hf : Smooth f) (hg : Smooth g) (H I : X.IdealSheafData) (n : ℕ) :
    @IsMaximalContact k _ X ⟨f⟩ hf H I n ↔ @IsMaximalContact k _ X ⟨g⟩ hg H I n := by
  subst g
  rfl

/-- Over a characteristic-zero field, a maximal-contact divisor on a smooth scheme
contains the marked cosupport at mark n + 1. -/
theorem IsMaximalContact.cosupport_subset_support {H I : X.IdealSheafData} {n : ℕ}
    (hH : H.IsMaximalContact k I n) : I.cosupport (n + 1) ⊆ H.support := by
  rw [I.cosupport_succ_eq_support_iterate_derivativeIdeal (K := k) n]
  exact support_antitone hH.le_iterate_derivativeIdeal

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))]

omit [CharZero k] in
/-- Maximal contact on smooth schemes over a field is preserved by pullback along a smooth
morphism that respects the structure maps. -/
theorem IsMaximalContact.comap_of_smooth {H I : X.IdealSheafData} {n : ℕ}
    (hH : H.IsMaximalContact k I n) (g : Y ⟶ X) [g.IsOver (Spec (.of k))] [Smooth g] :
    (H.comap g).IsMaximalContact k (I.comap g) n := by
  let p := subschemeMap (H.comap g) H g (H.le_map_comap g)
  have : Smooth p := MorphismProperty.of_isPullback (H.isPullback_comap_subschemeι g) inferInstance
  have : Smooth (H.subschemeι ≫ (X ↘ Spec (.of k))) := hH.smooth_subschemeι_comp
  have hp : Smooth (p ≫ H.subschemeι ≫ X ↘ Spec (.of k)) := inferInstance
  have hg := (inferInstance : g.IsOver (Spec (.of k))).comp_over
  have hcomp : p ≫ H.subschemeι ≫ X ↘ Spec (.of k) =
      (H.comap g).subschemeι ≫ Y ↘ Spec (.of k) := by
    simp only [p, subschemeMap_subschemeι_assoc, hg]
  rw [hcomp] at hp
  refine ⟨hH.isEffectiveCartier.comap g, hp, ?_⟩
  rw [iterate_derivativeIdeal_comap]
  exact comap_mono g hH.le_iterate_derivativeIdeal

end AlgebraicGeometry.Scheme.IdealSheafData
