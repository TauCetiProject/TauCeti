/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# Projective sections and effective Cartier divisors

On a universally closed geometrically integral scheme over a field, the global functions
are the constants. Consequently the effective Cartier divisors with a prescribed line-bundle
class correspond to the projectivization of the global sections of any representative.
-/

public section

open AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  [UniversallyClosed (X ↘ Spec (.of k))] (L : InvertibleSheaf X)

private theorem zeroIdealSheaf_eq_iff_projectivization_mk_eq
    {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0) :
    L.zeroIdealSheaf s = L.zeroIdealSheaf t ↔
      Projectivization.mk k s hs = Projectivization.mk k t ht := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  rw [L.zeroIdealSheaf_eq_zeroIdealSheaf_iff, Projectivization.mk_eq_mk_iff']
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective
      (u : Γ(X, ⊤))
    exact ⟨c, by rw [Scheme.Modules.base_smul_globalSections, hc, hu]⟩
  · rintro ⟨c, hc⟩
    have h : c ≠ 0 := fun h ↦ hs (hc.symm.trans (h ▸ zero_smul k t))
    let u := Units.map (Scheme.Modules.baseRingToGlobalSections k X).toMonoidHom (Units.mk0 c h)
    refine ⟨u, ?_⟩
    -- The unit of global functions acts through the image of the base-field scalar.
    change Scheme.Modules.baseRingToGlobalSections k X c • t = s
    exact (Scheme.Modules.base_smul_globalSections k X L.obj c t).symm.trans hc

private noncomputable def zeroIdealSheafOfProjectiveSection (p : ℙ k Γ(L.obj, ⊤)) :
    {I : X.IdealSheafData // ∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹} := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  exact ⟨L.zeroIdealSheaf p.rep,
    L.isEffectiveCartier_zeroIdealSheaf p.rep_ne_zero,
    L.mk_toInvertibleSheaf_zeroIdealSheaf p.rep_ne_zero⟩

/-- The projectivization of the global sections of a line bundle is the effective Cartier
divisors whose ideal has the inverse line-bundle class. The map takes the zero ideal sheaf. -/
noncomputable def projectiveSectionsEquivEffectiveCartier :
    ℙ k Γ(L.obj, ⊤) ≃
      {I : X.IdealSheafData // ∃ hI : I.IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹} := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  refine Equiv.ofBijective (zeroIdealSheafOfProjectiveSection k L) ⟨?_, ?_⟩
  · intro p q h
    rw [← p.mk_rep, ← q.mk_rep]
    exact (zeroIdealSheaf_eq_iff_projectivization_mk_eq k L p.rep_ne_zero q.rep_ne_zero).mp
      (congrArg Subtype.val h)
  · rintro ⟨I, hI⟩
    obtain ⟨s, hs, hzero⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff I).mpr hI
    refine ⟨Projectivization.mk k s hs, Subtype.ext ?_⟩
    exact ((zeroIdealSheaf_eq_iff_projectivization_mk_eq k L _ hs).mpr
      (Projectivization.mk_rep _)).trans hzero

/-- The divisor associated to the class of a nonzero section is its actual zero ideal. -/
@[simp]
theorem projectiveSectionsEquivEffectiveCartier_mk (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    (L.projectiveSectionsEquivEffectiveCartier k (Projectivization.mk k s hs)).val =
      L.zeroIdealSheaf s :=
  (zeroIdealSheaf_eq_iff_projectivization_mk_eq k L _ hs).mpr (Projectivization.mk_rep _)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
