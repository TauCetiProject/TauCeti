/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-!
# Projective sections and effective Cartier divisors

On an integral scheme over a field, suppose every global regular function comes from the
ground field. The effective Cartier divisors in a prescribed line-bundle class then
correspond to projective global sections. No properness assumption is needed.
-/

public section

open AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X]
  (L : InvertibleSheaf X)

/-- A nonzero section has the same zero ideal as another section exactly when it is a
ground-field multiple of that section. -/
theorem zeroIdealSheaf_eq_iff_exists_smul
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    L.zeroIdealSheaf s = L.zeroIdealSheaf t ↔ ∃ c : k, c • t = s := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨u, hu⟩ := L.zeroIdealSheaf_eq_zeroIdealSheaf_iff.mp h
    obtain ⟨c, hc⟩ := hk (u : Γ(X, ⊤))
    exact ⟨c, by rw [Scheme.Modules.base_smul_globalSections, hc, hu]⟩
  · rintro ⟨c, hc⟩
    have h : c ≠ 0 := fun h ↦ hs (hc.symm.trans (h ▸ zero_smul k t))
    rw [← hc]
    exact L.zeroIdealSheaf_base_smul (isUnit_iff_ne_zero.mpr h) t

/-- Two nonzero sections cut out the same divisor exactly when they span the same line,
provided that every global function is constant. -/
theorem zeroIdealSheaf_eq_iff_projectivization_mk_eq
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0) :
    L.zeroIdealSheaf s = L.zeroIdealSheaf t ↔
      Projectivization.mk k s hs = Projectivization.mk k t ht :=
  (L.zeroIdealSheaf_eq_iff_exists_smul k hk hs).trans
    (Projectivization.mk_eq_mk_iff' k s t hs ht).symm

omit [IsIntegral X] in
/-- Choosing a representative of a section's projective class preserves its zero ideal. -/
@[simp]
theorem zeroIdealSheaf_rep_mk (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    L.zeroIdealSheaf (Projectivization.mk k s hs).rep = L.zeroIdealSheaf s := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k s hs
  rw [← hc, Units.smul_def]
  exact L.zeroIdealSheaf_base_smul c.isUnit s

private noncomputable def zeroIdealSheafOfProjectiveSection (p : ℙ k Γ(L.obj, ⊤)) :
    {I : X.IdealSheafData // ∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹} :=
  ⟨L.zeroIdealSheaf p.rep,
    L.isEffectiveCartier_zeroIdealSheaf p.rep_ne_zero,
    L.mk_toInvertibleSheaf_zeroIdealSheaf p.rep_ne_zero⟩

private theorem zeroIdealSheafOfProjectiveSection_val (p : ℙ k Γ(L.obj, ⊤)) :
    (zeroIdealSheafOfProjectiveSection k L p).val = L.zeroIdealSheaf p.rep := rfl

private theorem bijective_zeroIdealSheafOfProjectiveSection
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) :
    Function.Bijective (zeroIdealSheafOfProjectiveSection k L) := by
  constructor
  · intro p q h
    rw [← p.mk_rep, ← q.mk_rep]
    exact (L.zeroIdealSheaf_eq_iff_projectivization_mk_eq k hk p.rep_ne_zero q.rep_ne_zero).mp
      (congrArg Subtype.val h)
  · rintro ⟨I, hI⟩
    obtain ⟨s, hs, hzero⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff I).mpr hI
    refine ⟨Projectivization.mk k s hs, Subtype.ext ?_⟩
    rw [zeroIdealSheafOfProjectiveSection_val k L, L.zeroIdealSheaf_rep_mk k, hzero]

/-- The projectivization of the global sections of a line bundle is the effective Cartier
divisors whose ideal has the inverse line-bundle class. The map takes the zero ideal sheaf. -/
noncomputable def projectiveSectionsEquivEffectiveCartier
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) :
    ℙ k Γ(L.obj, ⊤) ≃
      {I : X.IdealSheafData // ∃ hI : I.IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹} :=
  Equiv.ofBijective (zeroIdealSheafOfProjectiveSection k L)
    (bijective_zeroIdealSheafOfProjectiveSection k L hk)

/-- The divisor associated to a projective section is the zero ideal of its representative. -/
@[simp]
theorem projectiveSectionsEquivEffectiveCartier_apply
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) (p : ℙ k Γ(L.obj, ⊤)) :
    (L.projectiveSectionsEquivEffectiveCartier k hk p).val = L.zeroIdealSheaf p.rep := by
  rw [projectiveSectionsEquivEffectiveCartier, Equiv.ofBijective_apply,
    zeroIdealSheafOfProjectiveSection_val]

/-- The inverse equivalence selects a projective section whose zero ideal is the given divisor. -/
@[simp]
theorem zeroIdealSheaf_rep_projectiveSectionsEquivEffectiveCartier_symm_apply
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (I : {I : X.IdealSheafData // ∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹}) :
    L.zeroIdealSheaf ((L.projectiveSectionsEquivEffectiveCartier k hk).symm I).rep = I.val := by
  simpa only [Equiv.apply_symm_apply] using
    (L.projectiveSectionsEquivEffectiveCartier_apply k hk
      ((L.projectiveSectionsEquivEffectiveCartier k hk).symm I)).symm

/-- The inverse gives the class of a section exactly when the section cuts out the divisor. -/
theorem projectiveSectionsEquivEffectiveCartier_symm_apply_eq_mk_iff
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (I : {I : X.IdealSheafData // ∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹})
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    (L.projectiveSectionsEquivEffectiveCartier k hk).symm I = Projectivization.mk k s hs ↔
      L.zeroIdealSheaf s = I.val := by
  rw [Equiv.symm_apply_eq, ← Subtype.val_inj,
    L.projectiveSectionsEquivEffectiveCartier_apply k hk, zeroIdealSheaf_rep_mk, eq_comm]

/-- The inverse on the zero ideal of a nonzero section returns the section's line. -/
@[simp]
theorem projectiveSectionsEquivEffectiveCartier_symm_apply_zeroIdealSheaf
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0)
    (hI : ∃ hI : (L.zeroIdealSheaf s).IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) :
    (L.projectiveSectionsEquivEffectiveCartier k hk).symm ⟨L.zeroIdealSheaf s, hI⟩ =
      Projectivization.mk k s hs :=
  (L.projectiveSectionsEquivEffectiveCartier_symm_apply_eq_mk_iff k hk _ s hs).mpr rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
