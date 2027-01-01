/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Homology commutes with localization

Let `A` be a commutative ring and `U` a submonoid of `A`. A chain map `φ : X ⟶ Y` of complexes of
`A`-modules which is a localization at `U` in every degree (each `φ.f i` is `IsLocalizedModule U`)
induces a localization at `U` on homology in every degree
(`HomologicalComplex.isLocalizedModule_homologyMap`). This is the exactness of localization, written
on cycles and boundaries: a cycle of `Y` is, up to an element of `U`, the image of a cycle of `X`,
and a cycle of `X` whose image is a boundary of `Y` becomes a boundary after multiplication by an
element of `U`. The same statement for the homology of a single square-zero endomorphism is
`LinearMap.isLocalizedModule_homologyMap`.
-/

public section

open CategoryTheory

namespace HomologicalComplex

variable {A : Type*} [CommRing A] (U : Submonoid A) {ι : Type*} {c : ComplexShape ι}
  {X Y : HomologicalComplex (ModuleCat A) c}

/-- If multiplication by `s` is bijective on every term of a complex of modules, then it is
bijective on its homology. -/
private lemma bijective_smul_homology (s : A) (hs : ∀ i, Function.Bijective fun y : Y.X i ↦ s • y)
    (n : ι) : Function.Bijective fun a : Y.homology n ↦ s • a := by
  have hsmul (z : Y.cycles n) : Y.iCycles n (s • z) = s • Y.iCycles n z := map_smul _ _ _
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · dsimp only at hab
    rw [← sub_eq_zero]
    obtain ⟨z, hz⟩ := Y.moduleCat_homologyπ_surjective n (a - b)
    have hz' : Y.homologyπ n (s • z) = 0 := by
      rw [map_smul, hz, smul_sub, hab, sub_self]
    obtain ⟨w, hw⟩ := (Y.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl _).1 hz'
    obtain ⟨w', rfl⟩ := (hs (c.prev n)).2 w
    rw [← hz, Y.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl]
    refine ⟨w', (hs n).1 ?_⟩
    simpa [hsmul] using hw
  · obtain ⟨z, rfl⟩ := Y.moduleCat_homologyπ_surjective n a
    obtain ⟨y, hy⟩ := (hs n).2 (Y.iCycles n z)
    have hdy : Y.d n (c.next n) y = 0 := (hs (c.next n)).1 (by
      dsimp only at hy ⊢
      rw [← map_smul, hy, Y.moduleCat_d_iCycles_apply, smul_zero])
    refine ⟨Y.homologyπ n (Y.moduleCatCyclesMk y _ rfl hdy), ?_⟩
    simp only [← map_smul]
    congr 1
    apply Y.moduleCat_iCycles_injective n
    rw [hsmul, iCycles_moduleCatCyclesMk]
    exact hy

/-- **Homology commutes with localization.** A chain map of complexes of modules which is a
localization at `U` in every degree is a localization at `U` on homology in every degree. -/
theorem isLocalizedModule_homologyMap (φ : X ⟶ Y) (hφ : ∀ i, IsLocalizedModule U (φ.f i).hom)
    (n : ι) : IsLocalizedModule U (homologyMap φ n).hom := by
  refine ⟨fun s ↦ (Module.End.isUnit_iff _).2 (bijective_smul_homology (s : A)
      (fun i ↦ (Module.End.isUnit_iff _).1 ((hφ i).map_units s)) n), fun a ↦ ?_,
    fun {a b} hab ↦ ?_⟩
  · -- A homology class of `Y` is, up to an element of `U`, the image of a class of `X`.
    obtain ⟨z, rfl⟩ := Y.moduleCat_homologyπ_surjective n a
    obtain ⟨⟨x, s⟩, hx⟩ := (hφ n).surj (Y.iCycles n z)
    simp only [Submonoid.smul_def] at hx
    obtain ⟨t, ht⟩ := (hφ (c.next n)).exists_of_eq (x₁ := X.d n (c.next n) x) (x₂ := 0) (by
      rw [← Hom.comm_apply, ← hx, map_smul, Y.moduleCat_d_iCycles_apply, smul_zero, map_zero])
    rw [smul_zero, Submonoid.smul_def] at ht
    have hdx : X.d n (c.next n) ((t : A) • x) = 0 := by rw [map_smul, ht]
    refine ⟨⟨X.homologyπ n (X.moduleCatCyclesMk ((t : A) • x) _ rfl hdx), t * s⟩, ?_⟩
    dsimp only
    rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply, Submonoid.smul_def,
      ← map_smul]
    congr 1
    apply Y.moduleCat_iCycles_injective n
    rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, map_smul, map_smul,
      Submonoid.coe_mul, mul_smul, hx]
  · -- A class of `X` with vanishing image is killed by an element of `U`.
    suffices h : ∀ a : X.homology n, homologyMap φ n a = 0 → ∃ u : U, (u : A) • a = 0 by
      obtain ⟨u, hu⟩ := h (a - b) (by rw [map_sub, hab, sub_self])
      exact ⟨u, by rwa [smul_sub, sub_eq_zero, ← Submonoid.smul_def, ← Submonoid.smul_def] at hu⟩
    intro a ha
    obtain ⟨z, rfl⟩ := X.moduleCat_homologyπ_surjective n a
    rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply,
      Y.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl, moduleCat_iCycles_cyclesMap_apply] at ha
    obtain ⟨w, hw⟩ := ha
    obtain ⟨⟨w', s⟩, hw'⟩ := (hφ (c.prev n)).surj w
    simp only [Submonoid.smul_def] at hw'
    obtain ⟨t, ht⟩ := (hφ n).exists_of_eq (x₁ := X.d (c.prev n) n w')
      (x₂ := (s : A) • X.iCycles n z) (by
        rw [← Hom.comm_apply, ← hw', map_smul, hw, map_smul])
    simp only [Submonoid.smul_def] at ht
    refine ⟨t * s, ?_⟩
    rw [← map_smul, X.moduleCat_homologyπ_eq_zero_iff_exists_d_eq rfl]
    refine ⟨(t : A) • w', ?_⟩
    rw [map_smul, ht, map_smul, Submonoid.coe_mul, mul_smul]

end HomologicalComplex
