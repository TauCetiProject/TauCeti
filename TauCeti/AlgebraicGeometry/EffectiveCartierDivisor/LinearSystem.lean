/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ComponentDegree
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic

/-!
# Dimension of the linear system of an effective Cartier divisor

Use the sequence of the ideal sheaf tensored with the divisor bundle. For a connected
reduced divisor with nonpositive normal degrees we compute the dimension from the
class of the normal bundle. This includes anticanonical cycles of self-intersection zero
whose components have zero intersection with the cycle.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u v

open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The ideal of a Cartier divisor cancels its associated line bundle. -/
theorem nonempty_tensor_sheaf_iso_unit (I : X.IdealSheafData)
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) :
    Nonempty (L.obj ⊗ I.sheaf ≅ 𝟙_ X.Modules) := by
  rw [LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff] at hL
  obtain ⟨e⟩ := hL
  let i : I.sheaf ≅ L.obj.dual :=
    (eqToIso hI.toInvertibleSheaf_obj).symm ≪≫ e ≪≫ eqToIso L.dual_obj
  let t : L.obj ⊗ I.sheaf ≅ 𝟙_ X.Modules := whiskerLeftIso L.obj i ≪≫ L.evaluationDualIsoSheaf
  exact ⟨t⟩

/-- When first cohomology of the structure sheaf vanishes, the dimension of sections of
the divisor bundle is the sum of those of the structure sheaf and the normal bundle. -/
theorem finrank_cohomology_zero_eq_add_of_isEffectiveCartier (I : X.IdealSheafData)
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [FiniteDimensional k (Cohomology L.obj 0)]
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1)) :
    Module.finrank k (Cohomology L.obj 0) = Module.finrank k (Cohomology (𝟙_ X.Modules) 0) +
      Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj L.obj) 0) := by
  obtain ⟨t⟩ := nonempty_tensor_sheaf_iso_unit I L hI hL
  have ht := (subsingleton_cohomology_congr t 1).mpr hvan
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hh := I.eulerCharBelow_sub_tensor_sheaf_of_subsingleton k E 1
    (fun j hj hj' ↦ by omega) (fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      exact (inferInstance : FiniteDimensional k (Cohomology L.obj 0))) ht
  simp only [eulerCharBelow_succ, eulerCharBelow_zero, pow_zero, one_mul, zero_add] at hh
  rw [← finrank_cohomology_congr k t 0]
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hh
  exact_mod_cast sub_eq_iff_eq_add'.mp hh

open Classical in
/-- For a reduced connected divisor with nonpositive normal degrees, the normal bundle
contributes the dimension of the global functions of the divisor if trivial, and zero
otherwise. The ground field need not be algebraically closed. -/
theorem finrank_cohomology_zero_of_eulerDegree_pullback_nonpos (I : X.IdealSheafData)
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [FiniteDimensional k (Cohomology L.obj 0)]
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    [PreconnectedSpace I.subscheme] [IsReduced I.subscheme]
    {ι : Type v} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ I.subscheme)
    [∀ i, (Y i).Over (Spec (.of k))] [∀ i, IsIntegral (Y i)]
    [∀ i, IsProper (Y i ↘ Spec (.of k))] [∀ i, RelativeDimensionLE 1 (Y i ↘ Spec (.of k))]
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : I.subscheme, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((InvertibleSheaf.pullback (f i)).obj
      ((InvertibleSheaf.pullback I.subschemeι).obj L)).eulerDegree k ≤ 0) :
    Module.finrank k (Cohomology L.obj 0) = Module.finrank k (Cohomology (𝟙_ X.Modules) 0) +
      if LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj L) = 1 then
        Module.finrank k (Cohomology (𝟙_ I.subscheme.Modules) 0) else 0 := by
  let N := (InvertibleSheaf.pullback I.subschemeι).obj L
  rw [finrank_cohomology_zero_eq_add_of_isEffectiveCartier k I L hI hL hvan]
  congr 1
  -- The underlying module of the invertible pullback is the module pullback.
  change Module.finrank k (Cohomology N.obj 0) = _
  split
  · next h =>
      obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp h
      exact finrank_cohomology_congr k e 0
  · next h =>
      have := N.subsingleton_of_eulerDegree_pullback_nonpos_of_ne_one f k hc hl hcover hd h
      rw [finrank_cohomology_zero_eq_finrank_globalSections]
      exact Module.finrank_zero_of_subsingleton


end TauCeti.AlgebraicGeometry.InvertibleSheaf
