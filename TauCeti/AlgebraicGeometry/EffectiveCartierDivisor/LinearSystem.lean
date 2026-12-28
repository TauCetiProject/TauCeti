/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic

/-!
# Dimension of the linear system of an effective Cartier divisor

Let D be an effective Cartier divisor and L = 𝒪_X(D). If h⁰(X, 𝒪_X) < h⁰(X, L),
some section of L restricts nontrivially to D. This holds without any assumption on H¹.

When H¹(X, 𝒪_X) = 0, the normal bundle is trivial if and only if a section cutting out D
extends to a base-point-free pair of sections of L.

For the dimension formulas suppose H¹(X, 𝒪_X) = 0 and H⁰(X, L) is finite-dimensional.
Then h⁰(X, L) = h⁰(X, 𝒪_X) + h⁰(D, N), where N is the normal bundle of D in X.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u v

open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I : X.IdealSheafData}

/-- For an effective Cartier divisor `D` on a scheme with `H¹(X, 𝒪_X) = 0`,
the normal bundle is trivial exactly when a base-point-free pair cuts out `D`
as the zero scheme of its first member. -/
theorem mk_pullback_eq_one_iff_exists_zeroIdealSheaf_eq_and_sup_eq_top
    (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1)) :
    LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1 ↔
      ∃ s z : Γ(L.obj, ⊤), L.zeroIdealSheaf s = I ∧
        L.obj.nonvanishingLocus s ⊔ L.obj.nonvanishingLocus z = ⊤ := by
  obtain ⟨s, hs⟩ := L.exists_zeroIdealSheaf_eq hI hL
  obtain ⟨t⟩ := I.nonempty_tensor_sheaf_iso_unit L hI hL
  have ht := (subsingleton_cohomology_congr t 1).mpr hvan
  have pair (u : Γ(L.obj, ⊤)) (hu : L.zeroIdealSheaf u = I) :
      LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1 ↔
        ∃ z : Γ(L.obj, ⊤), L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤ := by
    rw [← hu]
    apply L.mk_pullback_zeroIdealSheaf_eq_one_iff u
    -- The H¹ hypothesis and the section map both use that
    -- ((toFiniteLocallyFree X).obj L).obj is definitionally L.obj.
    exact (L.zeroIdealSheaf u).surjective_pullbackSectionsLE_of_subsingleton_cohomology_one
      ((toFiniteLocallyFree X).obj L) (by rwa [hu])
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (pair s hs).mp h
    exact ⟨s, z, hs, hz⟩
  · rintro ⟨u, z, hu, hz⟩
    exact (pair u hu).mpr ⟨z, hz⟩

section

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If the dimension of sections increases on twisting by D, some section of L = 𝒪_X(D)
restricts nontrivially to D. No vanishing of H¹ is assumed. -/
theorem exists_pullbackSectionsLE_ne_zero_of_finrank_unit_lt {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (h : Module.finrank k (Cohomology (𝟙_ X.Modules) 0) < Module.finrank k (Cohomology L.obj 0)) :
    ∃ s : Γ(L.obj, ⊤), I.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge s ≠
      0 := by
  obtain ⟨t⟩ := I.nonempty_tensor_sheaf_iso_unit L hI hL
  rw [← (cohomologyBaseLinearEquivOfIso k t 0).finrank_eq] at h
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have he : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  rw [← he] at h ⊢
  exact I.exists_pullbackSectionsLE_ne_zero_of_finrank_lt k E h

end

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Let L = 𝒪_X(D) for an effective Cartier divisor D. If H⁰(X, L) is finite-dimensional and
H¹(X, 𝒪_X) vanishes, h⁰(L) is the sum of h⁰(𝒪_X) and the dimension of the space of
sections of the normal bundle. -/
theorem finrank_cohomology_zero_eq_add_of_isEffectiveCartier {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [FiniteDimensional k (Cohomology L.obj 0)]
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1)) :
    Module.finrank k (Cohomology L.obj 0) = Module.finrank k (Cohomology (𝟙_ X.Modules) 0) +
      Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj L.obj) 0) := by
  obtain ⟨t⟩ := I.nonempty_tensor_sheaf_iso_unit L hI hL
  have ht := (subsingleton_cohomology_congr t 1).mpr hvan
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hE : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  have hh := I.eulerCharBelow_sub_tensor_sheaf_of_subsingleton k E 1
    (fun j hj hj' ↦ by omega) (fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [hE]
      infer_instance) (by rw [hE]; exact ht)
  simp only [eulerCharBelow_succ, eulerCharBelow_zero, pow_zero, one_mul, zero_add] at hh
  rw [← finrank_cohomology_congr k t 0]
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE] at hh
  exact_mod_cast sub_eq_iff_eq_add'.mp hh

/-- Suppose H¹(X, 𝒪_X) vanishes and H⁰(X, L) is finite-dimensional for L = 𝒪_X(D).
If the normal bundle of D is trivial, then h⁰(X, L) = h⁰(X, 𝒪_X) + h⁰(D, 𝒪_D). -/
theorem finrank_cohomology_zero_eq_add_of_isEffectiveCartier_of_mk_eq_one
    {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [FiniteDimensional k (Cohomology L.obj 0)]
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    (h : LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj L) = 1) :
    Module.finrank k (Cohomology L.obj 0) = Module.finrank k (Cohomology (𝟙_ X.Modules) 0) +
      Module.finrank k (Cohomology (𝟙_ I.subscheme.Modules) 0) := by
  rw [finrank_cohomology_zero_eq_add_of_isEffectiveCartier k L hI hL hvan]
  congr 1
  rw [← InvertibleSheaf.pullback_obj_obj]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp h
  exact finrank_cohomology_congr k e 0

end TauCeti.AlgebraicGeometry.InvertibleSheaf
