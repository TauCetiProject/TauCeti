/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ComponentDegree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic

/-!
# Dimension of the linear system of an effective Cartier divisor

Let D be an effective Cartier divisor and L = 𝒪_X(D). If h⁰(X, 𝒪_X) < h⁰(X, L),
some section of L restricts nontrivially to D. This holds without any assumption on H¹.

For the dimension formulas suppose H¹(X, 𝒪_X) = 0 and H⁰(X, L) is finite-dimensional.
Then h⁰(X, L) = h⁰(X, 𝒪_X) + h⁰(D, N), where N is the normal bundle of D in X.
If D is reduced and preconnected and admits a locally finite closed cover by proper
integral curves on which L has nonpositive degree, the normal bundle contributes
h⁰(D, 𝒪_D) when trivial and zero otherwise. This includes anticanonical cycles
of self-intersection zero meeting every component in degree zero.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u v

open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If the dimension of sections increases on twisting by D, some section of L = 𝒪_X(D)
restricts nontrivially to D. No vanishing of H¹ is assumed. -/
theorem exists_pullbackSectionsLE_ne_zero_of_finrank_unit_lt {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (h : Module.finrank k (Cohomology (𝟙_ X.Modules) 0) < Module.finrank k (Cohomology L.obj 0)) :
    ∃ s : Γ(L.obj, ⊤), I.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge s ≠
      0 := by
  obtain ⟨t⟩ := I.nonempty_tensor_sheaf_iso_unit L hI hL
  rw [← finrank_cohomology_congr k t 0] at h
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have he : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  rw [← he] at h ⊢
  exact I.exists_pullbackSectionsLE_ne_zero_of_finrank_lt k E h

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

/-- Let L = 𝒪_X(D) for an effective Cartier divisor D.
Let D be reduced and preconnected with a locally finite closed cover by proper integral
curves on which L has nonpositive degree. If its normal bundle is nontrivial, then
h⁰(X, L) = h⁰(X, 𝒪_X). -/
theorem finrank_cohomology_zero_eq_finrank_unit_of_eulerDegree_pullback_nonpos_of_mk_ne_one
    {I : X.IdealSheafData}
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    [PreconnectedSpace I.subscheme] [IsReduced I.subscheme]
    {ι : Type v} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ I.subscheme)
    [∀ i, (Y i).Over (Spec (.of k))] [∀ i, IsIntegral (Y i)]
    [∀ i, IsProper (Y i ↘ Spec (.of k))] [∀ i, RelativeDimensionLE 1 (Y i ↘ Spec (.of k))]
    (hc : ∀ i, IsClosed (Set.range (f i))) (hl : LocallyFinite fun i ↦ Set.range (f i))
    (hcover : ∀ x : I.subscheme, ∃ i, x ∈ Set.range (f i))
    (hd : ∀ i, ((InvertibleSheaf.pullback (f i)).obj
      ((InvertibleSheaf.pullback I.subschemeι).obj L)).eulerDegree k ≤ 0)
    (h : LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj L) ≠ 1) :
    Module.finrank k (Cohomology L.obj 0) = Module.finrank k (Cohomology (𝟙_ X.Modules) 0) := by
  let N := (InvertibleSheaf.pullback I.subschemeι).obj L
  have hz := N.subsingleton_of_eulerDegree_pullback_nonpos_of_ne_one f k hc hl hcover hd h
  dsimp only [N] at hz
  rw [InvertibleSheaf.pullback_obj_obj] at hz
  obtain ⟨t⟩ := I.nonempty_tensor_sheaf_iso_unit L hI hL
  rw [← finrank_cohomology_congr k t 0]
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have he : E.obj = L.obj := ObjectProperty.ιOfLE_obj_obj _ L
  rw [← he]
  symm
  apply I.finrank_cohomology_zero_tensor_eq_of_pullbackSectionsLE_eq_zero k E
  rw [he]
  exact fun _ ↦ Subsingleton.elim _ _

end TauCeti.AlgebraicGeometry.InvertibleSheaf
