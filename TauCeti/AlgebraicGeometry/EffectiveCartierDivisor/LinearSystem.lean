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

Let L = 𝒪_X(D) for a reduced preconnected effective Cartier divisor D. Suppose H¹(X, 𝒪_X)
vanishes and H⁰(X, L) is finite-dimensional. Let D have a locally finite closed cover by
proper integral curves on which L has nonpositive degree. Then h⁰(L) = h⁰(𝒪_X) + h⁰(𝒪_D)
if the normal bundle is trivial and h⁰(L) = h⁰(𝒪_X) otherwise. This includes
anticanonical cycles of self-intersection zero meeting every component in degree zero.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u v

open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules
namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- If the dimension of sections increases on twisting by D, some section of L = 𝒪_X(D)
restricts nontrivially to D. This uses only left exactness of global sections. -/
theorem exists_pullbackSectionsLE_ne_zero_of_finrank_lt (I : X.IdealSheafData)
    (L : InvertibleSheaf X) (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (h : Module.finrank k (Cohomology (𝟙_ X.Modules) 0) < Module.finrank k (Cohomology L.obj 0)) :
    ∃ s : Γ(L.obj, ⊤), I.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge s ≠
      0 := by
  obtain ⟨t⟩ := nonempty_tensor_sheaf_iso_unit I L hI hL
  have : FiniteDimensional k (Cohomology L.obj 0) :=
    Module.finite_of_finrank_pos (Nat.zero_le _ |>.trans_lt h)
  let j := I.tensorSheafι L.obj
  have := finite_cohomology_zero_of_mono k j
  rw [← finrank_cohomology_congr k t 0] at h
  by_contra! hz
  apply h.not_ge
  apply LinearMap.finrank_le_finrank_of_surjective (f := cohomologyMapBaseLinear k X j 0)
  intro x
  let s := cohomologyZeroBaseLinearEquiv k X L.obj x
  have he := hz s
  rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply,
    ← I.tensorPushforwardSubschemeHom_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app] at he
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hi := (ConcreteCategory.bijective_of_isIso
    ((I.tensorPushforwardSubschemeHom E.obj).app ⊤)).injective
  obtain ⟨a, ha⟩ := (exact_sections (I.shortExact_tensor_toPushforwardSubscheme L.obj)
    ((ρ_ L.obj).inv.app ⊤ s)).mp (hi (he.trans (map_zero _).symm))
  refine ⟨(cohomologyZeroBaseLinearEquiv k X _).symm a, ?_⟩
  apply (cohomologyZeroBaseLinearEquiv k X L.obj).injective
  rw [cohomologyZeroBaseLinearEquiv_naturality, LinearEquiv.apply_symm_apply]
  dsimp only [j]
  rw [I.tensorSheafι_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  change (L.obj ◁ I.sheafι).app ⊤ a = _ at ha
  rw [ha, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]
  rfl

/-- Let L = 𝒪_X(D) for an effective Cartier divisor D. If H⁰(X, L) is finite-dimensional and
H¹(X, 𝒪_X) vanishes, h⁰(L) is the sum of h⁰(𝒪_X) and the dimension of the space of
sections of the normal bundle. -/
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

open Classical in
/-- Let L = 𝒪_X(D) for a reduced preconnected effective Cartier divisor D with a locally
finite closed cover by proper integral curves on which L has nonpositive degree. Suppose
H¹(X, 𝒪_X) = 0 and H⁰(X, L) is finite-dimensional. Then
h⁰(L) = h⁰(𝒪_X) + h⁰(𝒪_D) if the normal bundle is trivial, and otherwise
h⁰(L) = h⁰(𝒪_X). The ground field need not be algebraically closed. -/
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
  rw [← InvertibleSheaf.pullback_obj_obj]
  split
  · next h =>
      obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp h
      exact finrank_cohomology_congr k e 0
  · next h =>
      have := N.subsingleton_of_eulerDegree_pullback_nonpos_of_ne_one f k hc hl hcover hd h
      rw [finrank_cohomology_zero_eq_finrank_globalSections]
      exact Module.finrank_zero_of_subsingleton


end TauCeti.AlgebraicGeometry.InvertibleSheaf
