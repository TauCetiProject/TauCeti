/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic

/-!
# The first terms of the five-term exact sequence of the Leray spectral sequence

Let `pb : Sheaf J Ab ⥤ Sheaf K Ab` be an exact functor between categories of abelian sheaves on
sites `(C, J)` and `(D, K)` with right adjoint `pf`, and `c : ℤ_K ⟶ pb ℤ_J` an isomorphism of
constant sheaves; for a morphism of sites, `pb = f⁻¹`, `pf = f_*`. The Leray spectral sequence
`E₂^{p,q} = Hᵖ(C, R^q f_* F) ⇒ H^{p+q}(D, F)` (Stacks, Lemma 21.14.5 (0732)) has the five-term
exact sequence

`0 ⟶ H¹(C, f_* F) ⟶ H¹(D, F) ⟶ H⁰(C, R¹ f_* F) ⟶ H²(C, f_* F) ⟶ H²(D, F)`.

This file constructs the middle two maps from an injective presentation and proves exactness
through `H²(C, f_* F)`. The outer maps are the edge maps `Sheaf.H.lerayEdge`, with the first
injective by `Sheaf.H.lerayEdge_one_injective`.

The map is defined using a chosen short exact sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` with `I` injective.
Then `H¹(I) = 0`, so every class of `H¹(D, F)` is `δ y` for a section `y` of `Q`, and `R¹ f_* F`
is the cokernel of `f_* I ⟶ f_* Q` (`Functor.rightDerivedOneIsoCokernel`, for any left exact
functor). The map sends `δ y` to the image in the cokernel of `y`, read as a section of `f_* Q`
(`Sheaf.H.lerayFiveTermMap`). Naturality in the coefficient sheaf is in `FiveTerm/Naturality.lean`.
Its agreement with the map of the spectral sequence is not proved here.
Exactness at `H¹(D, F)` uses the short exact sequences
`0 ⟶ f_* F ⟶ f_* I ⟶ f_* I / f_* F ⟶ 0` and
`0 ⟶ f_* I / f_* F ⟶ f_* Q ⟶ coker (f_* I ⟶ f_* Q) ⟶ 0` on `C`, the second from left exactness of
`f_*` (`Functor.shortExact_cokernelMapFToMapX₃`), and the compatibility of the edge map with the
connecting maps (`Sheaf.H.lerayEdge_δ_cokernelSequence`). These same short exact sequences give
the transgression `Sheaf.H.lerayTransgression` as a composite of connecting homomorphisms. The
degree-one injectivity of the edge map for `Q` then identifies the kernel of the final edge map
with the image of the transgression.

For a morphism of sites given by `u : C ⥤ D`, with the hypotheses of
`Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective`, these results apply to
`adj := u.sheafAdjunctionContinuous AddCommGrpCat J K` and
`c := (u.sheafPullbackConstantSheafIso AddCommGrpCat J K (of (ULift ℤ))).inv`; then `R¹ f_*` is
the higher direct image `u.sheafHigherDirectImage AddCommGrpCat J K 1`.

## Main declarations

* `CategoryTheory.Sheaf.H.lerayFiveTermMap`: a map `H¹(D, F) →+ H⁰(C, R¹ f_* F)`, defined using
  the chosen injective `I`.
* `CategoryTheory.Sheaf.H.exact_lerayEdge_one_lerayFiveTermMap`: exactness of
  `H¹(C, f_* F) ⟶ H¹(D, F) ⟶ H⁰(C, R¹ f_* F)` at `H¹(D, F)`.
* `CategoryTheory.Sheaf.H.lerayTransgression`: the map `H⁰(C, R¹ f_* F) →+ H²(C, f_* F)`.
* `CategoryTheory.Sheaf.H.exact_lerayFiveTermMap_lerayTransgression` and
  `CategoryTheory.Sheaf.H.exact_lerayTransgression_lerayEdge_two`: exactness at `H⁰(C, R¹ f_* F)`
  and `H²(C, f_* F)`.

## References

* [The Stacks Project, Section 21.14](https://stacks.math.columbia.edu/tag/072X), especially
  Tag 0732.
-/

public section

open CategoryTheory Abelian Limits

namespace CategoryTheory.Sheaf.H

open AddCommGrpCat

universe w w₁ w₂

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})]
  {pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}} [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} [pf.Additive]
  [PreservesFiniteLimits pf] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  {S : ShortComplex (Sheaf K AddCommGrpCat.{w})} (hS : S.ShortExact)

noncomputable section

variable [IsIso c]

/-- For a short complex `F ⟶ I ⟶ Q`, the map
`H⁰(D, Q) ≅ H⁰(C, f_* Q) ⟶ H⁰(C, coker (f_* I ⟶ f_* Q))`, through the inverse of the edge map in
degree zero. -/
def lerayFiveTermAux : H S.X₃ 0 →+ H (cokernel (pf.map S.g)) 0 :=
  (H.map (cokernel.π (pf.map S.g)) 0).comp (lerayEdgeZeroEquiv adj c S.X₃).symm.toAddMonoidHom

omit [pf.Additive] [PreservesFiniteLimits pf] in
/-- `lerayFiveTermAux` sends the edge-map image of a section `x` of `f_* Q` to the image of `x` in
`coker (f_* I ⟶ f_* Q)`. -/
@[simp]
lemma lerayFiveTermAux_lerayEdge (x : H (pf.obj S.X₃) 0) :
    lerayFiveTermAux adj c (lerayEdge adj c S.X₃ 0 x) = H.map (cokernel.π (pf.map S.g)) 0 x := by
  simp [lerayFiveTermAux]

include hS in
/-- `lerayFiveTermAux` kills the image of `H⁰(D, I) ⟶ H⁰(D, Q)`, the kernel of
`δ : H⁰(D, Q) ⟶ H¹(D, F)`. -/
lemma ker_δ_le_ker_lerayFiveTermAux :
    (H.δ hS 0 1 rfl).ker ≤ (lerayFiveTermAux adj c (S := S)).ker := by
  intro y hy
  obtain ⟨z, rfl⟩ := (exact_map_δ hS 0 1 rfl y).1 hy
  obtain ⟨w, rfl⟩ := (lerayEdge_zero_bijective adj c S.X₂).2 z
  rw [AddMonoidHom.mem_ker, ← lerayEdge_naturality, lerayFiveTermAux_lerayEdge]
  simpa only [← H.map_comp_apply, Functor.π_cokernelMapFToMapX₃] using
    (exact_map_map (pf.shortExact_cokernelMapFToMapX₃ hS) 0).apply_apply_eq_zero
      (H.map (cokernel.π (pf.map S.f)) 0 w)

variable [Injective S.X₂]

/-- A map `H¹(D, F) ⟶ H⁰(C, coker (f_* I ⟶ f_* Q))`, defined using the chosen short exact
sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` with `I` injective: every class of `H¹(D, F)` is `δ y` for a section
`y` of `Q`, sent to the image of `y` in the cokernel. -/
def lerayFiveTermCokernelMap : H S.X₁ 1 →+ H (cokernel (pf.map S.g)) 0 :=
  (H.δ hS 0 1 rfl).liftOfSurjective (δ_surjective hS 0 1 rfl inferInstance)
    ⟨lerayFiveTermAux adj c, ker_δ_le_ker_lerayFiveTermAux adj c hS⟩

/-- `lerayFiveTermCokernelMap` sends `δ y`, for a section `y` of `Q`, to the image of `y` in
`H⁰(C, coker (f_* I ⟶ f_* Q))`. -/
@[simp]
lemma lerayFiveTermCokernelMap_δ (y : H S.X₃ 0) :
    lerayFiveTermCokernelMap adj c hS (H.δ hS 0 1 rfl y) = lerayFiveTermAux adj c y :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y

/-- **Exactness of `H¹(C, f_* F) ⟶ H¹(D, F) ⟶ H⁰(C, coker (f_* I ⟶ f_* Q))` at `H¹(D, F)`.** -/
theorem exact_lerayEdge_one_lerayFiveTermCokernelMap :
    Function.Exact (lerayEdge adj c S.X₁ 1) (lerayFiveTermCokernelMap adj c hS) := by
  have := hS.mono_f
  intro x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := δ_surjective hS 0 1 rfl inferInstance x
    rw [lerayFiveTermCokernelMap_δ, lerayFiveTermAux, AddMonoidHom.comp_apply] at hx
    obtain ⟨v, hv⟩ := (exact_map_map (pf.shortExact_cokernelMapFToMapX₃ hS) 0 _).1 hx
    refine ⟨H.δ (TauCeti.cokernelSequence_shortExact (pf.map S.f)) 0 1 rfl v, ?_⟩
    rw [lerayEdge_δ_cokernelSequence adj c hS 0, hv, AddEquiv.coe_toAddMonoidHom,
      lerayEdge_lerayEdgeZeroEquiv_symm]
  · rintro ⟨x, rfl⟩
    have := subsingleton_H_succ_obj_of_injective adj S.X₂ 0
    obtain ⟨v, rfl⟩ :=
      δ_surjective (TauCeti.cokernelSequence_shortExact (pf.map S.f)) 0 1 rfl this x
    rw [lerayEdge_δ_cokernelSequence adj c hS 0 v, lerayFiveTermCokernelMap_δ,
      lerayFiveTermAux_lerayEdge]
    exact (exact_map_map (pf.shortExact_cokernelMapFToMapX₃ hS) 0).apply_apply_eq_zero v

section HasInjectiveResolutions

variable [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{w})]

/-- **A map `H¹(D, F) ⟶ H⁰(C, R¹ f_* F)` for the five-term exact sequence** of the Leray spectral
sequence, defined using the chosen short exact sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` with `I` injective:
the map `lerayFiveTermCokernelMap` to `H⁰(C, coker (f_* I ⟶ f_* Q))` followed by the identification
`coker (f_* I ⟶ f_* Q) ≅ R¹ f_* F` (`Functor.rightDerivedOneIsoCokernel`). Its independence of `I`
follows from `lerayFiveTermMap_naturality` applied to an identity morphism; its agreement with the
map of the spectral sequence is not proved here. -/
def lerayFiveTermMap : H S.X₁ 1 →+ H ((pf.rightDerived 1).obj S.X₁) 0 :=
  (H.map (pf.rightDerivedOneIsoCokernel hS).inv 0).comp (lerayFiveTermCokernelMap adj c hS)

/-- `lerayFiveTermMap`, the map `H¹(D, F) ⟶ H⁰(C, R¹ f_* F)` constructed from the injective
presentation `hS`, is `lerayFiveTermCokernelMap` followed by the degree-zero comparison
`coker (f_* I ⟶ f_* Q) ≅ R¹ f_* F`. -/
lemma lerayFiveTermMap_apply_cokernel (x : H S.X₁ 1) :
    lerayFiveTermMap adj c hS x =
      H.map (pf.rightDerivedOneIsoCokernel hS).inv 0 (lerayFiveTermCokernelMap adj c hS x) := by
  simp only [lerayFiveTermMap, AddMonoidHom.comp_apply]

/-- `lerayFiveTermMap` sends `δ y`, for a section `y` of `Q`, to the image of `y` in
`H⁰(C, coker (f_* I ⟶ f_* Q)) ≅ H⁰(C, R¹ f_* F)`. -/
@[simp]
lemma lerayFiveTermMap_δ (y : H S.X₃ 0) :
    lerayFiveTermMap adj c hS (H.δ hS 0 1 rfl y) =
      H.map (pf.rightDerivedOneIsoCokernel hS).inv 0 (lerayFiveTermAux adj c y) := by
  rw [lerayFiveTermMap_apply_cokernel, lerayFiveTermCokernelMap_δ]

/-- **Exactness of `H¹(C, f_* F) ⟶ H¹(D, F) ⟶ H⁰(C, R¹ f_* F)` at `H¹(D, F)`**, when the
comparison `c` of constant sheaves is an isomorphism: the image of the edge map is the kernel of
`lerayFiveTermMap`. With `lerayEdge_one_injective`, this gives the exact sequence
`0 ⟶ H¹(C, f_* F) ⟶ H¹(D, F) ⟶ H⁰(C, R¹ f_* F)`. -/
theorem exact_lerayEdge_one_lerayFiveTermMap :
    Function.Exact (lerayEdge adj c S.X₁ 1) (lerayFiveTermMap adj c hS) :=
  (exact_lerayEdge_one_lerayFiveTermCokernelMap adj c hS).comp_injective _
    (H.map_injective (pf.rightDerivedOneIsoCokernel hS).inv) (map_zero _)

/-- The transgression `H⁰(C, R¹ f_* F) ⟶ H²(C, f_* F)` in the five-term exact sequence,
defined by composing the two connecting homomorphisms associated to the chosen injective
presentation. -/
def lerayTransgression : H ((pf.rightDerived 1).obj S.X₁) 0 →+ H (pf.obj S.X₁) 2 :=
  have := hS.mono_f
  (H.δ (TauCeti.cokernelSequence_shortExact (pf.map S.f)) 1 2 rfl).comp
    ((H.δ (pf.shortExact_cokernelMapFToMapX₃ hS) 0 1 rfl).comp
      (H.map (pf.rightDerivedOneIsoCokernel hS).hom 0))

omit [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})] in
/-- Evaluate the transgression using the chosen cokernel comparison and the two
connecting homomorphisms. -/
lemma lerayTransgression_apply (x : H ((pf.rightDerived 1).obj S.X₁) 0) :
    lerayTransgression hS x =
      H.δ (have := hS.mono_f; TauCeti.cokernelSequence_shortExact (pf.map S.f)) 1 2 rfl
        (H.δ (pf.shortExact_cokernelMapFToMapX₃ hS) 0 1 rfl
          (H.map (pf.rightDerivedOneIsoCokernel hS).hom 0 x)) :=
  (rfl)

omit [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})] in
/-- In the cokernel presentation of `R¹ f_* F`, the transgression is the composite of the
connecting homomorphisms of the two short exact sequences. -/
@[simp]
lemma lerayTransgression_map_inv (x : H (cokernel (pf.map S.g)) 0) :
    lerayTransgression hS (H.map (pf.rightDerivedOneIsoCokernel hS).inv 0 x) =
      H.δ (have := hS.mono_f; TauCeti.cokernelSequence_shortExact (pf.map S.f)) 1 2 rfl
        (H.δ (pf.shortExact_cokernelMapFToMapX₃ hS) 0 1 rfl x) := by
  have := hS.mono_f
  let e := pf.rightDerivedOneIsoCokernel hS
  have hx : H.map e.hom 0 (H.map e.inv 0 x) = x := by
    rw [← H.map_comp_apply, e.inv_hom_id, H.map_id_apply]
  rw [lerayTransgression_apply, hx]

/-- The five-term sequence is exact at `H⁰(C, R¹ f_* F)`. -/
theorem exact_lerayFiveTermMap_lerayTransgression :
    Function.Exact (lerayFiveTermMap adj c hS) (lerayTransgression hS) := by
  have := hS.mono_f
  let e := pf.rightDerivedOneIsoCokernel hS
  have hsurj : Function.Surjective (H.map e.inv 0) := by
    intro x
    exact ⟨H.map e.hom 0 x, by simp [← H.map_comp_apply]⟩
  have hδ := (δ_bijective (TauCeti.cokernelSequence_shortExact (pf.map S.f)) 1 2 rfl
    (subsingleton_H_succ_obj_of_injective adj S.X₂ 0)
    (subsingleton_H_succ_obj_of_injective adj S.X₂ 1)).1
  intro x
  obtain ⟨z, rfl⟩ := hsurj x
  simp only [e, lerayTransgression_map_inv]
  constructor
  · intro hz
    have hz' := hδ (hz.trans (map_zero _).symm)
    obtain ⟨y, rfl⟩ := (exact_map_δ (pf.shortExact_cokernelMapFToMapX₃ hS) 0 1 rfl z).1 hz'
    refine ⟨H.δ hS 0 1 rfl (lerayEdge adj c S.X₃ 0 y), ?_⟩
    rw [lerayFiveTermMap_δ, lerayFiveTermAux_lerayEdge]
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := δ_surjective hS 0 1 rfl inferInstance x
    rw [lerayFiveTermMap_δ] at hx
    have hz := H.map_injective (pf.rightDerivedOneIsoCokernel hS).inv hx
    rw [← hz, ← lerayEdge_lerayEdgeZeroEquiv_symm adj c y, lerayFiveTermAux_lerayEdge,
      (exact_map_δ (pf.shortExact_cokernelMapFToMapX₃ hS) 0 1 rfl).apply_apply_eq_zero]
    exact map_zero (H.δ (TauCeti.cokernelSequence_shortExact (pf.map S.f)) 1 2 rfl)

end HasInjectiveResolutions

/-- The five-term sequence is exact at `H²(C, f_* F)`. -/
theorem exact_lerayTransgression_lerayEdge_two [EnoughInjectives (Sheaf K AddCommGrpCat.{w})] :
    Function.Exact (lerayTransgression (pf := pf) hS) (lerayEdge adj c S.X₁ 2) := by
  have := hS.mono_f
  let hT := TauCeti.cokernelSequence_shortExact (pf.map S.f)
  let hU := pf.shortExact_cokernelMapFToMapX₃ hS
  intro x
  obtain ⟨y, rfl⟩ := δ_surjective hT 1 2 rfl
    (subsingleton_H_succ_obj_of_injective adj S.X₂ 1) x
  have hEdge : lerayEdge adj c S.X₁ 2 (H.δ hT 1 2 rfl y) =
      H.δ hS 1 2 rfl (lerayEdge adj c S.X₃ 1 (H.map (pf.cokernelMapFToMapX₃ S) 1 y)) :=
    lerayEdge_δ_cokernelSequence adj c hS 1 y
  rw [hEdge]
  constructor
  · intro hy
    have hδ := (δ_bijective hS 1 2 rfl inferInstance inferInstance).1
    have hy' := (lerayEdge_one_injective adj c S.X₃) ((hδ
      (hy.trans (map_zero _).symm)).trans (map_zero _).symm)
    obtain ⟨z, rfl⟩ := (exact_δ_map hU 0 1 rfl y).1 hy'
    exact ⟨H.map (pf.rightDerivedOneIsoCokernel hS).inv 0 z, lerayTransgression_map_inv hS z⟩
  · rintro ⟨z, hz⟩
    have hδ := (δ_bijective hT 1 2 rfl (subsingleton_H_succ_obj_of_injective adj S.X₂ 0)
      (subsingleton_H_succ_obj_of_injective adj S.X₂ 1)).1
    rw [lerayTransgression_apply] at hz
    have hy := hδ hz
    rw [← hy, (exact_δ_map hU 0 1 rfl).apply_apply_eq_zero, map_zero, map_zero]

end

end CategoryTheory.Sheaf.H
