/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# The edge map of the Leray spectral sequence

Let `pb : Sheaf J Ab ⥤ Sheaf K Ab` be an exact additive functor between categories of abelian
sheaves on sites `(C, J)` and `(D, K)` with a right adjoint `pf`, and let `c : ℤ_K ⟶ pb ℤ_J` be a
map between the constant sheaves `ℤ`. For a morphism of sites, `pb` is the inverse image `f⁻¹`,
`pf` is the pushforward `f_*` and `c` is the canonical comparison of constant sheaves.

For an abelian sheaf `F` on `(D, K)`, the edge map `E₂^{n,0} = Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` of the
Leray spectral sequence is the pullback `Sheaf.H.pullback pb c` of cohomology to
`Hⁿ(D, f⁻¹ f_* F)` followed by the map induced by the counit `f⁻¹ f_* F ⟶ F`
(Stacks, Lemma 21.14.5 (0732) and Remark 21.14.4 (08J6)). This file defines it
(`Sheaf.H.lerayEdge`) and proves that it is natural in `F`, compatible with the connecting
homomorphisms of short exact sequences that stay exact after pushforward, and in degree zero
given by the adjunction; it is the identity for the identity morphism and compatible with
composition of morphisms. When `c` is an isomorphism, it is bijective in degree zero and injective
in degree one, the first map of the five-term exact sequence. Under this same hypothesis, by
dimension shifting along the injective
embeddings of `F`, if the higher direct images `Rᵠ f_* F` vanish for `0 < q < n`, the edge map is
injective in degree `n`, and bijective if moreover `Rⁿ f_* F = 0`: in the Leray spectral sequence
no differential reaches `E₂^{n,0}`. When all higher direct images of `F` vanish, for instance when
`f_*` is exact, it is bijective in every degree: this is Leray's acyclicity theorem, also stated
for a morphism of sites (`Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective`). For a morphism
of sites and a terminal object `T` whose image is terminal, the edge map in degree zero is the
identity on sections over `T`
(`Sheaf.H.equiv₀_lerayEdge_sheafAdjunctionContinuous`). It also
records the input on which the Leray spectral sequence rests: `f_*` sends injective sheaves to
injective sheaves, whose higher cohomology vanishes.

These constructions and proofs are independent of spectral-sequence machinery; the identification
with the edge of a filtered injective-resolution complex is a separate comparison.

## Main declarations

* `CategoryTheory.Sheaf.H.lerayEdge`: the edge map `Hⁿ(C, f_* F) →+ Hⁿ(D, F)`.
* `CategoryTheory.Sheaf.H.lerayEdge_naturality`: naturality in `F`.
* `CategoryTheory.Sheaf.H.map_homEquiv_symm_pullback`: pullback followed by the transpose
  `f⁻¹ G ⟶ F` of `φ : G ⟶ f_* F` is the edge map after `φ`.
* `CategoryTheory.Sheaf.H.lerayEdge_map_δ`, `CategoryTheory.Sheaf.H.lerayEdge_δ`: compatibility
  with connecting homomorphisms, for a morphism `S ⟶ f_* T` of short exact sequences and for a short
  exact sequence that stays exact after pushforward.
* `CategoryTheory.Sheaf.H.lerayEdge_id`, `CategoryTheory.Sheaf.H.lerayEdge_comp_apply`: the edge
  map of the identity is the identity, and edge maps compose along composite morphisms.
* `CategoryTheory.Sheaf.H.addEquiv₀_lerayEdge`, `CategoryTheory.Sheaf.H.lerayEdge_zero_bijective`,
  `CategoryTheory.Sheaf.H.lerayEdgeZeroEquiv`: the edge map in degree zero.
* `CategoryTheory.Sheaf.H.lerayEdge_δ_cokernelSequence`: the edge map on the
  connecting map of `0 ⟶ f_* F ⟶ f_* I ⟶ f_* I / f_* F ⟶ 0`.
* `CategoryTheory.Sheaf.H.lerayEdge_one_injective`: the edge map is injective in degree one.
* `CategoryTheory.Sheaf.H.lerayEdge_succ_injective`,
  `CategoryTheory.Sheaf.H.lerayEdge_succ_surjective`: dimension shifting for the edge map.
* `CategoryTheory.Sheaf.H.lerayEdge_injective_of_isZero_rightDerived`,
  `CategoryTheory.Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived`: the edge map in degree `n`
  when the higher direct images vanish below degree `n`, respectively up to degree `n`.
* `CategoryTheory.Sheaf.H.lerayEdge_bijective`: the edge map is bijective in every degree when
  `f_*` is exact.
* `CategoryTheory.Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective`: Leray's acyclicity
  theorem for a morphism of sites.
* `CategoryTheory.Sheaf.H.equiv₀_lerayEdge_sheafAdjunctionContinuous`: in degree zero, the edge map
  of a morphism of sites is the identity on sections over the terminal object.
* `CategoryTheory.Sheaf.H.subsingleton_H_succ_obj_of_injective`: `Hⁿ⁺¹(C, f_* I) = 0` for an
  injective sheaf `I`.

## References

* [The Stacks Project, Section 21.14](https://stacks.math.columbia.edu/tag/072X), especially
  Tags 072Z, 0732, 0733 and 08J6.
-/

public section

open CategoryTheory Abelian Limits AddCommGrpCat

universe w w₁ w₂ w₃

namespace CategoryTheory.Sheaf.H

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{w}]

/-- A right adjoint whose left adjoint preserves monomorphisms sends injective sheaves to
sheaves with vanishing higher cohomology (Stacks, Lemma 21.14.1 (072Z)). -/
lemma subsingleton_H_succ_obj_of_injective [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})]
    {pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}}
    {pf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} (adj : pb ⊣ pf)
    [pb.PreservesMonomorphisms] (I : Sheaf K AddCommGrpCat.{w}) [Injective I] (n : ℕ) :
    Subsingleton (H (pf.obj I) (n + 1)) :=
  have := Injective.injective_of_adjoint adj I
  inferInstance

variable [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})]

section Adjunction

variable {pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}} [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))

noncomputable section

/-- The edge map `Hⁿ(C, f_* F) →+ Hⁿ(D, F)` of the Leray spectral sequence, for an exact functor
`pb` with right adjoint `pf` and a comparison `c : ℤ_K ⟶ pb ℤ_J` of constant sheaves: the
pullback of cohomology to `Hⁿ(D, pb (pf F))` followed by the map induced by the counit
`pb (pf F) ⟶ F`. -/
def lerayEdge (F : Sheaf K AddCommGrpCat.{w}) (n : ℕ) : H (pf.obj F) n →+ H F n :=
  (H.map (adj.counit.app F) n).comp (pullback pb c (pf.obj F) n)

/-- The edge map is pullback followed by the map induced by the counit. -/
lemma lerayEdge_apply {F : Sheaf K AddCommGrpCat.{w}} {n : ℕ} (x : H (pf.obj F) n) :
    lerayEdge adj c F n x = H.map (adj.counit.app F) n (pullback pb c (pf.obj F) n x) := (rfl)

/-- The edge map is natural in the coefficient sheaf. -/
lemma lerayEdge_naturality {F₁ F₂ : Sheaf K AddCommGrpCat.{w}} (φ : F₁ ⟶ F₂) {n : ℕ}
    (x : H (pf.obj F₁) n) :
    lerayEdge adj c F₂ n (H.map (pf.map φ) n x) = H.map φ n (lerayEdge adj c F₁ n x) := by
  simp only [lerayEdge_apply, pullback_naturality, ← H.map_comp_apply]
  rw [adj.counit_naturality φ]

/-- Pullback of cohomology to `Hⁿ(D, f⁻¹ G)` followed by the map induced by the transpose
`f⁻¹ G ⟶ F` of a morphism `φ : G ⟶ f_* F` is the map induced by `φ` followed by the edge map. -/
lemma map_homEquiv_symm_pullback {G : Sheaf J AddCommGrpCat.{w}} {F : Sheaf K AddCommGrpCat.{w}}
    (φ : G ⟶ pf.obj F) {n : ℕ} (x : H G n) :
    H.map ((adj.homEquiv G F).symm φ) n (pullback pb c G n x) =
      lerayEdge adj c F n (H.map φ n x) := by
  rw [lerayEdge_apply, pullback_naturality, ← H.map_comp_apply, Adjunction.homEquiv_counit]

/-- Let `S` and `T` be short exact sequences of abelian sheaves on `(C, J)` and on `(D, K)`. For a
morphism `ψ : S ⟶ pf T` of short complexes, the maps `Hⁿ(C, S.Xᵢ) ⟶ Hⁿ(D, T.Xᵢ)` induced by `ψ`
followed by the edge map commute with the connecting homomorphisms. The pushforward `pf T` need not
be exact. -/
lemma lerayEdge_map_δ [pf.PreservesZeroMorphisms] {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) {T : ShortComplex (Sheaf K AddCommGrpCat.{w})} (hT : T.ShortExact)
    (ψ : S ⟶ T.map pf) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : H S.X₃ n₀) :
    lerayEdge adj c T.X₁ n₁ (H.map ψ.τ₁ n₁ (H.δ hS n₀ n₁ h x)) =
      H.δ hT n₀ n₁ h (lerayEdge adj c T.X₃ n₀ (H.map ψ.τ₃ n₀ x)) := by
  let φ : S.map pb ⟶ T :=
    { τ₁ := (adj.homEquiv _ _).symm ψ.τ₁
      τ₂ := (adj.homEquiv _ _).symm ψ.τ₂
      τ₃ := (adj.homEquiv _ _).symm ψ.τ₃
      comm₁₂ := (adj.homEquiv_naturality_right_square _ _ _ _ ψ.comm₁₂.symm).symm
      comm₂₃ := (adj.homEquiv_naturality_right_square _ _ _ _ ψ.comm₂₃.symm).symm }
  have h₁ := map_homEquiv_symm_pullback adj c ψ.τ₁ (H.δ hS n₀ n₁ h x)
  have h₃ := map_homEquiv_symm_pullback adj c ψ.τ₃ x
  exact h₁.symm.trans ((map_pullback_δ pb c hS hT φ n₀ n₁ h x).trans (congrArg _ h₃))

/-- The edge map commutes with the connecting homomorphisms of a short exact sequence `S` of
abelian sheaves on `(D, K)` whose pushforward `pf S` is short exact. -/
lemma lerayEdge_δ [pf.PreservesZeroMorphisms] {S : ShortComplex (Sheaf K AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : (S.map pf).ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : H (pf.obj S.X₃) n₀) :
    lerayEdge adj c S.X₁ n₁ (H.δ hS' n₀ n₁ h x) =
      H.δ hS n₀ n₁ h (lerayEdge adj c S.X₃ n₀ x) := by
  have key := lerayEdge_map_δ adj c hS' hS (𝟙 _) n₀ n₁ h x
  rwa [ShortComplex.id_τ₁, ShortComplex.id_τ₃, H.map_id_apply, H.map_id_apply] at key

/-- The edge map of the identity, with the identity comparison of constant sheaves, is the
identity. -/
@[simp]
lemma lerayEdge_id (F : Sheaf K AddCommGrpCat.{w}) (n : ℕ) :
    lerayEdge Adjunction.id (𝟙 _) F n = AddMonoidHom.id _ := by
  ext x
  rw [lerayEdge_apply, pullback_id_apply]
  exact H.map_id_apply x

/-- The edge maps of two composable morphisms compose to the edge map of the composite: for
`f : D ⟶ C` and `g : E ⟶ D`, the edge map `Hⁿ(C, f_* g_* F) ⟶ Hⁿ(E, F)` of `f ∘ g` is the edge
map of `f` for `g_* F` followed by the edge map of `g`, for the composite comparison
`ℤ ⟶ g⁻¹ ℤ ⟶ g⁻¹ f⁻¹ ℤ` of constant sheaves. -/
lemma lerayEdge_comp_apply {E : Type*} [Category* E] {L : GrothendieckTopology E}
    [HasSheafify L AddCommGrpCat.{w}] [HasExt.{w₃} (Sheaf L AddCommGrpCat.{w})]
    {pb₂ : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf L AddCommGrpCat.{w}} [pb₂.Additive]
    [PreservesFiniteLimits pb₂] [PreservesFiniteColimits pb₂]
    {pf₂ : Sheaf L AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}} (adj₂ : pb₂ ⊣ pf₂)
    (c₂ : (constantSheaf L AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶
      pb₂.obj ((constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ))))
    (F : Sheaf L AddCommGrpCat.{w}) (n : ℕ) (x : H (pf.obj (pf₂.obj F)) n) :
    lerayEdge (adj.comp adj₂) (c₂ ≫ pb₂.map c) F n x =
      lerayEdge adj₂ c₂ F n (lerayEdge adj c (pf₂.obj F) n x) := by
  simp only [lerayEdge_apply, pullback_naturality, ← H.map_comp_apply,
    Adjunction.comp_counit_app, Functor.comp_obj]
  rw [pullback_comp_apply]

/-- In degree zero, the edge map sends the class of a map `g : ℤ_J ⟶ f_* F` to its adjoint
`ℤ_K ⟶ pb ℤ_J ⟶ F`, precomposed with `c`. -/
@[simp]
lemma addEquiv₀_lerayEdge {F : Sheaf K AddCommGrpCat.{w}} (x : H (pf.obj F) 0) :
    Ext.addEquiv₀ (lerayEdge adj c F 0 x) = c ≫ (adj.homEquiv _ _).symm (Ext.addEquiv₀ x) := by
  simp [lerayEdge_apply, H.addEquiv₀_map, Adjunction.homEquiv_counit]

/-- When the comparison `c` of constant sheaves is an isomorphism, as it is for a morphism of
sites, the edge map is bijective in degree zero: both sides are the global sections of `F`. -/
lemma lerayEdge_zero_bijective [IsIso c] (F : Sheaf K AddCommGrpCat.{w}) :
    Function.Bijective (lerayEdge adj c F 0) := by
  rw [← (Ext.addEquiv₀ (X := (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)))
    (Y := F)).bijective.of_comp_iff']
  have h : ⇑Ext.addEquiv₀ ∘ ⇑(lerayEdge adj c F 0) =
      (c ≫ ·) ∘ (adj.homEquiv _ _).symm ∘ Ext.addEquiv₀ :=
    funext (addEquiv₀_lerayEdge adj c)
  exact h ▸ ((asIso c).homFromEquiv.symm.bijective.comp
    ((adj.homEquiv _ _).symm.bijective.comp Ext.addEquiv₀.bijective))

/-- When the comparison `c` of constant sheaves is an isomorphism, the edge map in degree zero
is an isomorphism `H⁰(C, f_* F) ≃+ H⁰(D, F)`. -/
def lerayEdgeZeroEquiv [IsIso c] (F : Sheaf K AddCommGrpCat.{w}) : H (pf.obj F) 0 ≃+ H F 0 :=
  AddEquiv.ofBijective (lerayEdge adj c F 0) (lerayEdge_zero_bijective adj c F)

/-- `lerayEdgeZeroEquiv` is the edge map in degree zero. -/
@[simp]
lemma lerayEdgeZeroEquiv_apply [IsIso c] {F : Sheaf K AddCommGrpCat.{w}} (x : H (pf.obj F) 0) :
    lerayEdgeZeroEquiv adj c F x = lerayEdge adj c F 0 x :=
  (rfl)

/-- The inverse of `lerayEdgeZeroEquiv` undoes the edge map in degree zero. -/
@[simp]
lemma lerayEdgeZeroEquiv_symm_lerayEdge [IsIso c] {F : Sheaf K AddCommGrpCat.{w}}
    (x : H (pf.obj F) 0) : (lerayEdgeZeroEquiv adj c F).symm (lerayEdge adj c F 0 x) = x :=
  (lerayEdgeZeroEquiv adj c F).symm_apply_apply x

/-- The edge map in degree zero undoes the inverse of `lerayEdgeZeroEquiv`. -/
@[simp]
lemma lerayEdge_lerayEdgeZeroEquiv_symm [IsIso c] {F : Sheaf K AddCommGrpCat.{w}} (y : H F 0) :
    lerayEdge adj c F 0 ((lerayEdgeZeroEquiv adj c F).symm y) = y :=
  (lerayEdgeZeroEquiv adj c F).apply_symm_apply y

end

/-- For a short exact sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` of abelian sheaves on `(D, K)` and a left exact
`f_*`, the edge map on a class `δ v`, for the short exact sequence
`0 ⟶ f_* F ⟶ f_* I ⟶ f_* I / f_* F ⟶ 0`, is `δ` of the edge map on the image of
`v` in the cohomology of `f_* Q`. -/
lemma lerayEdge_δ_cokernelSequence [pf.Additive] [PreservesFiniteLimits pf]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{w})} (hS : S.ShortExact)
    (n : ℕ) (v : H (cokernel (pf.map S.f)) n) :
    lerayEdge adj c S.X₁ (n + 1)
        (H.δ (have := hS.mono_f; TauCeti.cokernelSequence_shortExact (pf.map S.f))
          n (n + 1) rfl v) =
      H.δ hS n (n + 1) rfl (lerayEdge adj c S.X₃ n (H.map (pf.cokernelMapFToMapX₃ S) n v)) := by
  have := hS.mono_f
  let ψ : ShortComplex.mk (pf.map S.f) (cokernel.π (pf.map S.f)) (cokernel.condition _) ⟶
      S.map pf :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := pf.cokernelMapFToMapX₃ S
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (Functor.π_cokernelMapFToMapX₃ _).symm }
  exact (congrArg _ (H.map_id_apply _)).symm.trans (lerayEdge_map_δ adj c
    (TauCeti.cokernelSequence_shortExact (pf.map S.f)) hS ψ n (n + 1) rfl v)

/-- When the comparison `c` of constant sheaves is an isomorphism, the edge map is injective in
degree one: `H¹(C, f_* F) ⟶ H¹(D, F)` is the first map of the five-term exact sequence of the
Leray spectral sequence (Stacks, Lemma 21.14.5 (0732)). -/
lemma lerayEdge_one_injective [IsIso c] [EnoughInjectives (Sheaf K AddCommGrpCat.{w})]
    (F : Sheaf K AddCommGrpCat.{w}) : Function.Injective (lerayEdge adj c F 1) := by
  have := adj.rightAdjoint_preservesLimits
  have := adj.right_adjoint_additive
  let ι := Injective.ι F
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact ι
  have hT := TauCeti.cokernelSequence_shortExact (pf.map S.f)
  have : Mono (pf.cokernelMapFToMapX₃ S) := (pf.shortExact_cokernelMapFToMapX₃ hS).mono_f
  -- Since `f_* I` is injective, every degree-one class is `δ v` for a section `v` of
  -- `f_* I / f_* F`.
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have := subsingleton_H_succ_obj_of_injective adj (Injective.under F) 0
  obtain ⟨v, rfl⟩ := δ_surjective hT 0 1 rfl this x
  rw [lerayEdge_δ_cokernelSequence adj c hS 0 v] at hx
  -- The image of `v` in `H⁰(D, Q)` lifts to `H⁰(D, I) ≅ H⁰(C, f_* I)`, so `v` comes from `f_* I`.
  obtain ⟨z, hz⟩ := (exact_map_δ hS 0 1 rfl _).1 hx
  obtain ⟨z, rfl⟩ := (lerayEdge_zero_bijective adj c _).2 z
  rw [← lerayEdge_naturality] at hz
  obtain rfl : v = H.map (cokernel.π (pf.map S.f)) 0 z :=
    H.map_injective (pf.cokernelMapFToMapX₃ S) (by
      rw [← H.map_comp_apply, Functor.π_cokernelMapFToMapX₃]
      exact ((lerayEdge_zero_bijective adj c _).1 hz).symm)
  exact (exact_map_δ hT 0 1 rfl).apply_apply_eq_zero z

/-- Dimension shifting for the edge map, surjectivity: for a short exact sequence
`0 ⟶ F ⟶ I ⟶ Q ⟶ 0` with `I` injective whose pushforward is short exact, if the edge map of `Q`
is surjective in degree `n`, that of `F` is surjective in degree `n + 1`, as `Hⁿ⁺¹(I) = 0`. -/
lemma lerayEdge_succ_surjective [pf.PreservesZeroMorphisms]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{w})} (hS : S.ShortExact) (hT : (S.map pf).ShortExact)
    [Injective S.X₂] {n : ℕ} (hQ : Function.Surjective (lerayEdge adj c S.X₃ n)) :
    Function.Surjective (lerayEdge adj c S.X₁ (n + 1)) := by
  intro x
  obtain ⟨y, rfl⟩ := longSequence_exact₁ hS x (Subsingleton.elim (α := H S.X₂ (n + 1)) _ _) rfl
  obtain ⟨y, rfl⟩ := hQ y
  exact ⟨H.δ hT n (n + 1) rfl y, lerayEdge_δ adj c hS hT n (n + 1) rfl y⟩

/-- Dimension shifting for the edge map, injectivity: for a short exact sequence
`0 ⟶ F ⟶ I ⟶ Q ⟶ 0` with `I` injective whose pushforward is short exact, if the edge map of `I`
is surjective and that of `Q` injective in degree `n`, the edge map of `F` is injective in degree
`n + 1`, as `Hⁿ⁺¹(C, f_* I) = 0`. -/
lemma lerayEdge_succ_injective [pf.PreservesZeroMorphisms]
    {S : ShortComplex (Sheaf K AddCommGrpCat.{w})} (hS : S.ShortExact) (hT : (S.map pf).ShortExact)
    [Injective S.X₂] {n : ℕ} (hI : Function.Surjective (lerayEdge adj c S.X₂ n))
    (hQ : Function.Injective (lerayEdge adj c S.X₃ n)) :
    Function.Injective (lerayEdge adj c S.X₁ (n + 1)) := by
  have := subsingleton_H_succ_obj_of_injective adj S.X₂ n
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := longSequence_exact₁ hT x
    (Subsingleton.elim (α := H (pf.obj S.X₂) (n + 1)) _ _) rfl
  rw [lerayEdge_δ adj c hS hT] at hx
  obtain ⟨z, hz⟩ := longSequence_exact₃ hS _ rfl hx
  obtain ⟨z, rfl⟩ := hI z
  obtain rfl : H.map (pf.map S.g) n z = y := hQ ((lerayEdge_naturality adj c _ z).trans hz)
  exact congr($((longSequence_exact hT n (n + 1) rfl).zero 1) z)

/-- When the comparison `c` of constant sheaves is an isomorphism and the higher direct images of
`F` vanish in degrees `1, …, n`, the edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` is bijective
(Stacks, Lemma 21.14.6 (0733) when all of them vanish). -/
lemma lerayEdge_bijective_of_isZero_rightDerived [IsIso c]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{w})] [pf.Additive] {F : Sheaf K AddCommGrpCat.{w}}
    {n : ℕ} (hF : ∀ q < n, IsZero ((pf.rightDerived (q + 1)).obj F)) :
    Function.Bijective (lerayEdge adj c F n) := by
  have := adj.rightAdjoint_preservesLimits
  induction n generalizing F with
  | zero => exact lerayEdge_zero_bijective adj c F
  | succ n ih =>
    let S := (EnoughInjectives.presentation F).some.shortComplex
    have hS : S.ShortExact := InjectivePresentation.shortExact_shortComplex _
    have hT := (pf.shortExact_map_iff_isZero_rightDerived_one hS).2 (hF 0 n.succ_pos)
    have hQ := ih fun q hq ↦ (pf.isZero_rightDerived_obj_X₃_iff hS q).2 (hF (q + 1) (by lia))
    have hI := ih fun q _ ↦ pf.isZero_rightDerived_obj_injective_succ q S.X₂
    exact ⟨lerayEdge_succ_injective adj c hS hT hI.2 hQ.1,
      lerayEdge_succ_surjective adj c hS hT hQ.2⟩

/-- When the comparison `c` of constant sheaves is an isomorphism and the higher direct images of
`F` vanish in degrees `1, …, n - 1`, the edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` is injective: in the
Leray spectral sequence, no differential reaches `E₂^{n,0}`. -/
lemma lerayEdge_injective_of_isZero_rightDerived [IsIso c]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{w})] [pf.Additive] {F : Sheaf K AddCommGrpCat.{w}}
    {n : ℕ} (hF : ∀ q, q + 1 < n → IsZero ((pf.rightDerived (q + 1)).obj F)) :
    Function.Injective (lerayEdge adj c F n) := by
  induction n generalizing F with
  | zero => exact (lerayEdge_zero_bijective adj c F).1
  | succ n ih =>
    rcases n with _ | n
    · exact lerayEdge_one_injective adj c F
    have := adj.rightAdjoint_preservesLimits
    let S := (EnoughInjectives.presentation F).some.shortComplex
    have hS : S.ShortExact := InjectivePresentation.shortExact_shortComplex _
    exact lerayEdge_succ_injective adj c hS
      ((pf.shortExact_map_iff_isZero_rightDerived_one hS).2 (hF 0 (by lia)))
      (lerayEdge_bijective_of_isZero_rightDerived adj c
        fun q _ ↦ pf.isZero_rightDerived_obj_injective_succ q S.X₂).2
      (ih fun q hq ↦ (pf.isZero_rightDerived_obj_X₃_iff hS q).2 (hF (q + 1) (by lia)))

/-- When the comparison `c` of constant sheaves is an isomorphism and the pushforward `pf` is
exact, its edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` is bijective in every degree. -/
lemma lerayEdge_bijective [IsIso c] [EnoughInjectives (Sheaf K AddCommGrpCat.{w})]
    [pf.PreservesEpimorphisms] (F : Sheaf K AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective (lerayEdge adj c F n) := by
  have := adj.rightAdjoint_preservesLimits
  have := adj.right_adjoint_additive
  have := Functor.preservesHomology_of_preservesEpis_and_kernels pf
  exact lerayEdge_bijective_of_isZero_rightDerived adj c fun q _ ↦ pf.isZero_rightDerived_succ F q

end Adjunction

/-- **Leray acyclicity for a morphism of sites.** For a morphism of sites given by `u : C ⥤ D`,
with pushforward `f_* = u.sheafPushforwardContinuous` and exact inverse image
`f⁻¹ = u.sheafPullback`, if an abelian sheaf `F` on `D` has no higher direct images,
`Rᵠ f_* F = 0` for `q > 0`, then the edge map `Hⁿ(C, f_* F) ⟶ Hⁿ(D, F)` is bijective in every
degree (Stacks, Lemma 21.14.6 (0733)). -/
theorem lerayEdge_sheafAdjunctionContinuous_bijective
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint] [u.Final]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K)]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{w})] {F : Sheaf K AddCommGrpCat.{w}}
    (hF : ∀ q, IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{w} J K (q + 1)).obj F)) (n : ℕ) :
    Function.Bijective (lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (of (ULift ℤ))).inv F n) :=
  lerayEdge_bijective_of_isZero_rightDerived _ _ fun q _ ↦ hF q

/-- **The edge map in degree zero is the identity on sections.** For a morphism of sites `u` and
a terminal object `T` of `C` whose image `u(T)` is terminal, the edge map
`H⁰(C, f_* F) ⟶ H⁰(D, F)` is the identity of `(f_* F)(T) = F(u(T))` under `Sheaf.H.equiv₀`. -/
theorem equiv₀_lerayEdge_sheafAdjunctionContinuous (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).IsRightAdjoint] [u.Final]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{w} J K)]
    {T : C} (hT : IsTerminal T) (huT : IsTerminal (u.obj T)) (F : Sheaf K AddCommGrpCat.{w})
    (x : H ((u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).obj F) 0) :
    H.equiv₀ F huT (lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{w} J K (of (ULift ℤ))).inv F 0 x) =
      H.equiv₀ _ hT x := by
  rw [lerayEdge_apply, ← H.equiv₀_naturality]
  -- the pulled-back section is the unit at `T` (`equiv₀_pullback_sheafPullback`); its type is
  -- `(f_* f⁻¹ f_* F)(T)`, which is `(f⁻¹ f_* F)(u(T))` only by definition of the pushforward, so
  -- it is applied through `congrArg` rather than rewritten
  refine (congrArg _ (equiv₀_pullback_sheafPullback u hT huT _ x)).trans ?_
  -- the triangle identity `f_* ε ∘ η = 𝟙` at `T`, where `(f_* ε)(T)` is `ε(u(T))`
  have h := congrArg (fun φ ↦ φ.hom.app (Opposite.op T))
    ((u.sheafAdjunctionContinuous AddCommGrpCat.{w} J K).right_triangle_components F)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    NatTrans.comp_app, NatTrans.id_app, Functor.sheafPushforwardContinuous_map_hom_app] at h
  exact ConcreteCategory.congr_hom h (H.equiv₀ _ hT x)

end CategoryTheory.Sheaf.H
