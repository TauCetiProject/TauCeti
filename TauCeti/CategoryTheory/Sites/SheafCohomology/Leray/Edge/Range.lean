/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.FiveTerm.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Restriction

/-!
# The range of the Leray edge map

Let `u : C ⥤ D` be a morphism of sites from `(D, K)` to `(C, J)`: a continuous functor with exact
inverse image `f⁻¹ = u.sheafPullback`, direct image `f_* = u.sheafPushforwardContinuous`, and
higher direct images `Rᵠ f_* = u.sheafHigherDirectImage`. Let `T` be a terminal object of `C`
whose image `u(T)` is terminal in `D`, and let `F` be an abelian sheaf on `(D, K)`. This file
proves that a class `ξ ∈ Hⁿ⁺¹(D, F)` lies in the image of the Leray edge map
`Hⁿ⁺¹(C, f_* F) ⟶ Hⁿ⁺¹(D, F)` (`CategoryTheory.Sheaf.H.lerayEdge`) exactly when it becomes zero on
the objects `u(U)` for the members `U ⟶ T` of some `J`-covering sieve of `T`, provided the higher
direct images `Rᵠ f_* F` vanish for `0 < q ≤ n`
(`CategoryTheory.Sheaf.H.mem_range_lerayEdge_iff`). Since the edge map is then injective in degree
`n + 1` (`CategoryTheory.Sheaf.H.lerayEdge_injective_of_isZero_rightDerived`), this identifies
`Hⁿ⁺¹(C, f_* F)` with the classes of `Hⁿ⁺¹(D, F)` that are `J`-locally trivial.

For the comparison `ε` between two topologies `J ≤ K` on one category (`u = 𝟭 C`), this is Stacks,
Cohomology on Sites, Lemma 21.30.5 (0EZC): under `(V_n)`, `Hⁿ⁺¹(ε_* F) ⟶ Hⁿ⁺¹(F)` is injective
with image the classes that become trivial on some `J`-covering. Together with Lemma 21.30.6 it is
the first step of the induction `(V_n) ⇒ (V_{n+1})` of Lemma 21.30.7, which compares the
cohomology of the big fppf and the big étale sites of a scheme (Stacks, Lemma 59.100.6).

The restriction of a class `ξ ∈ Hⁿ(D, F)` to an object `V` of `D` is the class
`CategoryTheory.Sheaf.H.restrict hT F n V ξ` of
`TauCeti/CategoryTheory/Sites/SheafCohomology/Restriction.lean`, through a terminal object of `D`.

The two inclusions are proved separately, by dimension shifting.

* Every class in the image of the edge map is locally trivial, with no vanishing hypothesis
  (`CategoryTheory.Sheaf.H.exists_restrict_lerayEdge_eq_zero`). Embed `F` into an injective `I`
  with quotient `Q`. As `f_* I` is injective, every class of `Hⁿ⁺¹(C, f_* F)` is the image `δ v` of
  a class `v` of the cokernel of `f_* F ⟶ f_* I`, and the edge map of `δ v` is `δ` of the edge map
  of the image of `v` in `Hⁿ(C, f_* Q)` (`CategoryTheory.Sheaf.H.lerayEdge_δ_cokernelSequence`).
  For `n ≥ 1` this reduces the claim to degree `n`. For `n = 0`, a section of the cokernel lifts
  locally to `f_* I`, so its image `y` in `Γ(Q)` lifts to `I` on the objects `u(U)` of a covering,
  where `δ y` vanishes.
* Under the vanishing of `Rᵠ f_* F` for `0 < q ≤ n`, every locally trivial class is in the image
  (`CategoryTheory.Sheaf.H.exists_lerayEdge_eq_of_restrict_eq_zero`). For `n = 0`, write
  `ξ = δ y` with `y ∈ Γ(Q)`. On `u(U)` the class `δ y` vanishes, so `y` lifts to `I`, and the image
  of `y` in the cokernel of `f_* I ⟶ f_* Q` vanishes on `U`. Since the cokernel is a sheaf, the
  image of `y` vanishes, so `ξ` is in the image of the edge map by the exactness of the five-term
  sequence (`CategoryTheory.Sheaf.H.exact_lerayEdge_one_lerayFiveTermCokernelMap`). For `n ≥ 1`,
  `ξ = δ y` with `y ∈ Hⁿ(D, Q)`, and `y` is locally trivial since `Hⁿ(u(U), I) = 0`. The sheaf `Q`
  satisfies the vanishing hypothesis in degrees below `n`, and `R¹ f_* F = 0` makes
  `0 ⟶ f_* F ⟶ f_* I ⟶ f_* Q ⟶ 0` exact, so `ξ` is the edge map of `δ` of a preimage of `y`.

## Main declarations

* `CategoryTheory.Sheaf.H.equiv₀_lerayEdge_sheafAdjunctionContinuous`: in degree zero, the edge map
  of a morphism of sites is the identity on sections over the terminal object.
* `CategoryTheory.Sheaf.H.exists_restrict_lerayEdge_eq_zero`: classes in the image of the edge
  map are locally trivial.
* `CategoryTheory.Sheaf.H.exists_lerayEdge_eq_of_restrict_eq_zero`: locally trivial classes are
  in the image of the edge map.
* `CategoryTheory.Sheaf.H.mem_range_lerayEdge_iff`: Stacks, Lemma 21.30.5.

## References

* [Stacks Project, Lemma 21.30.5](https://stacks.math.columbia.edu/tag/0EZC).
* [Stacks Project, Section 21.30](https://stacks.math.columbia.edu/tag/0EZ1), *Comparing two
  topologies*.
* [Stacks Project, Lemma 21.14.5](https://stacks.math.columbia.edu/tag/0732).
-/

public section

open CategoryTheory Abelian Limits Opposite AddCommGrpCat TauCeti.CategoryTheory

universe w' w₁ w v u₂

namespace CategoryTheory.Sheaf.H

section Edge

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{max w v}] [HasSheafify K AddCommGrpCat.{max w v}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{max w v})] [HasExt.{w'} (Sheaf K AddCommGrpCat.{max w v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).IsRightAdjoint] [u.Final]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{max w v} J K)]
  {T : C} (hT : IsTerminal T) (huT : IsTerminal (u.obj T))

/-- **The edge map in degree zero is the identity on sections.** For a morphism of sites `u` and
a terminal object `T` of `C` whose image `u(T)` is terminal, the edge map
`H⁰(C, f_* F) ⟶ H⁰(D, F)` is the identity of `(f_* F)(T) = F(u(T))` under `Sheaf.H.equiv₀`. -/
theorem equiv₀_lerayEdge_sheafAdjunctionContinuous (F : Sheaf K AddCommGrpCat.{max w v})
    (x : H.{w₁} ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj F) 0) :
    H.equiv₀ F huT (lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{max w v} J K (of (ULift ℤ))).inv F 0 x) =
      H.equiv₀ _ hT x := by
  rw [lerayEdge_apply, ← H.equiv₀_naturality]
  refine (congrArg (ConcreteCategory.hom
    (((u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K).counit.app F).hom.app
      (op (u.obj T)))) (equiv₀_pullback_sheafPullback u hT huT _ x)).trans ?_
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.hom.app (op T))
      ((u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K).right_triangle_components F))
    (H.equiv₀ _ hT x)

include hT in
/-- **Classes in the image of the edge map are locally trivial.** For a morphism of sites `u`
and a terminal object `T` of `C` whose image `u(T)` is terminal, the image under the edge map
`Hⁿ⁺¹(C, f_* F) ⟶ Hⁿ⁺¹(D, F)` of any class vanishes on the objects `u(U)` for the members
`U ⟶ T` of some covering sieve of `T`. -/
theorem exists_restrict_lerayEdge_eq_zero [J.WEqualsLocallyBijective AddCommGrpCat.{max w v}]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{max w v})]
    {F : Sheaf K AddCommGrpCat.{max w v}} {n : ℕ}
    (x : H.{w₁} ((u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K).obj F) (n + 1)) :
    ∃ S ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), S f →
      restrict huT F (n + 1) (u.obj U)
        (lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K)
          (u.sheafPullbackConstantSheafIso AddCommGrpCat.{max w v} J K (of (ULift ℤ))).inv F
          (n + 1) x) = 0 := by
  let pf := u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K
  have := adj.rightAdjoint_preservesLimits.{0, 0}
  induction n generalizing F with
  | zero =>
    let S := (EnoughInjectives.presentation F).some.shortComplex
    have hS : S.ShortExact := InjectivePresentation.shortExact_shortComplex _
    have := hS.mono_f
    have : Injective (pf.obj S.X₂) := Injective.injective_of_adjoint adj S.X₂
    obtain ⟨v, rfl⟩ := δ_surjective (TauCeti.cokernelSequence_shortExact (pf.map S.f)) 0 1 rfl
      inferInstance x
    have : Sheaf.IsLocallySurjective (cokernel.π (pf.map S.f)) :=
      (Sheaf.isLocallySurjective_iff_epi' (φ := cokernel.π (pf.map S.f))).2 inferInstance
    refine ⟨_, Presheaf.imageSieve_mem J (cokernel.π (pf.map S.f)).hom (H.equiv₀ _ hT v),
      fun U f ⟨t, ht⟩ ↦ ?_⟩
    rw [lerayEdge_δ_cokernelSequence adj _ hS 0 v]
    -- `S.X₁` is `F` by definition of the injective presentation, and `0 + 1` is `1`
    change restrict huT S.X₁ 1 (u.obj U) (H.δ hS 0 1 rfl _) = 0
    rw [restrict_δ_zero_eq_zero_iff, equiv₀_lerayEdge_sheafAdjunctionContinuous u hT huT,
      ← H.equiv₀_naturality hT (pf.cokernelMapFToMapX₃ S) v,
      huT.hom_ext (huT.from (u.obj U)) (u.map f)]
    refine ⟨t, ?_⟩
    -- the section `cokernelMapFToMapX₃ (v(T))` of `f_* Q`, restricted to `U`, is the image of the
    -- local lift `t` of `v(T)` to `f_* I`; the sections of `f_* G` over `U` are those of `G` over
    -- `u(U)` by definition of the pushforward
    have hnat := NatTrans.naturality_apply (pf.cokernelMapFToMapX₃ S).hom f.op (H.equiv₀ _ hT v)
    have hπ := congrArg (fun φ ↦ φ.hom.app (op U) t) (Functor.π_cokernelMapFToMapX₃ pf (S := S))
    dsimp only at hπ
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ht] at hπ
    exact hπ.symm.trans hnat
  | succ n ih =>
    let S := (EnoughInjectives.presentation F).some.shortComplex
    have hS : S.ShortExact := InjectivePresentation.shortExact_shortComplex _
    have := hS.mono_f
    have : Injective (pf.obj S.X₂) := Injective.injective_of_adjoint adj S.X₂
    obtain ⟨v, rfl⟩ := δ_surjective (TauCeti.cokernelSequence_shortExact (pf.map S.f)) (n + 1)
      (n + 2) rfl inferInstance x
    obtain ⟨R, hR, h⟩ := ih (H.map (pf.cokernelMapFToMapX₃ S) (n + 1) v)
    refine ⟨R, hR, fun U f hf ↦ ?_⟩
    rw [lerayEdge_δ_cokernelSequence adj _ hS (n + 1) v]
    -- `S.X₁` is `F` by definition of the injective presentation
    change restrict huT S.X₁ (n + 2) (u.obj U) (H.δ hS (n + 1) (n + 2) rfl _) = 0
    rw [restrict_δ, h f hf, Ext.zero_comp]

include hT in
/-- **Locally trivial classes are in the image of the edge map.** For a morphism of sites `u`
and a terminal object `T` of `C` whose image `u(T)` is terminal, if the higher direct images
`Rᵠ f_* F` vanish for `0 < q ≤ n`, every class of `Hⁿ⁺¹(D, F)` that vanishes on the objects
`u(U)` for the members `U ⟶ T` of some covering sieve of `T` is in the image of the edge map
`Hⁿ⁺¹(C, f_* F) ⟶ Hⁿ⁺¹(D, F)`. -/
theorem exists_lerayEdge_eq_of_restrict_eq_zero
    [EnoughInjectives (Sheaf K AddCommGrpCat.{max w v})]
    {F : Sheaf K AddCommGrpCat.{max w v}} {n : ℕ}
    (hF : ∀ q < n, IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{max w v} J K (q + 1)).obj F))
    (ξ : H.{w'} F (n + 1)) {R : Sieve T} (hR : R ∈ J T)
    (hξ : ∀ ⦃U : C⦄ (f : U ⟶ T), R f → restrict huT F (n + 1) (u.obj U) ξ = 0) :
    ∃ x, lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{max w v} J K (of (ULift ℤ))).inv F
      (n + 1) x = ξ := by
  let pf := u.sheafPushforwardContinuous AddCommGrpCat.{max w v} J K
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K
  let c := (u.sheafPullbackConstantSheafIso AddCommGrpCat.{max w v} J K (of (ULift ℤ))).inv
  have := adj.rightAdjoint_preservesLimits.{0, 0}
  have := adj.right_adjoint_additive
  induction n generalizing F with
  | zero =>
    let S := (EnoughInjectives.presentation F).some.shortComplex
    have hS : S.ShortExact := InjectivePresentation.shortExact_shortComplex _
    obtain ⟨y, rfl⟩ := δ_surjective hS 0 1 rfl inferInstance ξ
    obtain ⟨z, rfl⟩ := (lerayEdge_zero_bijective adj c S.X₃).2 y
    refine (exact_lerayEdge_one_lerayFiveTermCokernelMap adj c hS _).1 ?_
    rw [lerayFiveTermCokernelMap_δ, lerayFiveTermAux_lerayEdge]
    apply (H.equiv₀ _ hT).injective
    rw [← H.equiv₀_naturality, map_zero]
    -- the image of the section `z(T)` of `f_* Q` in the cokernel of `f_* I ⟶ f_* Q` vanishes on
    -- the covering `R`, since `z(T)` lifts to `I` on the objects `u(U)`
    refine Sheaf.isSeparated _ _ _ hR _ _ fun U f hf ↦ ?_
    obtain ⟨t, ht⟩ := (restrict_δ_zero_eq_zero_iff huT hS (u.obj U) _).1 (hξ f hf)
    rw [equiv₀_lerayEdge_sheafAdjunctionContinuous u hT huT,
      huT.hom_ext (huT.from (u.obj U)) (u.map f)] at ht
    rw [map_zero, ← NatTrans.naturality_apply (cokernel.π (pf.map S.g)).hom f.op]
    -- restriction along `f` in `f_* Q` is restriction along `u(f)` in `Q`, and
    -- `(f_* g)(U) = g(u(U))`, by definition of the pushforward
    change (cokernel.π (pf.map S.g)).hom.app (op U) (S.X₃.obj.map (u.map f).op _) = 0
    rw [← ht]
    have h0 : ((pf.map S.g ≫ cokernel.π (pf.map S.g)).hom.app (op U)) t = 0 := by
      rw [cokernel.condition]
      rfl
    exact h0
  | succ n ih =>
    let S := (EnoughInjectives.presentation F).some.shortComplex
    have hS : S.ShortExact := InjectivePresentation.shortExact_shortComplex _
    obtain ⟨y, rfl⟩ := δ_surjective hS (n + 1) (n + 2) rfl inferInstance ξ
    -- `y` is locally trivial, since `Hⁿ⁺¹(u(U), I) = 0`
    have hy : ∀ ⦃U : C⦄ (f : U ⟶ T), R f → restrict huT S.X₃ (n + 1) (u.obj U) y = 0 := by
      intro U f hf
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ _ hS _ rfl
        ((restrict_δ huT hS (n + 1) (n + 2) rfl _ y).symm.trans (hξ f hf))
      rw [← hz, Ext.eq_zero_of_injective z, Ext.zero_comp]
    obtain ⟨x, hx⟩ := ih (fun q hq ↦ (pf.isZero_rightDerived_obj_X₃_iff hS q).2
      (hF (q + 1) (by lia))) y hy
    have hT' := (pf.shortExact_map_iff_isZero_rightDerived_one hS).2 (hF 0 (by lia))
    exact ⟨H.δ hT' (n + 1) (n + 2) rfl x, by rw [lerayEdge_δ adj c hS hT', hx]⟩

include hT in
/-- **The image of the edge map is the locally trivial classes** (Stacks, Lemma 21.30.5). For a
morphism of sites `u` and a terminal object `T` of `C` whose image `u(T)` is terminal, if the
higher direct images `Rᵠ f_* F` vanish for `0 < q ≤ n`, a class of `Hⁿ⁺¹(D, F)` is in the image of
the edge map `Hⁿ⁺¹(C, f_* F) ⟶ Hⁿ⁺¹(D, F)` exactly when it vanishes on the objects `u(U)` for the
members `U ⟶ T` of some covering sieve of `T`. Under the same hypothesis the edge map is injective
(`CategoryTheory.Sheaf.H.lerayEdge_injective_of_isZero_rightDerived`). -/
theorem mem_range_lerayEdge_iff [J.WEqualsLocallyBijective AddCommGrpCat.{max w v}]
    [EnoughInjectives (Sheaf K AddCommGrpCat.{max w v})]
    {F : Sheaf K AddCommGrpCat.{max w v}} {n : ℕ}
    (hF : ∀ q < n, IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{max w v} J K (q + 1)).obj F))
    (ξ : H.{w'} F (n + 1)) :
    ξ ∈ (lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{max w v} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{max w v} J K (of (ULift ℤ))).inv F
      (n + 1)).range ↔
      ∃ S ∈ J T, ∀ ⦃U : C⦄ (f : U ⟶ T), S f → restrict huT F (n + 1) (u.obj U) ξ = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact exists_restrict_lerayEdge_eq_zero u hT huT x
  · rintro ⟨S, hS, h⟩
    exact exists_lerayEdge_eq_of_restrict_eq_zero u hT huT hF ξ hS h

end Edge

end CategoryTheory.Sheaf.H
