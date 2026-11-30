/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Grothendieck
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic
public import TauCeti.CategoryTheory.Sites.Sheaf

import Mathlib.Algebra.BigOperators.Pi

/-!
# Kernels, cokernels, and extensions of locally constant sheaves of modules

Let `(C, J)` be a site and `Λ` a ring. A sheaf of `Λ`-modules is locally constant of finite type
if it is locally isomorphic to the constant sheaf on a finitely generated `Λ`-module
(`CategoryTheory.Sheaf.IsLocallyConstantIn J fun M ↦ Module.Finite Λ M`).

The key point is that a morphism between such sheaves is locally constant as well: locally, up to
isomorphisms of its source and target, it is the constant morphism on a linear map of finitely
generated modules (`CategoryTheory.Sheaf.locallyConstantMapSieve`,
`CategoryTheory.Sheaf.IsLocallyConstantIn.locallyConstantMapSieve_mem`). Indeed, a morphism `ψ`
out of a sheaf that is locally constant on `M` is determined, over an object `Y`, by the images of
the constant sections `m : M` over `Y` (`CategoryTheory.Sheaf.hom_app_eq_of_comp_app_eq`); since
`M` is finitely generated, these images are locally constant sections, given by a linear map
`M ⟶ N` (`CategoryTheory.Presheaf.exists_mem_comp_app_eq`). Similarly, a morphism from a constant
sheaf on a finitely generated projective module lifts locally along any epimorphism onto a locally
constant sheaf (`CategoryTheory.Sheaf.exists_mem_overPullback_lift_of_projective`).

Consequently, locally constant sheaves of finite type are closed under kernels and extensions when
`Λ` is left Noetherian (`CategoryTheory.Sheaf.IsLocallyConstantIn.kernel`,
`CategoryTheory.Sheaf.IsLocallyConstantIn.of_shortExact`), and under cokernels when restricting
sheaves to the slices `Over Y` preserves cokernels
(`CategoryTheory.Sheaf.IsLocallyConstantIn.cokernel`).

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.
* The Stacks Project, Section 59.64, Locally constant sheaves.
* The Stacks Project, Section 59.71, Tag 03RZ.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {Λ : Type w} [Ring Λ]

namespace Presheaf

/-- **Morphisms between locally constant presheaves are locally constant.** Let `p : M ⟶ F` and
`q : N ⟶ G` be morphisms from constant presheaves of `Λ`-modules, with `M` finitely generated and
`q` locally bijective. Then every morphism `ψ : F ⟶ G` is locally, over the members of a covering
sieve of `Y`, given on the sections `p m` by a linear map `g : M ⟶ N`. -/
theorem exists_mem_comp_app_eq {M N : ModuleCat.{w} Λ} [Module.Finite Λ M]
    {F G : Cᵒᵖ ⥤ ModuleCat.{w} Λ} (p : (Functor.const Cᵒᵖ).obj M ⟶ F)
    (q : (Functor.const Cᵒᵖ).obj N ⟶ G) [Presheaf.IsLocallySurjective J q]
    [Presheaf.IsLocallyInjective J q] (ψ : F ⟶ G) (Y : C) :
    ∃ R ∈ J Y, ∀ ⦃Z : C⦄ (f : Z ⟶ Y), R f →
      ∃ g : M ⟶ N, p.app (op Z) ≫ ψ.app (op Z) = g ≫ q.app (op Z) := by
  -- `p` composed with `ψ`, as a linear map over every object.
  let L (Z : C) : M →ₗ[Λ] G.obj (op Z) := (p.app (op Z) ≫ ψ.app (op Z)).hom
  have hL {Z : C} (f : Z ⟶ Y) (m : M) : L Z m = G.map f.op (L Y m) := by
    simp only [L, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [← NatTrans.naturality_apply ψ, ← NatTrans.naturality_apply p]
    -- The constant presheaf on `M` maps `f.op` to the identity of `M`.
    simp
  let R : Sieve Y :=
    { arrows Z _ := ∃ g : M ⟶ N, p.app (op Z) ≫ ψ.app (op Z) = g ≫ q.app (op Z)
      downward_closed := by
        rintro Z W - ⟨g, hg⟩ f
        refine ⟨g, ?_⟩
        have h₁ : p.app (op W) = p.app (op Z) ≫ F.map f.op := by simpa using p.naturality f.op
        have h₂ : q.app (op W) = q.app (op Z) ≫ G.map f.op := by simpa using q.naturality f.op
        rw [h₁, Category.assoc, ψ.naturality, reassoc_of% hg, h₂] }
  classical
  refine ⟨R, ?_, fun Z f hf ↦ hf⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Λ) (M := M)
  -- A covering sieve over which the images of the generators are constant sections.
  let S : Sieve Y := s.inf fun m ↦ Presheaf.imageSieve q (L Y m)
  have hS : S ∈ J Y := J.finset_inf_mem fun m _ ↦ Presheaf.imageSieve_mem J q (L Y m)
  refine J.transitive hS R fun Z f hf ↦ ?_
  by_cases hbot : ⊥ ∈ J Z
  · exact J.superset_covering bot_le hbot
  refine J.covering_of_eq_top (Sieve.pullback_eq_top_of_mem R ?_)
  have hinj : Function.Injective (q.app (op Z)).hom :=
    Presheaf.injective_app_of_isLocallyInjective_const J q hbot
  have hrange : LinearMap.range (L Z) ≤ LinearMap.range (q.app (op Z)).hom := by
    rw [LinearMap.range_eq_map, ← hs, Submodule.map_span_le]
    intro m hm
    obtain ⟨n, hn⟩ := Finset.inf_le (f := fun m ↦ Presheaf.imageSieve q (L Y m)) hm f hf
    exact ⟨n, hn.trans (hL f m).symm⟩
  let e := LinearEquiv.ofInjective (q.app (op Z)).hom hinj
  refine ⟨ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ (L Z).codRestrict _ fun m ↦ hrange ⟨m, rfl⟩), ?_⟩
  ext m
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨L Z m, hrange ⟨m, rfl⟩⟩)).symm

private lemma map_app_eq_of_app_eq {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {P₁ P₂ : Dᵒᵖ ⥤ ModuleCat.{w} Λ} (η : P₁ ⟶ P₂)
    [IsLocallyInjective K η] (H : Sheaf K (ModuleCat.{w} Λ)) (α : P₁ ⟶ H.obj)
    {V : D} {y₁ y₂ : P₁.obj (op V)} (hy : η.app (op V) y₁ = η.app (op V) y₂) :
    α.app (op V) y₁ = α.app (op V) y₂ := by
  let H_set := (sheafCompose K (forget (ModuleCat.{w} Λ))).obj H
  have hH_set : Presieve.IsSheaf K H_set.obj :=
    (isSheaf_iff_isSheaf_of_type K _).1 H_set.property
  refine (hH_set.isSeparated _ (equalizerSieve_mem K η y₁ y₂ hy)).ext fun V' k hk ↦ ?_
  have hk' : P₁.map k.op y₁ = P₁.map k.op y₂ := hk
  change H.obj.map k.op (α.app (op V) y₁) = H.obj.map k.op (α.app (op V) y₂)
  rw [← NatTrans.naturality_apply α, ← NatTrans.naturality_apply α, hk']

private lemma descOfIsLocallyBijective_compatible {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {P₁ P₂ : Dᵒᵖ ⥤ ModuleCat.{w} Λ} (η : P₁ ⟶ P₂)
    [IsLocallyInjective K η] (H : Sheaf K (ModuleCat.{w} Λ))
    (α : P₁ ⟶ H.obj) (W : Dᵒᵖ) (x : P₂.obj W) :
    Presieve.FamilyOfElements.Compatible
      (P := ((sheafCompose K (forget (ModuleCat.{w} Λ))).obj H).obj)
      (R := (imageSieve η x).arrows)
      (fun V f hf ↦ (α.app (op V) (localPreimage η x f hf) : H.obj.obj (op V))) := by
  intro V₁ V₂ U g₁ g₂ f₁ f₂ hf₁ hf₂ hg
  change H.obj.map g₁.op (α.app (op V₁) (localPreimage η x f₁ hf₁)) =
    H.obj.map g₂.op (α.app (op V₂) (localPreimage η x f₂ hf₂))
  rw [← NatTrans.naturality_apply α, ← NatTrans.naturality_apply α]
  refine map_app_eq_of_app_eq K η H α ?_
  rw [NatTrans.naturality_apply η, NatTrans.naturality_apply η, app_localPreimage,
    app_localPreimage, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
    ← op_comp, hg]

private noncomputable def descOfIsLocallyBijectiveVal {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {P₁ P₂ : Dᵒᵖ ⥤ ModuleCat.{w} Λ} (η : P₁ ⟶ P₂)
    [IsLocallyInjective K η] [IsLocallySurjective K η] (H : Sheaf K (ModuleCat.{w} Λ))
    (α : P₁ ⟶ H.obj) (W : Dᵒᵖ) (x : P₂.obj W) : H.obj.obj W :=
  let hH_set : Presieve.IsSheaf K ((sheafCompose K (forget (ModuleCat.{w} Λ))).obj H).obj :=
    (isSheaf_iff_isSheaf_of_type K _).1 ((sheafCompose K (forget (ModuleCat.{w} Λ))).obj H).property
  (hH_set _ (imageSieve_mem K η x)).amalgamate
    (fun V f hf ↦ (α.app (op V) (localPreimage η x f hf) : H.obj.obj (op V)))
    (descOfIsLocallyBijective_compatible K η H α W x)

private lemma descOfIsLocallyBijectiveVal_map {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {P₁ P₂ : Dᵒᵖ ⥤ ModuleCat.{w} Λ} (η : P₁ ⟶ P₂)
    [IsLocallyInjective K η] [IsLocallySurjective K η] (H : Sheaf K (ModuleCat.{w} Λ))
    (α : P₁ ⟶ H.obj) (W : Dᵒᵖ) (x : P₂.obj W) {V : D} (f : V ⟶ W.unop)
    (hf : imageSieve η x f) :
    H.obj.map f.op (descOfIsLocallyBijectiveVal K η H α W x) =
      α.app (op V) (localPreimage η x f hf) :=
  let hH_set : Presieve.IsSheaf K ((sheafCompose K (forget (ModuleCat.{w} Λ))).obj H).obj :=
    (isSheaf_iff_isSheaf_of_type K _).1 ((sheafCompose K (forget (ModuleCat.{w} Λ))).obj H).property
  (hH_set _ (imageSieve_mem K η x)).valid_glue
    (descOfIsLocallyBijective_compatible K η H α W x) f hf

/-- Extend a morphism `α : P₁ ⟶ H.obj` into a sheaf `H` along a locally bijective morphism
`η : P₁ ⟶ P₂` of presheaves of `Λ`-modules, without requiring sheafification on the site. -/
private noncomputable def descOfIsLocallyBijective {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {P₁ P₂ : Dᵒᵖ ⥤ ModuleCat.{w} Λ} (η : P₁ ⟶ P₂)
    [IsLocallyInjective K η] [IsLocallySurjective K η] (H : Sheaf K (ModuleCat.{w} Λ))
    (α : P₁ ⟶ H.obj) :
    { β : P₂ ⟶ H.obj // η ≫ β = α } := by
  have hH_set : Presieve.IsSheaf K ((sheafCompose K (forget (ModuleCat.{w} Λ))).obj H).obj :=
    (isSheaf_iff_isSheaf_of_type K _).1 ((sheafCompose K (forget (ModuleCat.{w} Λ))).obj H).property
  let val := descOfIsLocallyBijectiveVal K η H α
  have hval := descOfIsLocallyBijectiveVal_map K η H α
  refine ⟨
    { app W := ModuleCat.ofHom
        { toFun := val W
          map_add' x₁ x₂ := by
            have hS := K.intersection_covering (imageSieve_mem K η x₁)
              (K.intersection_covering (imageSieve_mem K η x₂) (imageSieve_mem K η (x₁ + x₂)))
            refine (hH_set.isSeparated _ hS).ext fun V f ⟨hf₁, hf₂, hf₁₂⟩ ↦ ?_
            change H.obj.map f.op (val W (x₁ + x₂)) = H.obj.map f.op (val W x₁ + val W x₂)
            rw [map_add, hval W (x₁ + x₂) f hf₁₂, hval W x₁ f hf₁, hval W x₂ f hf₂]
            exact (map_app_eq_of_app_eq K η H α (V := V)
              (y₁ := localPreimage η (x₁ + x₂) f hf₁₂)
              (y₂ := localPreimage η x₁ f hf₁ + localPreimage η x₂ f hf₂)
              (by rw [map_add, app_localPreimage, app_localPreimage, app_localPreimage,
                map_add])).trans (map_add _ _ _)
          map_smul' c x := by
            refine (hH_set.isSeparated _ (K.intersection_covering (imageSieve_mem K η x)
              (imageSieve_mem K η (c • x)))).ext fun V f ⟨hf, hfc⟩ ↦ ?_
            change H.obj.map f.op (val W (c • x)) = H.obj.map f.op (c • val W x)
            rw [map_smul, hval W (c • x) f hfc, hval W x f hf]
            exact (map_app_eq_of_app_eq K η H α (V := V)
              (y₁ := localPreimage η (c • x) f hfc) (y₂ := c • localPreimage η x f hf)
              (by rw [map_smul, app_localPreimage, app_localPreimage, map_smul])).trans
              (map_smul _ _ _) }
      naturality {W W'} g := by
        ext x
        refine (hH_set.isSeparated _ (K.intersection_covering (imageSieve_mem K η (P₂.map g x))
          (K.pullback_stable g.unop (imageSieve_mem K η x)))).ext fun V f ⟨hf₁, hf₂⟩ ↦ ?_
        have hf₂' : (imageSieve η x).arrows (f ≫ g.unop) := hf₂
        change H.obj.map f.op (val W' (P₂.map g x)) = H.obj.map f.op (H.obj.map g (val W x))
        conv_lhs => rw [hval W' (P₂.map g x) f hf₁]
        conv_rhs =>
          rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop g, ← op_comp,
            hval W x (f ≫ g.unop) hf₂']
        exact map_app_eq_of_app_eq K η H α (V := V)
          (y₁ := localPreimage η (P₂.map g x) f hf₁) (y₂ := localPreimage η x (f ≫ g.unop) hf₂')
          (by rw [app_localPreimage, app_localPreimage, ← Functor.map_comp_apply,
            ← Quiver.Hom.op_unop g, ← op_comp, Quiver.Hom.unop_op]) },
    by
      ext W y
      refine (hH_set.isSeparated _ (imageSieve_mem K η (η.app W y))).ext fun V f hf ↦ ?_
      change H.obj.map f.op (val W (η.app W y)) = H.obj.map f.op (α.app W y)
      rw [hval W (η.app W y) f hf, ← NatTrans.naturality_apply α]
      exact map_app_eq_of_app_eq K η H α (V := V)
        (y₁ := localPreimage η (η.app W y) f hf) (y₂ := P₁.map f.op y)
        ((app_localPreimage η (η.app W y) f hf).trans (NatTrans.naturality_apply η f.op y).symm)⟩

end Presheaf

namespace Sheaf

section Local

/-- **Morphisms out of locally constant sheaves are determined by constant sections.** Let
`p : M ⟶ F` be a locally surjective morphism from the constant presheaf on a `Λ`-module `M` to a
sheaf `F`, and let `a b : F ⟶ H` be morphisms of sheaves that agree on the sections `p m` over `Y`.
Then `a` and `b` agree over every object mapping to `Y`. -/
theorem hom_app_eq_of_comp_app_eq {M : ModuleCat.{w} Λ} {F H : Sheaf J (ModuleCat.{w} Λ)}
    (p : (Functor.const Cᵒᵖ).obj M ⟶ F.obj) [Presheaf.IsLocallySurjective J p] {a b : F ⟶ H}
    {Y : C} (h : p.app (op Y) ≫ a.hom.app (op Y) = p.app (op Y) ≫ b.hom.app (op Y))
    {W : C} (g : W ⟶ Y) : a.hom.app (op W) = b.hom.app (op W) := by
  ext s
  have := (Presheaf.isLocallySurjective_iff_whisker_forget J p).1 inferInstance
  refine Presheaf.ext_of_isLocallySurjective J (Functor.whiskerRight p (forget _))
    (Z := (sheafCompose J (forget _)).obj H) s fun V f t ht ↦ ?_
  have key (c : F ⟶ H) : H.obj.map f.op (c.hom.app (op W) s) =
      H.obj.map (f ≫ g).op (c.hom.app (op Y) (p.app (op Y) t)) := by
    rw [← NatTrans.naturality_apply c.hom, ← NatTrans.naturality_apply c.hom]
    congr 1
    exact ht.symm.trans (NatTrans.naturality_apply p (f ≫ g).op t)
  have := congr($h t)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact (key a).trans ((congrArg _ this).trans (key b).symm)

end Local

section Constant

variable [HasWeakSheafify J (ModuleCat.{w} Λ)] [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)]

private noncomputable def overConstantSheafAdjInv {Y : C} (M : ModuleCat.{w} Λ)
    (H : Sheaf (J.over Y) (ModuleCat.{w} Λ))
    (α : M ⟶ H.obj.obj (op (Over.mk (𝟙 Y)))) :
    { β : ((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y ⟶ H //
      constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)) ≫ β.hom =
        { app W := α ≫ H.obj.map (Over.mkIdTerminal.from W.unop).op
          naturality {W W'} g := by
            dsimp
            rw [Category.id_comp, Category.assoc, ← Quiver.Hom.op_unop g,
              ← Functor.map_comp, ← op_comp]
            congr 3
            exact Over.mkIdTerminal.hom_ext _ _ } } :=
  let α₀ : (Functor.const (Over Y)ᵒᵖ).obj M ⟶ H.obj :=
    { app W := α ≫ H.obj.map (Over.mkIdTerminal.from W.unop).op
      naturality {W W'} g := by
        dsimp
        rw [Category.id_comp, Category.assoc, ← Quiver.Hom.op_unop g,
          ← Functor.map_comp, ← op_comp]
        congr 3
        exact Over.mkIdTerminal.hom_ext _ _ }
  let res := Presheaf.descOfIsLocallyBijective (J.over Y)
    (constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y))) H α₀
  ⟨⟨res.val⟩, res.property⟩

omit [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)] in
private lemma constToOver_refl_app {Y : C} (M : ModuleCat.{w} Λ) (W : (Over Y)ᵒᵖ) :
    (constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y))).app W =
      (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app (op W.unop.left) := by
  simpa using constToOver_comp_hom_app
    (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)) W

omit [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)] in
private lemma constToOver_refl_naturality {Y : C} {M M' : ModuleCat.{w} Λ} (f : M ⟶ M') :
    f ≫ (constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M').over Y))).app
        (op (Over.mk (𝟙 Y))) =
      (constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y))).app
          (op (Over.mk (𝟙 Y))) ≫
        ((constantSheaf J (ModuleCat.{w} Λ) ⋙ J.overPullback (ModuleCat.{w} Λ) Y).map f).hom.app
          (op (Over.mk (𝟙 Y))) := by
  rw [constToOver_refl_app, constToOver_refl_app]
  have hη := congr_app (toSheafify_naturality J ((Functor.const Cᵒᵖ).map f)) (op Y)
  simp only [constantSheaf, Functor.comp_map, Over.mk_left,
    Functor.sheafPushforwardContinuous_map_hom_app, Over.forget_obj, NatTrans.comp_app,
    Functor.const_map_app] at hη ⊢
  exact hη

/-- On `Over Y`, the functor sending a `Λ`-module `M` to `((constantSheaf J _).obj M).over Y` is
left adjoint to evaluation at the terminal object `Over.mk (𝟙 Y)`, without requiring sheafification
on `J.over Y`. -/
private noncomputable def overConstantSheafAdj (Y : C) :
    constantSheaf J (ModuleCat.{w} Λ) ⋙ J.overPullback (ModuleCat.{w} Λ) Y ⊣
      sheafToPresheaf (J.over Y) (ModuleCat.{w} Λ) ⋙
        (evaluation (Over Y)ᵒᵖ (ModuleCat.{w} Λ)).obj (op (Over.mk (𝟙 Y))) :=
  Adjunction.mkOfHomEquiv
    { homEquiv M H :=
        { toFun β :=
            (constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y))).app
              (op (Over.mk (𝟙 Y))) ≫ β.hom.app (op (Over.mk (𝟙 Y)))
          invFun α := (overConstantSheafAdjInv M H α).val
          left_inv β := by
            ext W : 3
            refine hom_app_eq_of_comp_app_eq (J := J.over Y)
              (constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)))
              (Y := Over.mk (𝟙 Y)) ?_ (Over.mkIdTerminal.from W.unop)
            have h₀ := congr_app (overConstantSheafAdjInv M H
              ((constToOver (Iso.refl _)).app (op (Over.mk (𝟙 Y))) ≫
                β.hom.app (op (Over.mk (𝟙 Y))))).property (op (Over.mk (𝟙 Y)))
            have hid : Over.mkIdTerminal.from (Over.mk (𝟙 Y)) = 𝟙 (Over.mk (𝟙 Y)) :=
              Over.mkIdTerminal.hom_ext _ _
            rw [NatTrans.comp_app] at h₀
            rw [h₀]
            dsimp only
            rw [hid, op_id, Functor.map_id, Category.comp_id]
          right_inv α := by
            have h₀ := congr_app (overConstantSheafAdjInv M H α).property (op (Over.mk (𝟙 Y)))
            have hid : Over.mkIdTerminal.from (Over.mk (𝟙 Y)) = 𝟙 (Over.mk (𝟙 Y)) :=
              Over.mkIdTerminal.hom_ext _ _
            rw [NatTrans.comp_app] at h₀
            dsimp only at h₀ ⊢
            rw [hid, op_id, Functor.map_id, Category.comp_id] at h₀
            exact h₀ }
      homEquiv_naturality_left_symm := by
        intro M M' H f α
        ext W : 3
        refine hom_app_eq_of_comp_app_eq (J := J.over Y)
          (constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)))
          (Y := Over.mk (𝟙 Y)) ?_ (Over.mkIdTerminal.from W.unop)
        have hL := congr_app (overConstantSheafAdjInv M H (f ≫ α)).property (op (Over.mk (𝟙 Y)))
        have hR := congr_app (overConstantSheafAdjInv M' H α).property (op (Over.mk (𝟙 Y)))
        have hid : Over.mkIdTerminal.from (Over.mk (𝟙 Y)) = 𝟙 (Over.mk (𝟙 Y)) :=
          Over.mkIdTerminal.hom_ext _ _
        dsimp only at hL hR
        rw [hid, op_id, Functor.map_id, Category.comp_id] at hL hR
        rw [NatTrans.comp_app] at hL hR
        change (constToOver (Iso.refl _)).app (op (Over.mk (𝟙 Y))) ≫
            (overConstantSheafAdjInv M H (f ≫ α)).val.hom.app (op (Over.mk (𝟙 Y))) =
          (constToOver (Iso.refl _)).app (op (Over.mk (𝟙 Y))) ≫
            (((constantSheaf J _ ⋙ J.overPullback _ Y).map f).hom.app (op (Over.mk (𝟙 Y))) ≫
              (overConstantSheafAdjInv M' H α).val.hom.app (op (Over.mk (𝟙 Y))))
        rw [hL, ← Category.assoc, ← constToOver_refl_naturality f, Category.assoc, hR]
      homEquiv_naturality_right := by
        intro M H H' β γ
        dsimp
        rw [Category.assoc] }

/-- **Morphisms between constant sheaves are locally constant.** Let `φ : F ⟶ G` be a morphism of
sheaves of `Λ`-modules whose restrictions to `Over Y` are isomorphic to the restrictions of the
constant sheaves on `M` and `N`, with `M` finitely generated. Over the members of a covering sieve
of `Y`, `φ` is, up to these isomorphisms, the constant morphism on a linear map `g : M ⟶ N`. -/
theorem exists_mem_overPullback_map_eq_of_iso {F G : Sheaf J (ModuleCat.{w} Λ)} (φ : F ⟶ G)
    {Y : C} {M N : ModuleCat.{w} Λ} [Module.Finite Λ M]
    (eF : F.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)
    (eG : G.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y) :
    ∃ R ∈ J Y, ∀ ⦃Z : C⦄ (f : Z ⟶ Y), R f → ∃ g : M ⟶ N,
      (J.overPullback (ModuleCat.{w} Λ) Z).map φ ≫ (overIsoRestrict eG f).hom =
        (overIsoRestrict eF f).hom ≫
          (J.overPullback (ModuleCat.{w} Λ) Z).map ((constantSheaf J (ModuleCat.{w} Λ)).map g) := by
  -- Over `Y`, `F` and `G` receive locally bijective maps from the constant presheaves.
  obtain ⟨R, hR, hRg⟩ := Presheaf.exists_mem_comp_app_eq (J := J.over Y) (constToOver eF)
    (constToOver eG) ((J.overPullback (ModuleCat.{w} Λ) Y).map φ).hom (Over.mk (𝟙 Y))
  refine ⟨Sieve.overEquiv _ R, hR, fun Z f hf ↦ ?_⟩
  rw [Sieve.overEquiv_iff] at hf
  obtain ⟨g, hg⟩ := hRg _ hf
  refine ⟨g, ?_⟩
  ext W : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    overIsoRestrict_hom_hom_app]
  -- Both sides are determined by their values on the constant sections over `f`.
  refine hom_app_eq_of_comp_app_eq (J := J.over Y) (constToOver eF)
    (a := (J.overPullback (ModuleCat.{w} Λ) Y).map φ ≫ eG.hom)
    (b := eF.hom ≫ (J.overPullback (ModuleCat.{w} Λ) Y).map
      ((constantSheaf J (ModuleCat.{w} Λ)).map g)) ?_
    (Over.homMk W.unop.hom (by simp) : (Over.map f).obj W.unop ⟶ Over.mk (f ≫ 𝟙 Y))
  simp only [Over.mk_hom] at hg
  -- `hg` must rewrite before `constantSheaf` and `Sheaf.over` are unfolded.
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, reassoc_of% hg,
    constToOver_comp_hom_app, constToOver_comp_hom_app_assoc]
  have hη := congr_app (toSheafify_naturality J ((Functor.const Cᵒᵖ).map g)) (op Z)
  simp only [constantSheaf, Functor.comp_map, Over.mk_left,
    Functor.sheafPushforwardContinuous_map_hom_app, Over.forget_obj, NatTrans.comp_app,
    Functor.const_map_app] at hη ⊢
  -- The terms now agree; the stated objects differ by unfolding `Functor.const` and `Sheaf.over`.
  exact hη

omit [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)] in
private lemma overIsoRestrict_inv_toSheafify_const
    {G : Sheaf J (ModuleCat.{w} Λ)} {Y Z : C} {N : ModuleCat.{w} Λ}
    (eG : G.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y) (f : Z ⟶ Y) (n : N) :
    G.obj.map f.op (eG.inv.hom.app (op (Over.mk (𝟙 Y)))
        ((constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y))).app
          (op (Over.mk (𝟙 Y))) n)) =
      (overIsoRestrict eG f).inv.hom.app (op (Over.mk (𝟙 Z)))
        ((constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Z))).app
          (op (Over.mk (𝟙 Z))) n) := by
  let α : (Over.map f).obj (Over.mk (𝟙 Z)) ⟶ Over.mk (𝟙 Y) :=
    Over.homMk (𝟙 Z ≫ f) (Category.comp_id _)
  have h₁ := ConcreteCategory.congr_hom (eG.inv.hom.naturality α.op)
    ((constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y))).app
      (op (Over.mk (𝟙 Y))) n)
  simp only [ConcreteCategory.comp_apply] at h₁
  have h₂ : ((G.over Y).obj.map α.op) (eG.inv.hom.app (op (Over.mk (𝟙 Y)))
      ((constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y))).app
        (op (Over.mk (𝟙 Y))) n)) =
      G.obj.map f.op (eG.inv.hom.app (op (Over.mk (𝟙 Y)))
        ((constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y))).app
          (op (Over.mk (𝟙 Y))) n)) := by
    simp [α]
    rfl
  have hc : (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y).obj.map α.op
      ((constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y))).app
        (op (Over.mk (𝟙 Y))) n) =
      (toSheafify J ((Functor.const Cᵒᵖ).obj N)).app (op Z) n := by
    rw [constToOver_refl_app]
    exact toSheafify_app_const_map_apply J N α.left.op n
  rw [← h₂, ← h₁, hc, overIsoRestrict_inv_hom_app, constToOver_refl_app]
  rfl

/-- Local lifting from a constant sheaf on a finite free module along an epimorphism onto a
sheaf that is constant over `Y`. -/
private theorem exists_mem_overPullback_lift_fin [HasSheafify J (ModuleCat.{w} Λ)]
    {N : ModuleCat.{w} Λ} {a : ℕ}
    {E G : Sheaf J (ModuleCat.{w} Λ)} (g : E ⟶ G) [Epi g]
    {Y : C} (eG : G.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y)
    (πN : ModuleCat.of Λ (Fin a → Λ) ⟶ N) :
    ∃ R ∈ J Y, ∀ ⦃Z : C⦄ (f : Z ⟶ Y), R f →
      ∃ h : ((constantSheaf J (ModuleCat.{w} Λ)).obj (ModuleCat.of Λ (Fin a → Λ))).over Z ⟶
          E.over Z,
        h ≫ (J.overPullback (ModuleCat.{w} Λ) Z).map g ≫ (overIsoRestrict eG f).hom =
          (J.overPullback (ModuleCat.{w} Λ) Z).map
            ((constantSheaf J (ModuleCat.{w} Λ)).map πN) := by
  let F₀ : ModuleCat.{w} Λ := ModuleCat.of Λ (Fin a → Λ)
  let n : Fin a → N := fun k ↦ πN (Pi.single k 1)
  let s₀ (k : Fin a) : G.obj.obj (op Y) :=
    eG.inv.hom.app (op (Over.mk (𝟙 Y)))
      ((constToOver (Iso.refl (((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y))).app
        (op (Over.mk (𝟙 Y))) (n k))
  have hloc : Presheaf.IsLocallySurjective J g.hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := g)).2 inferInstance
  let R := ⨅ k : Fin a, Presheaf.imageSieve g.hom (s₀ k)
  refine ⟨R, J.iInf_mem fun k ↦ Presheaf.imageSieve_mem J g.hom _, fun Z f hf ↦ ?_⟩
  choose s hs using fun k : Fin a ↦ (iInf_le _ k : R ≤ _) _ hf
  let f₀ : F₀ ⟶ (sheafToPresheaf (J.over Z) (ModuleCat.{w} Λ) ⋙
      (evaluation (Over Z)ᵒᵖ (ModuleCat.{w} Λ)).obj (op (Over.mk (𝟙 Z)))).obj (E.over Z) :=
    ModuleCat.ofHom (Fintype.linearCombination Λ (s : Fin a → E.obj.obj (op Z)))
  let h := ((overConstantSheafAdj Z).homEquiv F₀ (E.over Z)).symm f₀
  refine ⟨h, ((overConstantSheafAdj Z).homEquiv F₀ _).injective ?_⟩
  rw [Adjunction.homEquiv_naturality_right]
  dsimp only [h]
  rw [Equiv.apply_symm_apply]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  change ConcreteCategory.hom (f₀ ≫ _) c = ((overConstantSheafAdj Z).homEquiv F₀ _
    ((constantSheaf J _ ⋙ J.overPullback _ Z).map πN)) c
  rw [ConcreteCategory.comp_apply]
  have hmap : ((overConstantSheafAdj Z).homEquiv F₀ _
      ((constantSheaf J _ ⋙ J.overPullback _ Z).map πN)) =
      πN ≫ (constToOver (Iso.refl _)).app (op (Over.mk (𝟙 Z))) := by
    dsimp [overConstantSheafAdj]
    exact (constToOver_refl_naturality πN).symm
  rw [hmap]
  let s' : Fin a → ((sheafToPresheaf (J.over Z) (ModuleCat.{w} Λ) ⋙
      (evaluation (Over Z)ᵒᵖ (ModuleCat.{w} Λ)).obj (op (Over.mk (𝟙 Z)))).obj (E.over Z)) := s
  have hf₀c : f₀ c = ∑ k, c k • s' k := by
    change Fintype.linearCombination Λ s c = _
    exact Fintype.linearCombination_apply Λ s c
  rw [hf₀c, map_sum]
  conv_rhs => rw [pi_eq_sum_univ' c, ConcreteCategory.comp_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, map_smul]
  refine congrArg (c k • ·) ?_
  have he' := congrArg ((overIsoRestrict eG f).hom.hom.app (op (Over.mk (𝟙 Z))))
    ((hs k).trans (overIsoRestrict_inv_toSheafify_const eG f (n k)))
  rw [Sheaf.inv_hom_id_hom_app_apply] at he'
  dsimp only [n] at he'
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, evaluation_obj_obj, Functor.comp_map,
    ObjectProperty.ι_map, evaluation_obj_map, overIsoRestrict_hom_hom_app,
    Functor.sheafPushforwardContinuous_map_hom_app, Over.forget_obj, Over.mk_left]
  rw [overIsoRestrict_hom_hom_app] at he'
  exact he'

/-- **Local lifting from finite projective modules.** Given an epimorphism `g : E ⟶ G` of sheaves
of `Λ`-modules, an isomorphism `eG : G.over Y ≅ (const N).over Y`, and a linear map `πN : F₀ ⟶ N`
from a finitely generated projective `Λ`-module `F₀`, there exists a covering sieve `R ∈ J Y` over
every member of which `πN` lifts along `g` to
`((constantSheaf J _).obj F₀).over Z ⟶ E.over Z`. -/
theorem exists_mem_overPullback_lift_of_projective [HasSheafify J (ModuleCat.{w} Λ)]
    {F₀ N : ModuleCat.{w} Λ} [Module.Projective Λ F₀] [Module.Finite Λ F₀]
    {E G : Sheaf J (ModuleCat.{w} Λ)} (g : E ⟶ G) [Epi g]
    {Y : C} (eG : G.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y)
    (πN : F₀ ⟶ N) :
    ∃ R ∈ J Y, ∀ ⦃Z : C⦄ (f : Z ⟶ Y), R f →
      ∃ h : ((constantSheaf J (ModuleCat.{w} Λ)).obj F₀).over Z ⟶ E.over Z,
        h ≫ (J.overPullback (ModuleCat.{w} Λ) Z).map g ≫ (overIsoRestrict eG f).hom =
          (J.overPullback (ModuleCat.{w} Λ) Z).map
            ((constantSheaf J (ModuleCat.{w} Λ)).map πN) := by
  obtain ⟨a, p, hp⟩ := Module.Finite.exists_fin' Λ F₀
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  obtain ⟨R, hR, hlifts⟩ := exists_mem_overPullback_lift_fin g eG (ModuleCat.ofHom p ≫ πN)
  refine ⟨R, hR, fun Z f hf ↦ ?_⟩
  obtain ⟨h, hh⟩ := hlifts f hf
  refine ⟨(J.overPullback (ModuleCat.{w} Λ) Z).map
      ((constantSheaf J (ModuleCat.{w} Λ)).map (ModuleCat.ofHom s)) ≫ h, ?_⟩
  rw [Category.assoc, hh, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
    ← ModuleCat.ofHom_comp, hs, ModuleCat.ofHom_id, Category.id_comp]

/-- The sieve of morphisms `Y ⟶ X` over which a morphism `φ : F ⟶ G` of sheaves of `Λ`-modules is,
up to isomorphisms of its source and target, the constant morphism on a linear map of finitely
generated `Λ`-modules. -/
def locallyConstantMapSieve {F G : Sheaf J (ModuleCat.{w} Λ)} (φ : F ⟶ G) (X : C) : Sieve X where
  arrows Y _ := ∃ (M N : ModuleCat.{w} Λ) (_ : Module.Finite Λ M) (_ : Module.Finite Λ N)
    (g : M ⟶ N) (eF : F.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)
    (eG : G.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y),
    (J.overPullback (ModuleCat.{w} Λ) Y).map φ ≫ eG.hom =
      eF.hom ≫ (J.overPullback (ModuleCat.{w} Λ) Y).map ((constantSheaf J (ModuleCat.{w} Λ)).map g)
  downward_closed := by
    rintro Y Z - ⟨M, N, hM, hN, g, eF, eG, w⟩ h
    refine ⟨M, N, hM, hN, g, overIsoRestrict eF h, overIsoRestrict eG h, ?_⟩
    ext W : 3
    have := congr_app congr($(w).hom) (op ((Over.map h).obj W.unop))
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      overIsoRestrict_hom_hom_app, Functor.sheafPushforwardContinuous_map_hom_app,
      Over.forget_obj, Over.map_obj_left] at this ⊢
    -- The terms now agree; the stated objects differ by unfolding `Over.map` and `Sheaf.over`.
    exact this

omit [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)] in
@[simp]
lemma locallyConstantMapSieve_apply {F G : Sheaf J (ModuleCat.{w} Λ)} (φ : F ⟶ G) {X Y : C}
    (f : Y ⟶ X) :
    locallyConstantMapSieve φ X f ↔ ∃ (M N : ModuleCat.{w} Λ) (_ : Module.Finite Λ M)
      (_ : Module.Finite Λ N) (g : M ⟶ N)
      (eF : F.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)
      (eG : G.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y),
      (J.overPullback (ModuleCat.{w} Λ) Y).map φ ≫ eG.hom =
        eF.hom ≫ (J.overPullback (ModuleCat.{w} Λ) Y).map
          ((constantSheaf J (ModuleCat.{w} Λ)).map g) :=
  Iff.rfl

omit [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)] in
/-- Whether a morphism is constant over `Y ⟶ X` does not depend on `X`, so these sieves are
stable under pullback. -/
@[simp]
lemma pullback_locallyConstantMapSieve {F G : Sheaf J (ModuleCat.{w} Λ)} (φ : F ⟶ G) {X Z : C}
    (g : Z ⟶ X) : (locallyConstantMapSieve φ X).pullback g = locallyConstantMapSieve φ Z :=
  Sieve.ext fun _ _ ↦ Iff.rfl

/-- **Morphisms of locally constant sheaves are locally constant.** A morphism between sheaves of
`Λ`-modules that are locally constant of finite type is, locally on the site and up to
isomorphisms of its source and target, the constant morphism on a linear map of finitely
generated `Λ`-modules. -/
theorem IsLocallyConstantIn.locallyConstantMapSieve_mem {F G : Sheaf J (ModuleCat.{w} Λ)}
    (hF : F.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M)
    (hG : G.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M) (φ : F ⟶ G)
    (X : C) : locallyConstantMapSieve φ X ∈ J X := by
  refine J.transitive (J.intersection_covering ((isLocallyConstantIn_iff _ F).1 hF X)
    ((isLocallyConstantIn_iff _ G).1 hG X)) _ fun Y f hf ↦ ?_
  obtain ⟨M, hM, ⟨eF⟩⟩ := (locallyConstantSieve_apply _ F f).1 hf.1
  obtain ⟨N, hN, ⟨eG⟩⟩ := (locallyConstantSieve_apply _ G f).1 hf.2
  obtain ⟨R, hR, hRg⟩ := exists_mem_overPullback_map_eq_of_iso φ eF eG
  refine J.superset_covering (fun Z h hh ↦ ?_) hR
  obtain ⟨g, hg⟩ := hRg h hh
  exact ⟨M, N, hM, hN, g, overIsoRestrict eF h, overIsoRestrict eG h, hg⟩

end Constant

section Closure

variable [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)]

/-- **Kernels of locally constant sheaves.** Over a Noetherian ring `Λ`, the kernel of a morphism
between sheaves of `Λ`-modules that are locally constant of finite type is locally constant of
finite type. -/
theorem IsLocallyConstantIn.kernel [HasSheafify J (ModuleCat.{w} Λ)] [IsNoetherianRing Λ]
    {F G : Sheaf J (ModuleCat.{w} Λ)}
    (hF : F.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M)
    (hG : G.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M) (φ : F ⟶ G) :
    (kernel φ).IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M := by
  refine (isLocallyConstantIn_iff _ _).2 fun X ↦
    J.superset_covering (fun Y f hf ↦ ?_) (hF.locallyConstantMapSieve_mem hG φ X)
  obtain ⟨M, N, hM, -, g, eF, eG, w⟩ := hf
  refine (locallyConstantSieve_apply _ _ f).2 ⟨Limits.kernel g,
    Module.Finite.equiv (ModuleCat.kernelIsoKer g).symm.toLinearEquiv,
    ⟨PreservesKernel.iso (J.overPullback (ModuleCat.{w} Λ) Y) φ ≪≫ kernel.mapIso _ _ eF eG w ≪≫
      (PreservesKernel.iso (J.overPullback (ModuleCat.{w} Λ) Y) _).symm ≪≫
      (J.overPullback (ModuleCat.{w} Λ) Y).mapIso
        (PreservesKernel.iso (constantSheaf J (ModuleCat.{w} Λ)) g).symm⟩⟩

/-- **Cokernels of locally constant sheaves.** If restricting sheaves to the slices `Over Y`
preserves cokernels, the cokernel of a morphism between sheaves of `Λ`-modules that are locally
constant of finite type is locally constant of finite type. -/
theorem IsLocallyConstantIn.cokernel [HasWeakSheafify J (ModuleCat.{w} Λ)]
    [∀ Y : C, PreservesColimitsOfShape WalkingParallelPair (J.overPullback (ModuleCat.{w} Λ) Y)]
    {F G : Sheaf J (ModuleCat.{w} Λ)}
    (hF : F.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M)
    (hG : G.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M) (φ : F ⟶ G) :
    (cokernel φ).IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M := by
  -- `constantSheaf` is the constant presheaf functor followed by sheafification, a left adjoint.
  have : (constantSheaf J (ModuleCat.{w} Λ)).PreservesZeroMorphisms :=
    inferInstanceAs (Functor.const Cᵒᵖ ⋙ presheafToSheaf J _).PreservesZeroMorphisms
  refine (isLocallyConstantIn_iff _ _).2 fun X ↦
    J.superset_covering (fun Y f hf ↦ ?_) (hF.locallyConstantMapSieve_mem hG φ X)
  obtain ⟨M, N, -, hN, g, eF, eG, w⟩ := hf
  refine (locallyConstantSieve_apply _ _ f).2 ⟨Limits.cokernel g,
    Module.Finite.equiv (ModuleCat.cokernelIsoRangeQuotient g).symm.toLinearEquiv,
    ⟨PreservesCokernel.iso (J.overPullback (ModuleCat.{w} Λ) Y) φ ≪≫ cokernel.mapIso _ _ eF eG w ≪≫
      (PreservesCokernel.iso (J.overPullback (ModuleCat.{w} Λ) Y) _).symm ≪≫
      (J.overPullback (ModuleCat.{w} Λ) Y).mapIso
        (PreservesCokernel.iso (constantSheaf J (ModuleCat.{w} Λ)) g).symm⟩⟩

end Closure

private noncomputable def overHomRestrict {F G : Sheaf J (ModuleCat.{w} Λ)} {Y Z : C}
    (u : Z ⟶ Y) (φ : F.over Y ⟶ G.over Y) : F.over Z ⟶ G.over Z :=
  (F.pushforwardOverMapIso u).inv ≫
    ((Over.map u).sheafPushforwardContinuous _ (J.over Z) (J.over Y)).map φ ≫
    (G.pushforwardOverMapIso u).hom

private lemma overHomRestrict_hom_app {F G : Sheaf J (ModuleCat.{w} Λ)} {Y Z : C}
    (u : Z ⟶ Y) (φ : F.over Y ⟶ G.over Y) (W : (Over Z)ᵒᵖ) :
    (overHomRestrict u φ).hom.app W = φ.hom.app (op ((Over.map u).obj W.unop)) := by
  simp only [overHomRestrict, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Sheaf.pushforwardOverMapIso_inv_hom_app, Sheaf.pushforwardOverMapIso_hom_hom_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

private lemma overHomRestrict_comp {F G H : Sheaf J (ModuleCat.{w} Λ)} {Y Z : C}
    (u : Z ⟶ Y) (φ : F.over Y ⟶ G.over Y) (ψ : G.over Y ⟶ H.over Y) :
    overHomRestrict u (φ ≫ ψ) = overHomRestrict u φ ≫ overHomRestrict u ψ := by
  ext W : 3
  simp only [overHomRestrict_hom_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rfl

private lemma overHomRestrict_overPullback_map {F G : Sheaf J (ModuleCat.{w} Λ)} {Y Z : C}
    (u : Z ⟶ Y) (φ : F ⟶ G) :
    overHomRestrict u ((J.overPullback (ModuleCat.{w} Λ) Y).map φ) =
      (J.overPullback (ModuleCat.{w} Λ) Z).map φ := by
  ext W : 3
  exact overHomRestrict_hom_app u _ W

private lemma overHomRestrict_iso_hom {F G : Sheaf J (ModuleCat.{w} Λ)} {Y Z : C}
    (u : Z ⟶ Y) (e : F.over Y ≅ G.over Y) :
    overHomRestrict u e.hom = (overIsoRestrict e u).hom := by
  ext W : 3
  exact (overHomRestrict_hom_app u e.hom W).trans (overIsoRestrict_hom_hom_app e u W).symm

private noncomputable def isLimit_kernelFork_outerIso {D : Type*} [Category* D]
    {K : GrothendieckTopology D} {S : ShortComplex (Sheaf K (ModuleCat.{w} Λ))}
    (hS : IsLimit (KernelFork.ofι S.f S.zero))
    {X₁' X₃' : Sheaf K (ModuleCat.{w} Λ)} (e₁ : S.X₁ ≅ X₁') (e₃ : S.X₃ ≅ X₃') :
    IsLimit (KernelFork.ofι (e₁.inv ≫ S.f)
      (show (e₁.inv ≫ S.f) ≫ (S.g ≫ e₃.hom) = 0 by simp)) :=
  Fork.IsLimit.mk _
    (fun s ↦ hS.lift (KernelFork.ofι s.ι (by rw [← cancel_mono e₃.hom]; simp)) ≫ e₁.hom)
    (fun s ↦ by
      dsimp
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact hS.fac (KernelFork.ofι s.ι _) WalkingParallelPair.zero)
    (fun s m hm ↦ by
      rw [← Iso.comp_inv_eq]
      refine hS.hom_ext fun j ↦ ?_
      cases j with
      | zero =>
        simpa [Category.assoc] using
          hm.trans (hS.fac (KernelFork.ofι s.ι _) WalkingParallelPair.zero).symm
      | one => simp [S.zero])

private lemma kernelFork_exact_app {D : Type*} [Category* D] {K : GrothendieckTopology D}
    {S : ShortComplex (Sheaf K (ModuleCat.{w} Λ))}
    (hS : IsLimit (KernelFork.ofι S.f S.zero)) (W : Dᵒᵖ) :
    (S.map (sheafToPresheaf K (ModuleCat.{w} Λ) ⋙
      (evaluation Dᵒᵖ (ModuleCat.{w} Λ)).obj W)).Exact ∧
    Function.Injective (S.f.hom.app W) := by
  let ev := sheafToPresheaf K (ModuleCat.{w} Λ) ⋙ (evaluation Dᵒᵖ (ModuleCat.{w} Λ)).obj W
  have hSW : IsLimit (KernelFork.ofι (ev.map S.f) (S.map ev).zero) :=
    KernelFork.mapIsLimit _ hS ev
  have hmono : Mono (ev.map S.f) := Limits.mono_of_isLimit_fork hSW
  exact ⟨(S.map ev).exact_of_f_is_kernel hSW,
    (ModuleCat.mono_iff_injective (S.f.hom.app W)).1 hmono⟩

private lemma isLocallyInjective_of_kernel {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {S₁ S₂ : ShortComplex (Sheaf K (ModuleCat.{w} Λ))} (ψ : S₁ ⟶ S₂)
    (hS₁ : IsLimit (KernelFork.ofι S₁.f S₁.zero)) (hS₂ : IsLimit (KernelFork.ofι S₂.f S₂.zero))
    [IsIso ψ.τ₁] [IsIso ψ.τ₃] : Presheaf.IsLocallyInjective K ψ.τ₂.hom := by
  refine ⟨fun {W} x₁ x₂ h ↦ ?_⟩
  suffices hx : x₁ - x₂ = 0 from
    (Presheaf.equalizerSieve_eq_top_iff (F := S₁.X₂.obj) x₁ x₂).mpr (sub_eq_zero.mp hx) ▸
      K.top_mem W.unop
  have hx₂ : ψ.τ₂.hom.app W (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
  have hx₃ : ψ.τ₃.hom.app W (S₁.g.hom.app W (x₁ - x₂)) = 0 := by
    have := ConcreteCategory.congr_hom (congr_app (congrArg (·.hom) ψ.comm₂₃) W) (x₁ - x₂)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply] at this
    rw [← this, hx₂, map_zero]
  have hg : S₁.g.hom.app W (x₁ - x₂) = 0 :=
    (ModuleCat.mono_iff_injective (ψ.τ₃.hom.app W)).1 inferInstance (hx₃.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := ((ShortComplex.moduleCat_exact_iff _).1
    (kernelFork_exact_app hS₁ W).1) (x₁ - x₂) hg
  have hy₂ : S₂.f.hom.app W (ψ.τ₁.hom.app W y) = 0 := by
    have := ConcreteCategory.congr_hom (congr_app (congrArg (·.hom) ψ.comm₁₂) W) y
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply] at this
    dsimp at hy
    rw [this, hy, hx₂]
  have hy₁ : ψ.τ₁.hom.app W y = 0 :=
    (kernelFork_exact_app hS₂ W).2 (hy₂.trans (map_zero _).symm)
  have hy0 : y = 0 :=
    (ModuleCat.mono_iff_injective (ψ.τ₁.hom.app W)).1 inferInstance (hy₁.trans (map_zero _).symm)
  rw [← hy, hy0, map_zero]

private lemma isLocallySurjective_of_kernel {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {S₁ S₂ : ShortComplex (Sheaf K (ModuleCat.{w} Λ))} (ψ : S₁ ⟶ S₂)
    (hS₂ : IsLimit (KernelFork.ofι S₂.f S₂.zero))
    (hg₁ : Presheaf.IsLocallySurjective K S₁.g.hom)
    [IsIso ψ.τ₁] [IsIso ψ.τ₃] : Presheaf.IsLocallySurjective K ψ.τ₂.hom := by
  refine ⟨fun {W} z ↦ ?_⟩
  let z₃ : S₁.X₃.obj.obj (op W) := (inv ψ.τ₃).hom.app (op W) (S₂.g.hom.app (op W) z)
  refine K.superset_covering (fun V f hf ↦ ?_) (Presheaf.imageSieve_mem K S₁.g.hom z₃)
  obtain ⟨x, hx⟩ := hf
  let d : S₂.X₂.obj.obj (op V) := S₂.X₂.obj.map f.op z - ψ.τ₂.hom.app (op V) x
  have hd : S₂.g.hom.app (op V) d = 0 := by
    rw [map_sub, NatTrans.naturality_apply S₂.g.hom]
    have h₁ := ConcreteCategory.congr_hom (congr_app (congrArg (·.hom) ψ.comm₂₃) (op V)) x
    have hz₃ : ψ.τ₃.hom.app (op W) z₃ = S₂.g.hom.app (op W) z := by
      simp [z₃]
    have hcomm : ψ.τ₃.hom.app (op V) (S₁.g.hom.app (op V) x) =
        S₂.g.hom.app (op V) (ψ.τ₂.hom.app (op V) x) := by
      simpa using h₁.symm
    rw [← hcomm, hx, NatTrans.naturality_apply ψ.τ₃.hom, hz₃, sub_self]
  obtain ⟨y₂, hy₂⟩ := ((ShortComplex.moduleCat_exact_iff _).1
    (kernelFork_exact_app hS₂ (op V)).1) d hd
  let y₁ : S₁.X₁.obj.obj (op V) := (inv ψ.τ₁).hom.app (op V) y₂
  refine ⟨x + S₁.f.hom.app (op V) y₁, ?_⟩
  have h₁ : ψ.τ₂.hom.app (op V) (S₁.f.hom.app (op V) y₁) =
      S₂.f.hom.app (op V) (ψ.τ₁.hom.app (op V) y₁) := by
    simpa using
      (ConcreteCategory.congr_hom (congr_app (congrArg (·.hom) ψ.comm₁₂) (op V)) y₁).symm
  have hy₁ : ψ.τ₁.hom.app (op V) y₁ = y₂ := by
    simp [y₁]
  change S₂.f.hom.app (op V) y₂ = d at hy₂
  rw [map_add, h₁, hy₁, hy₂, add_sub_cancel]

private lemma isIso_of_kernel_of_isLocallySurjective {D : Type*} [Category* D]
    (K : GrothendieckTopology D) {S₁ S₂ : ShortComplex (Sheaf K (ModuleCat.{w} Λ))} (ψ : S₁ ⟶ S₂)
    (hS₁ : IsLimit (KernelFork.ofι S₁.f S₁.zero)) (hS₂ : IsLimit (KernelFork.ofι S₂.f S₂.zero))
    (hg₁ : Presheaf.IsLocallySurjective K S₁.g.hom)
    [IsIso ψ.τ₁] [IsIso ψ.τ₃] : IsIso ψ.τ₂ := by
  have := isLocallyInjective_of_kernel K ψ hS₁ hS₂
  have := isLocallySurjective_of_kernel K ψ hS₂ hg₁
  exact (Sheaf.isLocallyBijective_iff_isIso ψ.τ₂).1 ⟨inferInstance, inferInstance⟩

section Extensions

variable [J.WEqualsLocallyBijective (ModuleCat.{w} Λ)]

private lemma exists_mem_over_map_eq [HasWeakSheafify J (ModuleCat.{w} Λ)]
    {A₀ B₀ : ModuleCat.{w} Λ} [Module.Finite Λ A₀] {Y : C}
    (ψ : ((constantSheaf J (ModuleCat.{w} Λ)).obj A₀).over Y ⟶
      ((constantSheaf J (ModuleCat.{w} Λ)).obj B₀).over Y) :
    ∃ R ∈ J Y, ∀ ⦃Z : C⦄ (u : Z ⟶ Y), R u → ∃ g : A₀ ⟶ B₀,
      overHomRestrict u ψ =
        (J.overPullback (ModuleCat.{w} Λ) Z).map ((constantSheaf J (ModuleCat.{w} Λ)).map g) := by
  obtain ⟨R, hR, hRg⟩ := Presheaf.exists_mem_comp_app_eq (J := J.over Y)
    (constToOver (Iso.refl _)) (constToOver (Iso.refl _)) ψ.hom (Over.mk (𝟙 Y))
  refine ⟨Sieve.overEquiv _ R, hR, fun Z u hu ↦ ?_⟩
  rw [Sieve.overEquiv_iff] at hu
  obtain ⟨g, hg⟩ := hRg _ hu
  refine ⟨g, ?_⟩
  ext W : 3
  simp only [overHomRestrict_hom_app]
  refine hom_app_eq_of_comp_app_eq (J := J.over Y) (constToOver (Iso.refl _))
    (a := ψ) (b := (J.overPullback (ModuleCat.{w} Λ) Y).map
      ((constantSheaf J (ModuleCat.{w} Λ)).map g)) ?_
    (Over.homMk W.unop.hom (by simp) : (Over.map u).obj W.unop ⟶ Over.mk (u ≫ 𝟙 Y))
  simp only [Over.mk_hom] at hg
  rw [hg, constToOver_refl_app, constToOver_refl_app]
  have hη := congr_app (toSheafify_naturality J ((Functor.const Cᵒᵖ).map g)) (op Z)
  simp only [constantSheaf, Functor.comp_map, Over.mk_left,
    Functor.sheafPushforwardContinuous_map_hom_app, Over.forget_obj, NatTrans.comp_app,
    Functor.const_map_app] at hη ⊢
  exact hη

private theorem isLocallyConstantIn_of_shortExact_of_lift_of_factor
    [HasSheafify J (ModuleCat.{w} Λ)]
    {T : ShortComplex (Sheaf J (ModuleCat.{w} Λ))} (hT : T.ShortExact)
    {Y : C} {M N F₀ : ModuleCat.{w} Λ} [Module.Finite Λ M] [Module.Finite Λ F₀]
    (e₁ : T.X₁.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)
    (e₃ : T.X₃.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y)
    {πN : F₀ ⟶ N} [Epi πN]
    {h : ((constantSheaf J (ModuleCat.{w} Λ)).obj F₀).over Y ⟶ T.X₂.over Y}
    (hhg : h ≫ (J.overPullback (ModuleCat.{w} Λ) Y).map T.g ≫ e₃.hom =
      (J.overPullback (ModuleCat.{w} Λ) Y).map ((constantSheaf J (ModuleCat.{w} Λ)).map πN))
    (gk : kernel πN ⟶ M)
    (hcomm : (J.overPullback (ModuleCat.{w} Λ) Y).map ((constantSheaf J _).map (kernel.ι πN)) ≫ h =
      (J.overPullback (ModuleCat.{w} Λ) Y).map ((constantSheaf J _).map gk) ≫
        e₁.inv ≫ (J.overPullback (ModuleCat.{w} Λ) Y).map T.f) :
    ∃ P : ModuleCat.{w} Λ, Module.Finite Λ P ∧
      Nonempty (T.X₂.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj P).over Y) := by
  have : Module.Finite Λ N :=
    Module.Finite.of_surjective πN.hom ((ModuleCat.epi_iff_surjective πN).1 inferInstance)
  let sq := IsPushout.of_hasPushout (kernel.ι πN) gk
  let S_pres := ShortComplex.mk (kernel.ι πN) πN (kernel.condition πN)
  have hS_pres : S_pres.ShortExact := TauCeti.kernelSequence_shortExact πN
  let T_mod := ShortComplex.mk (pushout.inr (kernel.ι πN) gk)
    (TauCeti.cobaseChangeπ S_pres sq) (by simp)
  have hT_mod : T_mod.ShortExact := TauCeti.shortExact_cobaseChange hS_pres sq
  have hP_fin : Module.Finite Λ (Limits.pushout (C := ModuleCat.{w} Λ) (kernel.ι πN) gk) :=
    Module.Finite.of_exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T_mod).1
      hT_mod.exact) ((ModuleCat.epi_iff_surjective T_mod.g).1 hT_mod.epi_g)
  let L := constantSheaf J (ModuleCat.{w} Λ) ⋙ J.overPullback (ModuleCat.{w} Λ) Y
  have := (overConstantSheafAdj (J := J) (Λ := Λ) Y).isLeftAdjoint
  let sq_sheaf := L.map_isPushout sq
  let Φ : L.obj (pushout (kernel.ι πN) gk) ⟶ T.X₂.over Y := sq_sheaf.desc h _ hcomm
  have hΦ_r : Φ ≫ (J.overPullback _ Y).map T.g ≫ e₃.hom = L.map T_mod.g := by
    refine sq_sheaf.hom_ext ?_ ?_
    · rw [← Category.assoc, sq_sheaf.inl_desc, hhg, ← L.map_comp]
      exact congrArg L.map (TauCeti.inl_cobaseChangeπ S_pres sq).symm
    · rw [← Category.assoc, sq_sheaf.inr_desc, Category.assoc, ← Functor.map_comp_assoc,
        T.zero, Functor.map_zero, zero_comp, comp_zero, ← L.map_comp,
        TauCeti.inr_cobaseChangeπ S_pres sq, L.map_zero]
  let P := J.overPullback (ModuleCat.{w} Λ) Y
  let S₂ : ShortComplex (Sheaf (J.over Y) (ModuleCat.{w} Λ)) :=
    ShortComplex.mk (e₁.inv ≫ (T.map P).f) ((T.map P).g ≫ e₃.hom)
      (by rw [Category.assoc, ← Category.assoc (T.map P).f, (T.map P).zero, zero_comp,
        comp_zero])
  let ψ_sc : T_mod.map L ⟶ S₂ :=
    { τ₁ := 𝟙 _, τ₂ := Φ, τ₃ := 𝟙 _
      comm₁₂ := by dsimp; rw [Category.id_comp]; exact (sq_sheaf.inr_desc h _ hcomm).symm
      comm₂₃ := by dsimp; rw [Category.comp_id]; exact hΦ_r }
  have hS₁ : IsLimit (KernelFork.ofι (T_mod.map L).f (T_mod.map L).zero) :=
    IsLimit.ofIsoLimit (KernelFork.mapIsLimit _ (hT_mod.map_of_exact (constantSheaf J _)).fIsKernel
      P) (Fork.ext (Iso.refl _) (by simp [L, P]))
  have hS₂ : IsLimit (KernelFork.ofι S₂.f S₂.zero) :=
    isLimit_kernelFork_outerIso (S := T.map P) (IsLimit.ofIsoLimit
      (KernelFork.mapIsLimit _ hT.fIsKernel P) (Fork.ext (Iso.refl _) (by simp))) e₁ e₃
  have : Epi ((constantSheaf J (ModuleCat.{w} Λ)).map T_mod.g) :=
    (hT_mod.map_of_exact (constantSheaf J _)).epi_g
  have : Presheaf.IsLocallySurjective J ((constantSheaf J (ModuleCat.{w} Λ)).map T_mod.g).hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := (constantSheaf J _).map T_mod.g)).2 inferInstance
  have hloc_g' : Presheaf.IsLocallySurjective (J.over Y) (T_mod.map L).g.hom :=
    Presheaf.isLocallySurjective_whisker (J.over Y) J (Over.forget Y)
      ((constantSheaf J (ModuleCat.{w} Λ)).map T_mod.g).hom
  have hIsoΦ : IsIso Φ := isIso_of_kernel_of_isLocallySurjective (J.over Y) ψ_sc hS₁ hS₂ hloc_g'
  exact ⟨pushout (kernel.ι πN) gk, hP_fin, ⟨(asIso Φ).symm⟩⟩

private theorem isLocallyConstantIn_of_shortExact_of_lift
    [HasSheafify J (ModuleCat.{w} Λ)] [IsNoetherianRing Λ]
    {T : ShortComplex (Sheaf J (ModuleCat.{w} Λ))} (hT : T.ShortExact)
    {Y : C} {M N F₀ : ModuleCat.{w} Λ} [Module.Finite Λ M] [Module.Finite Λ F₀]
    (e₁ : T.X₁.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj M).over Y)
    (e₃ : T.X₃.over Y ≅ ((constantSheaf J (ModuleCat.{w} Λ)).obj N).over Y)
    {πN : F₀ ⟶ N} [Epi πN]
    {h : ((constantSheaf J (ModuleCat.{w} Λ)).obj F₀).over Y ⟶ T.X₂.over Y}
    (hhg : h ≫ (J.overPullback (ModuleCat.{w} Λ) Y).map T.g ≫ e₃.hom =
      (J.overPullback (ModuleCat.{w} Λ) Y).map ((constantSheaf J (ModuleCat.{w} Λ)).map πN)) :
    T.X₂.locallyConstantSieve (fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M) Y ∈ J Y := by
  have hKfin : Module.Finite Λ (Limits.kernel (C := ModuleCat.{w} Λ) πN) :=
    (ModuleCat.isFG_iff _).1 ((ModuleCat.isFG Λ).prop_of_mono (kernel.ι πN)
      ((ModuleCat.isFG_iff F₀).2 inferInstance))
  have hkh : ((J.overPullback (ModuleCat.{w} Λ) Y).map
      ((constantSheaf J _).map (kernel.ι πN)) ≫ h) ≫
        (J.overPullback (ModuleCat.{w} Λ) Y).map T.g = 0 := by
    rw [← cancel_mono e₃.hom, zero_comp, Category.assoc, Category.assoc, hhg,
      ← Functor.map_comp, ← Functor.map_comp, kernel.condition, Functor.map_zero, Functor.map_zero]
  have hker := KernelFork.mapIsLimit _ hT.fIsKernel (J.overPullback (ModuleCat.{w} Λ) Y)
  let ψ₀ : ((constantSheaf J _).obj (kernel πN)).over Y ⟶ T.X₁.over Y :=
    hker.lift (KernelFork.ofι _ hkh)
  have hψ₀ : ψ₀ ≫ (J.overPullback _ Y).map T.f =
      (J.overPullback _ Y).map ((constantSheaf J _).map (kernel.ι πN)) ≫ h :=
    hker.fac (KernelFork.ofι _ hkh) WalkingParallelPair.zero
  obtain ⟨R, hR, hRgk⟩ := exists_mem_over_map_eq (ψ₀ ≫ e₁.hom)
  refine J.superset_covering (fun Z u hu ↦ ?_) hR
  obtain ⟨gk, hgk⟩ := hRgk u hu
  have hhg_u : overHomRestrict u h ≫ (J.overPullback _ Z).map T.g ≫ (overIsoRestrict e₃ u).hom =
      (J.overPullback _ Z).map ((constantSheaf J _).map πN) := by
    have := congrArg (overHomRestrict u) hhg
    simpa only [overHomRestrict_comp, overHomRestrict_overPullback_map,
      overHomRestrict_iso_hom] using this
  have hcomm_u : (J.overPullback _ Z).map ((constantSheaf J _).map (kernel.ι πN)) ≫
      overHomRestrict u h = (J.overPullback _ Z).map ((constantSheaf J _).map gk) ≫
        (overIsoRestrict e₁ u).inv ≫ (J.overPullback _ Z).map T.f := by
    have h₁ := congrArg (overHomRestrict u) hψ₀
    simp only [overHomRestrict_comp, overHomRestrict_overPullback_map] at h₁
    have h₂ : overHomRestrict u ψ₀ =
        (J.overPullback _ Z).map ((constantSheaf J _).map gk) ≫ (overIsoRestrict e₁ u).inv := by
      have hid : overHomRestrict u e₁.hom ≫ (overIsoRestrict e₁ u).inv = 𝟙 _ := by
        rw [overHomRestrict_iso_hom, Iso.hom_inv_id]
      calc overHomRestrict u ψ₀
          = overHomRestrict u ψ₀ ≫ overHomRestrict u e₁.hom ≫ (overIsoRestrict e₁ u).inv := by
              rw [hid, Category.comp_id]
        _ = (overHomRestrict u (ψ₀ ≫ e₁.hom)) ≫ (overIsoRestrict e₁ u).inv := by
              rw [overHomRestrict_comp, Category.assoc]
        _ = _ := by rw [hgk]
    rw [← h₁, h₂, Category.assoc]
  exact (locallyConstantSieve_apply _ T.X₂ u).2
    (isLocallyConstantIn_of_shortExact_of_lift_of_factor hT
      (overIsoRestrict e₁ u) (overIsoRestrict e₃ u) hhg_u gk hcomm_u)

/-- **Extensions of locally constant sheaves.** Over a left Noetherian ring `Λ`, the middle term
of a short exact sequence of sheaves of `Λ`-modules whose outer terms are locally constant of finite
type is locally constant of finite type. -/
theorem IsLocallyConstantIn.of_shortExact [HasSheafify J (ModuleCat.{w} Λ)] [IsNoetherianRing Λ]
    {T : ShortComplex (Sheaf J (ModuleCat.{w} Λ))} (hT : T.ShortExact)
    (h₁ : T.X₁.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M)
    (h₃ : T.X₃.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M) :
    T.X₂.IsLocallyConstantIn J fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M := by
  refine (isLocallyConstantIn_iff _ _).2 fun X ↦
    J.transitive (J.intersection_covering ((isLocallyConstantIn_iff _ T.X₁).1 h₁ X)
      ((isLocallyConstantIn_iff _ T.X₃).1 h₃ X)) _ fun Y f hf ↦ ?_
  rw [pullback_locallyConstantSieve]
  obtain ⟨M, hM, ⟨e₁⟩⟩ := (locallyConstantSieve_apply _ T.X₁ f).1 hf.1
  obtain ⟨N, hN, ⟨e₃⟩⟩ := (locallyConstantSieve_apply _ T.X₃ f).1 hf.2
  obtain ⟨a, πN_hom, hn⟩ := Module.Finite.exists_fin' Λ N
  let πN : ModuleCat.of Λ (Fin a → Λ) ⟶ N := ModuleCat.ofHom πN_hom
  have : Epi πN := (ModuleCat.epi_iff_surjective πN).2 hn
  have : Epi T.g := hT.epi_g
  obtain ⟨R, hR, hlifts⟩ := exists_mem_overPullback_lift_of_projective T.g e₃ πN
  refine J.transitive hR _ fun Z u hu ↦ ?_
  rw [pullback_locallyConstantSieve]
  obtain ⟨h, hh⟩ := hlifts u hu
  exact isLocallyConstantIn_of_shortExact_of_lift hT
    (overIsoRestrict e₁ u) (overIsoRestrict e₃ u) hh

end Extensions

end Sheaf

end CategoryTheory
