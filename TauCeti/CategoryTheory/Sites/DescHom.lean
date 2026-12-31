/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.Canonical
import TauCeti.CategoryTheory.Sites.Canonical

/-!
# Descent of homomorphisms to a sheaf of groups along a quotient

Let `G` be a group object and `H` a monoid object of a cartesian monoidal category with a
Grothendieck topology `J`, and let `q : G ⟶ H` be a homomorphism that generates a covering sieve.
Let `F` be a sheaf of groups, and `φ` a homomorphism from the points of `G` to `F`: a family of
group homomorphisms `φ_T : G(T) →* F(T)`, natural in `T`. If `φ` kills the kernel of `q`, then it
descends to a homomorphism from the points of `H` to `F`, and in only one way. For a subcanonical
topology the descended homomorphism is

* injective on `T`-points for every `T` exactly when `q` and `φ` have the same kernel;
* bijective on `T`-points for every `T`, so that `H` represents `F`, exactly when moreover every
  section of `F` is locally a value of `φ`.

This is the universal property of the quotient `H = G/N`, by the kernel `N` of `q`, with values in
a sheaf. The kernel is described by its points, and need not be representable. The homomorphism
`φ` is given on points, and not as a morphism of presheaves of groups, so that the values of `F`
may lie in a larger universe than the morphisms of the category.

## Main definitions

* `CategoryTheory.Presieve.IsSheaf.descHom`: the descended homomorphism on `T`-points.

## Main results

* `CategoryTheory.Presieve.IsSheaf.eq_descHom`: the descended homomorphism is the only natural
  family of maps through which `φ` factors.
* `CategoryTheory.Presieve.IsSheaf.descHom_injective_iff`: the criterion for injectivity.
* `CategoryTheory.Presieve.IsSheaf.descHom_bijective_iff`: the criterion for bijectivity.
* `CategoryTheory.Presieve.IsSheaf.exists_representableBy_iff`: the criterion for `H` to represent
  `F` compatibly with `q` and `φ`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe w v u

namespace CategoryTheory.Presieve.IsSheaf

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C}
  {F : Cᵒᵖ ⥤ GrpCat.{w}} (hF : Presieve.IsSheaf J (F ⋙ forget GrpCat)) {G H : C} [GrpObj G]
  [MonObj H] {q : G ⟶ H} [IsMonHom q] (hcov : Sieve.generate (Presieve.singleton q) ∈ J H)
  (φ : ∀ T : C, (T ⟶ G) →* F.obj (op T))
  (hφ : ∀ ⦃T T' : C⦄ (g : T' ⟶ T) (a : T ⟶ G), F.map g.op (φ T a) = φ T' (g ≫ a))
  (hq : ∀ ⦃T : C⦄ (a : T ⟶ G), a ≫ q = 1 → φ T a = 1)

include hq in
/-- If `q` kills only points that `φ` kills, then `φ` takes the same value at two points with the
same image under `q`. -/
private lemma apply_eq_of_comp_eq {T : C} {a b : T ⟶ G} (h : a ≫ q = b ≫ q) : φ T a = φ T b := by
  rw [← div_eq_one, ← map_div]
  refine hq _ ?_
  rw [div_eq_mul_inv, MonObj.mul_comp, h, ← MonObj.mul_comp, mul_inv_cancel, MonObj.one_comp]

omit [MonObj H] [IsMonHom q] in
include hφ in
private lemma map_apply_id {T : C} (a : T ⟶ G) : F.map a.op (φ G (𝟙 G)) = φ T a := by
  rw [hφ, Category.comp_id]

include hF hcov hφ hq in
private lemma exists_map_eq : ∃ d : F.obj (op H), F.map q.op d = φ G (𝟙 G) :=
  (Presieve.isSheafFor_singleton.1 ((Presieve.isSheafFor_iff_generate _).2 (hF _ hcov))
    (φ G (𝟙 G)) fun a b hab ↦ ((map_apply_id φ hφ a).trans
      (apply_eq_of_comp_eq φ hq hab)).trans (map_apply_id φ hφ b).symm).exists

omit [CartesianMonoidalCategory C] [GrpObj G] [MonObj H] [IsMonHom q] in
include hF hcov in
/-- Two sections of `F` agree if they have the same pullback along every morphism on which a given
point of `H` lifts to `G`. -/
private lemma eq_of_forall_lift {T : C} (x : T ⟶ H) {s t : F.obj (op T)}
    (h : ∀ ⦃U : C⦄ (g : U ⟶ T) (a : U ⟶ G), a ≫ q = g ≫ x → F.map g.op s = F.map g.op t) :
    s = t :=
  (hF.isSeparated _ (J.pullback_stable x hcov)).ext fun _ g ⟨_, a, _, ⟨⟩, ha⟩ ↦ h g a ha

/-- **The descended homomorphism.** Let `q : G ⟶ H` be a homomorphism that generates a covering
sieve, `F` a sheaf of groups and `φ` a homomorphism from the points of `G` to `F`, natural in the
test object, which is trivial on the kernel of `q`. This is the homomorphism `H(T) →* F(T)` through
which `φ` factors. -/
noncomputable def descHom (T : C) : (T ⟶ H) →* F.obj (op T) :=
  MonoidHom.mk' (fun x ↦ F.map x.op (hF.exists_map_eq hcov φ hφ hq).choose) fun x y ↦ by
    set d := (hF.exists_map_eq hcov φ hφ hq).choose with hd
    have hval {U : C} (a : U ⟶ G) : F.map (a ≫ q).op d = φ U a := by
      rw [op_comp, Functor.map_comp_apply, hd, (hF.exists_map_eq hcov φ hφ hq).choose_spec,
        map_apply_id φ hφ]
    -- after a cover, `x` and `y` lift to points `a` and `b` of `G`
    refine hF.eq_of_forall_lift hcov x fun U g a ha ↦
      hF.eq_of_forall_lift hcov (g ≫ y) fun V g' b hb ↦ ?_
    have hx : (g' ≫ a) ≫ q = (g' ≫ g) ≫ x := by rw [Category.assoc, ha, Category.assoc]
    have hy : b ≫ q = (g' ≫ g) ≫ y := by rw [hb, Category.assoc]
    simp only [← Functor.map_comp_apply, ← op_comp, map_mul]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, MonObj.comp_mul, ← hx, ← hy,
      ← MonObj.mul_comp, hval, hval, hval, map_mul]

/-- The descended homomorphism is natural in the test object. -/
theorem map_descHom {T T' : C} (g : T' ⟶ T) (x : T ⟶ H) :
    F.map g.op (hF.descHom hcov φ hφ hq T x) = hF.descHom hcov φ hφ hq T' (g ≫ x) := by
  simp [descHom]

/-- The descended homomorphism sends the image of a point `a` of `G` to `φ(a)`. -/
@[simp]
theorem descHom_comp {T : C} (a : T ⟶ G) :
    hF.descHom hcov φ hφ hq T (a ≫ q) = φ T a := by
  simp [descHom, (hF.exists_map_eq hcov φ hφ hq).choose_spec, map_apply_id φ hφ]

/-- The descended homomorphism is the only natural family of maps through which `φ` factors. -/
theorem eq_descHom (ψ : ∀ T : C, (T ⟶ H) → F.obj (op T))
    (hψ : ∀ ⦃T T' : C⦄ (g : T' ⟶ T) (x : T ⟶ H), F.map g.op (ψ T x) = ψ T' (g ≫ x))
    (h : ∀ ⦃T : C⦄ (a : T ⟶ G), ψ T (a ≫ q) = φ T a) {T : C} (x : T ⟶ H) :
    ψ T x = hF.descHom hcov φ hφ hq T x :=
  hF.eq_of_forall_lift hcov x fun U g a ha ↦ by rw [hψ, map_descHom, ← ha, h, descHom_comp]

variable [J.Subcanonical]

/-- If `q` kills every point that `φ` kills, the descended homomorphism is injective. -/
theorem descHom_injective (hq' : ∀ ⦃T : C⦄ (a : T ⟶ G), φ T a = 1 → a ≫ q = 1) (T : C) :
    Function.Injective (hF.descHom hcov φ hφ hq T) := by
  intro x y hxy
  -- after a cover, `x` and `y` lift to points `a` and `b` of `G`, and `φ(a) = φ(b)`
  refine J.hom_ext_of_mem (J.intersection_covering (J.pullback_stable x hcov)
    (J.pullback_stable y hcov)) ?_
  rintro U g ⟨⟨_, a, _, ⟨⟩, ha⟩, ⟨_, b, _, ⟨⟩, hb⟩⟩
  have hab : φ U a = φ U b := by
    rw [← hF.descHom_comp hcov φ hφ hq a, ← hF.descHom_comp hcov φ hφ hq b, ha, hb,
      ← map_descHom, hxy, map_descHom]
  have h := hq' (a / b) (by rw [map_div, hab, div_self'])
  rw [← ha, ← hb, ← div_mul_cancel a b, MonObj.mul_comp, h, _root_.one_mul]

/-- The descended homomorphism is injective on `T`-points for every `T` exactly when the kernel of
`φ`, which contains the kernel of `q` by assumption, is equal to it. -/
theorem descHom_injective_iff :
    (∀ T : C, Function.Injective (hF.descHom hcov φ hφ hq T)) ↔
      ∀ ⦃T : C⦄ (a : T ⟶ G), φ T a = 1 → a ≫ q = 1 := by
  refine ⟨fun h T a ha ↦ h T ?_, hF.descHom_injective hcov φ hφ hq⟩
  rw [descHom_comp, ha, map_one]

include hF hcov hφ in
private lemma exists_representableBy_of_forall_exists
    (hker : ∀ ⦃T : C⦄ (a : T ⟶ G), a ≫ q = 1 ↔ φ T a = 1)
    (hloc : ∀ ⦃T : C⦄ (s : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃U : C⦄ (g : U ⟶ T), R g →
      ∃ a : U ⟶ G, φ U a = F.map g.op s) :
    ∃ r : (F ⋙ forget GrpCat).RepresentableBy H, ∀ ⦃T : C⦄ (a : T ⟶ G),
      r.homEquiv (a ≫ q) = φ T a := by
  have hq ⦃T : C⦄ (a : T ⟶ G) := (hker a).1
  have hinj := hF.descHom_injective hcov φ hφ hq fun _ a ↦ (hker a).2
  obtain ⟨r, hr⟩ := J.exists_representableBy_of_isSheafFor_singleton hF.isSeparated hcov
    ((Presieve.isSheafFor_iff_generate _).2 (hF _ hcov)) (φ G (𝟙 G))
    (fun T a b ↦ by
      have h (c : T ⟶ G) : (F ⋙ forget GrpCat).map c.op (φ G (𝟙 G)) =
        hF.descHom hcov φ hφ hq T (c ≫ q) := by
          rw [descHom_comp]
          exact map_apply_id φ hφ c
      rw [h, h, (hinj T).eq_iff])
    fun T s ↦ by
      obtain ⟨R, hR, h⟩ := hloc s
      refine ⟨R, hR, fun U g hg ↦ ?_⟩
      obtain ⟨a, ha⟩ := h g hg
      exact ⟨a, (map_apply_id φ hφ a).trans ha⟩
  refine ⟨r, fun T a ↦ ?_⟩
  rw [r.homEquiv_comp, hr]
  exact map_apply_id φ hφ a

omit [J.Subcanonical] in
/-- A representation of `F` by `H` under which `q` corresponds to `φ` is the descended
homomorphism. -/
theorem homEquiv_eq_descHom (r : (F ⋙ forget GrpCat).RepresentableBy H)
    (h : ∀ ⦃T : C⦄ (a : T ⟶ G), r.homEquiv (a ≫ q) = φ T a) {T : C} (x : T ⟶ H) :
    r.homEquiv x = hF.descHom hcov φ hφ hq T x :=
  hF.eq_descHom hcov φ hφ hq (fun _ ↦ r.homEquiv) (fun _ _ g x ↦ (r.homEquiv_comp g x).symm) h x

/-- **When the quotient is the sheaf.** The descended homomorphism is bijective on `T`-points for
every `T` exactly when `q` and `φ` have the same kernel and every section of `F` is locally a value
of `φ`. -/
theorem descHom_bijective_iff :
    (∀ T : C, Function.Bijective (hF.descHom hcov φ hφ hq T)) ↔
      (∀ ⦃T : C⦄ (a : T ⟶ G), φ T a = 1 → a ≫ q = 1) ∧
      ∀ ⦃T : C⦄ (s : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃U : C⦄ (g : U ⟶ T), R g →
        ∃ a : U ⟶ G, φ U a = F.map g.op s := by
  refine ⟨fun h ↦ ⟨(hF.descHom_injective_iff hcov φ hφ hq).1 fun T ↦ (h T).1, fun T s ↦ ?_⟩,
    fun ⟨hq', hloc⟩ T ↦ ?_⟩
  · -- `s` is the value at a point `x` of `H`, which lifts to `G` on a cover
    obtain ⟨x, rfl⟩ := (h T).2 s
    refine ⟨_, J.pullback_stable x hcov, ?_⟩
    rintro U g ⟨_, a, _, ⟨⟩, ha⟩
    exact ⟨a, by rw [map_descHom, ← ha, descHom_comp]⟩
  · obtain ⟨r, hr⟩ := hF.exists_representableBy_of_forall_exists hcov φ hφ
      (fun _ a ↦ ⟨hq a, hq' a⟩) hloc
    exact funext (hF.homEquiv_eq_descHom hcov φ hφ hq r hr (T := T)) ▸ r.homEquiv.bijective

include hF hcov hφ in
/-- **Representability by the quotient.** The object `H` represents `F` in such a way that `q`
corresponds to `φ`, if and only if `q` and `φ` have the same kernel and every section of `F` is
locally a value of `φ`. -/
theorem exists_representableBy_iff :
    (∃ r : (F ⋙ forget GrpCat).RepresentableBy H, ∀ ⦃T : C⦄ (a : T ⟶ G),
        r.homEquiv (a ≫ q) = φ T a) ↔
      (∀ ⦃T : C⦄ (a : T ⟶ G), a ≫ q = 1 ↔ φ T a = 1) ∧
      ∀ ⦃T : C⦄ (s : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃U : C⦄ (g : U ⟶ T), R g →
        ∃ a : U ⟶ G, φ U a = F.map g.op s := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hker, hloc⟩ ↦
    hF.exists_representableBy_of_forall_exists hcov φ hφ hker hloc⟩
  have hker ⦃T : C⦄ (a : T ⟶ G) : a ≫ q = 1 ↔ φ T a = 1 := by
    rw [← MonObj.one_comp q, ← r.homEquiv.apply_eq_iff_eq, hr, hr, map_one]
  refine ⟨hker, ((hF.descHom_bijective_iff hcov φ hφ fun _ a ↦ (hker a).1).1 fun T ↦ ?_).2⟩
  exact funext (hF.homEquiv_eq_descHom hcov φ hφ (fun _ a ↦ (hker a).1) r hr (T := T)) ▸
    r.homEquiv.bijective

end CategoryTheory.Presieve.IsSheaf
