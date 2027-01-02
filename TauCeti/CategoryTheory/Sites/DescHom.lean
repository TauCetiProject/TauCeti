/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.Canonical
import TauCeti.CategoryTheory.Sites.Canonical
import TauCeti.CategoryTheory.Sites.IsSheafFor

/-!
# Descent of homomorphisms to a presheaf of monoids along a quotient

Let `G` be a group object and `H` a monoid object of a cartesian monoidal category with a
Grothendieck topology `J`, and let `q : G ⟶ H` be a homomorphism that generates a covering sieve.
Let `F` be a presheaf of monoids that is separated for `J` and satisfies the sheaf condition for
`q`, for instance a sheaf of groups, and `φ` a homomorphism from the points of `G` to `F`: a family
of monoid homomorphisms `φ_T : G(T) →* F(T)`, natural in `T`. If `φ` kills the kernel of `q`, then
it descends to a homomorphism from the points of `H` to `F`, and in only one way. If the presheaf
represented by `H` is a sheaf, for instance if `J` is subcanonical, the descended homomorphism is

* injective on `T`-points for every `T` exactly when `q` and `φ` have the same kernel (for this it
  is enough that the presheaf represented by `H` is separated);
* bijective on `T`-points for every `T`, so that `H` represents `F`, exactly when moreover every
  section of `F` is locally a value of `φ`.

This is the universal property of the quotient `H = G/N`, by the kernel `N` of `q`, with values in
`F`. The kernel is described by its points, and need not be representable. The homomorphism
`φ` is given on points, and not as a morphism of presheaves of monoids, so that the values of `F`
may lie in a larger universe than the morphisms of the category.

## Main definitions

* `CategoryTheory.Presieve.IsSheafFor.descHom`: the descended homomorphism on `T`-points.

## Main results

* `CategoryTheory.Presieve.IsSheafFor.eq_descHom`: the descended homomorphism is the only natural
  family of maps through which `φ` factors.
* `CategoryTheory.Presieve.IsSheafFor.descHom_injective_iff`: the criterion for injectivity.
* `CategoryTheory.Presieve.IsSheafFor.descHom_bijective_iff`: the criterion for bijectivity.
* `CategoryTheory.Presieve.IsSheafFor.exists_representableBy_iff`: the criterion for `H` to
  represent `F` compatibly with `q` and `φ`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe w v u

namespace CategoryTheory.Presieve.IsSheafFor

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C}
  {F : Cᵒᵖ ⥤ MonCat.{w}} {G H : C} [GrpObj G] [MonObj H] {q : G ⟶ H} [IsMonHom q]
  (hF : Presieve.IsSheafFor (F ⋙ forget MonCat) (Presieve.singleton q))
  (hsep : Presieve.IsSeparated J (F ⋙ forget MonCat))
  (hcov : Sieve.generate (Presieve.singleton q) ∈ J H)
  (φ : ∀ T : C, (T ⟶ G) →* F.obj (op T))
  (hφ : ∀ ⦃T T' : C⦄ (g : T' ⟶ T) (a : T ⟶ G), F.map g.op (φ T a) = φ T' (g ≫ a))
  (hq : ∀ ⦃T : C⦄ (a : T ⟶ G), a ≫ q = 1 → φ T a = 1)

/-! By definition, `F ⋙ forget MonCat` has the same sections and restriction maps as `F`. The proofs
below rely on this, where they apply results on presheaves of types to sections of `F`. -/

include hq in
/-- If `q` kills only points that `φ` kills, then `φ` takes the same value at two points with the
same image under `q`. -/
private lemma apply_eq_of_comp_eq {T : C} {a b : T ⟶ G} (h : a ≫ q = b ≫ q) : φ T a = φ T b :=
  (φ T).div_mem_ker_iff.mp (hq (a / b) ((IsMonHom.monoidHom q T).div_mem_ker_iff.mpr h))

omit [MonObj H] [IsMonHom q] in
include hφ in
private lemma map_apply_id {T : C} (a : T ⟶ G) : F.map a.op (φ G (𝟙 G)) = φ T a := by
  rw [hφ, Category.comp_id]

include hF hφ hq in
/-- The value of `φ` at the universal point of `G` descends to a section over `H`, whose
restrictions to the images of points of `G` are the values of `φ`. -/
private lemma exists_map_comp_eq :
    ∃ d : F.obj (op H), ∀ ⦃T : C⦄ (a : T ⟶ G), F.map (a ≫ q).op d = φ T a := by
  obtain ⟨d, hd, -⟩ := Presieve.isSheafFor_singleton.1 hF (φ G (𝟙 G)) fun a b hab ↦
    ((map_apply_id φ hφ a).trans (apply_eq_of_comp_eq φ hq hab)).trans (map_apply_id φ hφ b).symm
  refine ⟨d, fun T a ↦ ?_⟩
  rw [op_comp, Functor.map_comp_apply, ← map_apply_id φ hφ a]
  exact congrArg (F.map a.op) hd

/-- **The descended homomorphism.** Let `q : G ⟶ H` be a homomorphism that generates a covering
sieve, `F` a separated presheaf of monoids that satisfies the sheaf condition for `q`, and `φ` a
homomorphism from the points of `G` to `F`, natural in the test object, which is trivial on the
kernel of `q`. This is the homomorphism `H(T) →* F(T)` through which `φ` factors. -/
noncomputable def descHom (T : C) : (T ⟶ H) →* F.obj (op T) where
  toFun x := F.map x.op (hF.exists_map_comp_eq φ hφ hq).choose
  map_one' := by
    rw [← MonObj.one_comp q, (hF.exists_map_comp_eq φ hφ hq).choose_spec, map_one]
  map_mul' x y := by
    have hval := (hF.exists_map_comp_eq φ hφ hq).choose_spec
    -- after a cover, `x` and `y` lift to points `a` and `b` of `G`
    refine hsep.eq_of_forall_lift hcov x fun U g a ha ↦
      hsep.eq_of_forall_lift hcov (g ≫ y) fun V g' b hb ↦ ?_
    have hx : (g' ≫ a) ≫ q = (g' ≫ g) ≫ x := by rw [Category.assoc, ha, Category.assoc]
    have hy : b ≫ q = (g' ≫ g) ≫ y := by rw [hb, Category.assoc]
    simp [← Functor.map_comp_apply, ← op_comp, ← Category.assoc, MonObj.comp_mul, ← hx, ← hy,
      ← MonObj.mul_comp, hval]

/-- The descended homomorphism is natural in the test object. -/
theorem map_descHom {T T' : C} (g : T' ⟶ T) (x : T ⟶ H) :
    F.map g.op (hF.descHom hsep hcov φ hφ hq T x) = hF.descHom hsep hcov φ hφ hq T' (g ≫ x) := by
  simp [descHom]

/-- The descended homomorphism sends the image of a point `a` of `G` to `φ(a)`. -/
@[simp]
theorem descHom_comp {T : C} (a : T ⟶ G) :
    hF.descHom hsep hcov φ hφ hq T (a ≫ q) = φ T a := by
  simp only [descHom, MonoidHom.coe_mk, OneHom.coe_mk, (hF.exists_map_comp_eq φ hφ hq).choose_spec]

/-- The descended homomorphism is the only natural family of maps through which `φ` factors. -/
theorem eq_descHom (ψ : ∀ T : C, (T ⟶ H) → F.obj (op T))
    (hψ : ∀ ⦃T T' : C⦄ (g : T' ⟶ T) (x : T ⟶ H), F.map g.op (ψ T x) = ψ T' (g ≫ x))
    (h : ∀ ⦃T : C⦄ (a : T ⟶ G), ψ T (a ≫ q) = φ T a) {T : C} (x : T ⟶ H) :
    ψ T x = hF.descHom hsep hcov φ hφ hq T x :=
  hsep.eq_of_forall_lift hcov x fun _ g a ha ↦ (hψ g x).trans <|
    .trans (by rw [← ha, h, descHom_comp]) (hF.map_descHom hsep hcov φ hφ hq g x).symm

/-- If `q` kills every point that `φ` kills, and the presheaf represented by `H` is separated, for
instance for a subcanonical topology, then the descended homomorphism is injective. -/
theorem descHom_injective (hH : Presieve.IsSeparated J (yoneda.obj H))
    (hq' : ∀ ⦃T : C⦄ (a : T ⟶ G), φ T a = 1 → a ≫ q = 1) (T : C) :
    Function.Injective (hF.descHom hsep hcov φ hφ hq T) := by
  -- the descended homomorphism is the pull-back of its value at the universal point of `H`
  have h {U : C} (x : U ⟶ H) :
      (F ⋙ forget MonCat).map x.op (hF.descHom hsep hcov φ hφ hq H (𝟙 H)) =
        hF.descHom hsep hcov φ hφ hq U x :=
    (hF.map_descHom hsep hcov φ hφ hq x (𝟙 H)).trans (by rw [Category.comp_id])
  intro x y hxy
  refine J.injective_map_op_of_generate_singleton_mem hH hcov _ (fun U a b hab ↦ ?_) T
    ((h x).trans (hxy.trans (h y).symm))
  rw [h, h, descHom_comp, descHom_comp] at hab
  exact (IsMonHom.monoidHom q U).div_mem_ker_iff.mp (hq' (a / b) ((φ U).div_mem_ker_iff.mpr hab))

/-- When the presheaf represented by `H` is separated, for instance for a subcanonical topology, the
descended homomorphism is injective on `T`-points for every `T` exactly when the kernel of `φ`,
which contains the kernel of `q` by assumption, is equal to it. -/
theorem descHom_injective_iff (hH : Presieve.IsSeparated J (yoneda.obj H)) :
    (∀ T : C, Function.Injective (hF.descHom hsep hcov φ hφ hq T)) ↔
      ∀ ⦃T : C⦄ (a : T ⟶ G), φ T a = 1 → a ≫ q = 1 := by
  refine ⟨fun h T a ha ↦ h T ?_, hF.descHom_injective hsep hcov φ hφ hq hH⟩
  rw [descHom_comp, ha, map_one]

include hF hsep hcov hφ in
private lemma exists_representableBy_of_forall_exists (hH : Presieve.IsSheaf J (yoneda.obj H))
    (hker : ∀ ⦃T : C⦄ (a : T ⟶ G), a ≫ q = 1 ↔ φ T a = 1)
    (hloc : ∀ ⦃T : C⦄ (s : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃U : C⦄ (g : U ⟶ T), R g →
      ∃ a : U ⟶ G, φ U a = F.map g.op s) :
    ∃ r : (F ⋙ forget MonCat).RepresentableBy H, ∀ ⦃T : C⦄ (a : T ⟶ G),
      r.homEquiv (a ≫ q) = φ T a := by
  obtain ⟨r, hr⟩ := J.exists_representableBy_of_isSheafFor_singleton hsep hH hcov hF (φ G (𝟙 G))
    (fun T a b ↦ by
      have h : φ T a = φ T b ↔ a ≫ q = b ≫ q := (φ T).div_mem_ker_iff.symm.trans <|
        (hker (a / b)).symm.trans (IsMonHom.monoidHom q T).div_mem_ker_iff
      rwa [← map_apply_id φ hφ a, ← map_apply_id φ hφ b] at h)
    fun T s ↦ by
      obtain ⟨R, hR, h⟩ := hloc s
      refine ⟨R, hR, fun U g hg ↦ ?_⟩
      obtain ⟨a, ha⟩ := h g hg
      exact ⟨a, (map_apply_id φ hφ a).trans ha⟩
  refine ⟨r, fun T a ↦ ?_⟩
  rw [r.homEquiv_comp, hr]
  exact map_apply_id φ hφ a

/-- A representation of `F` by `H` under which `q` corresponds to `φ` is the descended
homomorphism. -/
theorem homEquiv_eq_descHom (r : (F ⋙ forget MonCat).RepresentableBy H)
    (h : ∀ ⦃T : C⦄ (a : T ⟶ G), r.homEquiv (a ≫ q) = φ T a) {T : C} (x : T ⟶ H) :
    r.homEquiv x = hF.descHom hsep hcov φ hφ hq T x :=
  hF.eq_descHom hsep hcov φ hφ hq (fun _ ↦ r.homEquiv)
    (fun _ _ g x ↦ (r.homEquiv_comp g x).symm) h x

/-- **When the quotient represents `F`.** Assume that the presheaf represented by `H` is a sheaf,
for instance that the topology is subcanonical. The descended homomorphism is bijective on
`T`-points for every `T` exactly when `q` and `φ` have the same kernel and every section of `F` is
locally a value of `φ`. -/
theorem descHom_bijective_iff (hH : Presieve.IsSheaf J (yoneda.obj H)) :
    (∀ T : C, Function.Bijective (hF.descHom hsep hcov φ hφ hq T)) ↔
      (∀ ⦃T : C⦄ (a : T ⟶ G), φ T a = 1 → a ≫ q = 1) ∧
      ∀ ⦃T : C⦄ (s : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃U : C⦄ (g : U ⟶ T), R g →
        ∃ a : U ⟶ G, φ U a = F.map g.op s := by
  refine ⟨fun h ↦ ⟨fun T a ha ↦ (h T).1 (by rw [descHom_comp, ha, map_one]), fun T s ↦ ?_⟩,
    fun ⟨hq', hloc⟩ T ↦ ?_⟩
  · -- `s` is the value at a point `x` of `H`, which lifts to `G` on a cover
    obtain ⟨x, rfl⟩ := (h T).2 s
    refine ⟨_, J.pullback_stable x hcov, ?_⟩
    rintro U g ⟨_, a, _, ⟨⟩, ha⟩
    exact ⟨a, by rw [map_descHom, ← ha, descHom_comp]⟩
  · obtain ⟨r, hr⟩ := hF.exists_representableBy_of_forall_exists hsep hcov φ hφ hH
      (fun _ a ↦ ⟨hq a, hq' a⟩) hloc
    exact funext (hF.homEquiv_eq_descHom hsep hcov φ hφ hq r hr (T := T)) ▸ r.homEquiv.bijective

include hF hsep hcov hφ in
/-- **Representability by the quotient.** Assume that the presheaf represented by `H` is a sheaf,
for instance that the topology is subcanonical. The object `H` represents `F` in such a way that `q`
corresponds to `φ`, if and only if `q` and `φ` have the same kernel and every section of `F` is
locally a value of `φ`. -/
theorem exists_representableBy_iff (hH : Presieve.IsSheaf J (yoneda.obj H)) :
    (∃ r : (F ⋙ forget MonCat).RepresentableBy H, ∀ ⦃T : C⦄ (a : T ⟶ G),
        r.homEquiv (a ≫ q) = φ T a) ↔
      (∀ ⦃T : C⦄ (a : T ⟶ G), a ≫ q = 1 ↔ φ T a = 1) ∧
      ∀ ⦃T : C⦄ (s : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃U : C⦄ (g : U ⟶ T), R g →
        ∃ a : U ⟶ G, φ U a = F.map g.op s := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hker, hloc⟩ ↦
    hF.exists_representableBy_of_forall_exists hsep hcov φ hφ hH hker hloc⟩
  have hker ⦃T : C⦄ (a : T ⟶ G) : a ≫ q = 1 ↔ φ T a = 1 := by
    rw [← MonObj.one_comp q, ← r.homEquiv.apply_eq_iff_eq, hr, hr, map_one]
  have hq ⦃T : C⦄ (a : T ⟶ G) := (hker a).1
  refine ⟨hker, ((hF.descHom_bijective_iff hsep hcov φ hφ hq hH).1 fun T ↦ ?_).2⟩
  exact funext (hF.homEquiv_eq_descHom hsep hcov φ hφ hq r hr (T := T)) ▸
    r.homEquiv.bijective

end CategoryTheory.Presieve.IsSheafFor
