/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Actions of a group object covered by its global sections

Let `G` be a group object of a cartesian monoidal category and let `s : Γ →* (𝟙_ C ⟶ G)` be a
homomorphism from a monoid to the global sections of `G`. An action of `G` on `X` gives a
homomorphism `Γ →* Aut X`, sending `i` to the translation by `s i`.

Suppose that `X` sees `G` as a disjoint union of copies of the terminal object indexed by `Γ`: for
every object `T`, a morphism `G ⊗ T ⟶ X` is the same as a family of morphisms `T ⟶ X` indexed by
`Γ`, by restriction along the sections (`TauCeti.ModObj.SectionsCover`). Then every homomorphism
`Γ →* Aut X` comes from a unique action of `G` (`TauCeti.ModObj.equivMonoidHomAut`).

The condition holds if the category has a dense functor `Y` from a site for which `X` is a sheaf,
the sections cover `G` locally on the site, and distinct sections agree only over objects covered by
the empty sieve (`TauCeti.ModObj.SectionsCover.of_isSheaf`). The main example is a constant group
scheme acting on a Zariski sheaf.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.ModObj

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {Γ : Type w}

/-- The morphism `T ⟶ G ⊗ T` which is constant with value the global section `g` in the first
component. -/
def constLift {G : C} (g : 𝟙_ C ⟶ G) (T : C) : T ⟶ G ⊗ T :=
  lift (toUnit T ≫ g) (𝟙 T)

@[reassoc (attr := simp)]
theorem constLift_fst {G : C} (g : 𝟙_ C ⟶ G) (T : C) : constLift g T ≫ fst G T = toUnit T ≫ g :=
  lift_fst _ _

@[reassoc (attr := simp)]
theorem constLift_snd {G : C} (g : 𝟙_ C ⟶ G) (T : C) : constLift g T ≫ snd G T = 𝟙 T :=
  lift_snd _ _

/-- A point of `G ⊗ T` whose first component is a section factors through that section. -/
theorem eq_comp_constLift {G T U : C} {g : 𝟙_ C ⟶ G} (p : U ⟶ G ⊗ T)
    (hp : p ≫ fst G T = toUnit _ ≫ g) : p = (p ≫ snd G T) ≫ constLift g T := by
  ext
  · simp [hp]
  · simp

/-- The morphism `T ⟶ G ⊗ T` at a global section `g` of `G` is the base change of `g` along the
projection `G ⊗ T ⟶ G`. -/
theorem isPullback_constLift {G : C} (g : 𝟙_ C ⟶ G) (T : C) :
    IsPullback (constLift g T) (toUnit T) (fst G T) g where
  w := constLift_fst g T
  isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ snd G T)
    (fun s ↦ (eq_comp_constLift s.fst
      (s.condition.trans (congrArg (· ≫ g) (toUnit_unique _ _)))).symm)
    (fun _ ↦ toUnit_unique _ _) fun s m hm _ ↦ by
      rw [← hm, Category.assoc, constLift_snd, Category.comp_id]⟩

/-- The global sections `s i` of `G` *cover `G` as seen from `X`* if for every `T`, a morphism
`G ⊗ T ⟶ X` is the same as a family of morphisms `T ⟶ X` indexed by `Γ`, by restriction along the
sections. -/
def SectionsCover {G : C} (s : Γ → (𝟙_ C ⟶ G)) (X : C) : Prop :=
  ∀ T : C, Function.Bijective fun (f : G ⊗ T ⟶ X) (i : Γ) ↦ constLift (s i) T ≫ f

/-- Unfolds `SectionsCover`. -/
theorem sectionsCover_iff {G X : C} {s : Γ → (𝟙_ C ⟶ G)} : SectionsCover s X ↔
    ∀ T : C, Function.Bijective fun (f : G ⊗ T ⟶ X) (i : Γ) ↦ constLift (s i) T ≫ f :=
  Iff.rfl

namespace SectionsCover

variable {G X : C} {s : Γ → (𝟙_ C ⟶ G)} (h : SectionsCover s X)

include h

/-- Morphisms out of `G ⊗ T` agree if they agree on every section. -/
theorem hom_ext {T : C} {f f' : G ⊗ T ⟶ X}
    (hf : ∀ i, constLift (s i) T ≫ f = constLift (s i) T ≫ f') : f = f' :=
  (h T).injective (funext hf)

/-- A family of morphisms `T ⟶ X` indexed by `Γ` comes from a morphism `G ⊗ T ⟶ X`. -/
theorem exists_hom {T : C} (φ : Γ → (T ⟶ X)) :
    ∃ f : G ⊗ T ⟶ X, ∀ i, constLift (s i) T ≫ f = φ i :=
  have ⟨f, hf⟩ := (h T).surjective φ
  ⟨f, congrFun hf⟩

end SectionsCover

section Site

variable {D : Type*} [Category* D] (Y : D ⥤ C) (J : GrothendieckTopology D)

/-- The sieve of morphisms `k` such that a point `g` of `G` is one of the sections `s i` after
restriction along `k`. -/
def sectionsSieve {G : C} (s : Γ → (𝟙_ C ⟶ G)) {U : D} (g : Y.obj U ⟶ G) : Sieve U where
  arrows V k := ∃ i, Y.map k ≫ g = toUnit (Y.obj V) ≫ s i
  downward_closed := by
    rintro V W k ⟨i, hi⟩ l
    exact ⟨i, by rw [Y.map_comp, Category.assoc, hi, comp_toUnit_assoc]⟩

variable {Y J}

@[simp]
theorem mem_sectionsSieve_iff {G : C} {s : Γ → (𝟙_ C ⟶ G)} {U V : D} {g : Y.obj U ⟶ G}
    {k : V ⟶ U} : sectionsSieve Y s g k ↔ ∃ i, Y.map k ≫ g = toUnit (Y.obj V) ≫ s i :=
  Iff.rfl

/-- For a sheaf `X`, a family of morphisms `φ i : T ⟶ X` determines the image in `X` of every point
`p` of `G ⊗ T`: it is the unique point which is the image under `φ i` wherever the first component
of `p` is the section `s i`. -/
private theorem existsUnique_glue {G X T : C} {s : Γ → (𝟙_ C ⟶ G)}
    (hX : Presieve.IsSheaf J (Y.op ⋙ yoneda.obj X))
    (hs : ∀ ⦃U : D⦄ (g : Y.obj U ⟶ G), sectionsSieve Y s g ∈ J U)
    (hd : ∀ ⦃U : D⦄ ⦃i j : Γ⦄, toUnit (Y.obj U) ≫ s i = toUnit (Y.obj U) ≫ s j → i ≠ j → ⊥ ∈ J U)
    (φ : Γ → (T ⟶ X)) {U : D} (p : Y.obj U ⟶ G ⊗ T) :
    ∃! x : Y.obj U ⟶ X, ∀ ⦃V : D⦄ (k : V ⟶ U) (i : Γ),
      Y.map k ≫ p ≫ fst G T = toUnit _ ≫ s i → Y.map k ≫ x = Y.map k ≫ p ≫ snd G T ≫ φ i := by
  let R := sectionsSieve Y s (p ≫ fst G T)
  have hR := hX R (hs _)
  let x : Presieve.FamilyOfElements (Y.op ⋙ yoneda.obj X) R.arrows :=
    fun V k hk ↦ Y.map k ≫ p ≫ snd G T ≫ φ hk.choose
  -- The value of the family does not depend on the choice of the section.
  have hx {V : D} (k : V ⟶ U) (hk : R k) (i : Γ)
      (hi : Y.map k ≫ p ≫ fst G T = toUnit _ ≫ s i) :
      x k hk = Y.map k ≫ p ≫ snd G T ≫ φ i := by
    by_cases hij : hk.choose = i
    · simp only [x, hij]
    · exact (hX ⊥ (hd (hk.choose_spec.symm.trans hi) hij)).isSeparatedFor.ext
        fun _ _ h ↦ h.elim
  have hcomp : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W k l hk
    have h₂ : Y.map (l ≫ k) ≫ p ≫ fst G T = toUnit _ ≫ s hk.choose := by
      generalize hk.choose = i, hk.choose_spec = h₁
      rw [Y.map_comp, Category.assoc, h₁, comp_toUnit_assoc]
    refine (hx _ _ _ h₂).trans ?_
    -- Restriction along `l` in `Y.op ⋙ yoneda.obj X` is precomposition with `Y.map l`.
    simp only [x, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, yoneda_obj_map,
      TypeCat.ofHom_apply, Y.map_comp, Category.assoc]
  obtain ⟨y, hy, hy'⟩ := hR x hcomp
  refine ⟨y, fun V k i hi ↦ (hy k ⟨i, hi⟩).trans (hx k _ i hi), fun z hz ↦ hy' z ?_⟩
  exact fun V k hk ↦ hz k _ hk.choose_spec

/-- **A local criterion for sections to cover.** Let `Y : D ⥤ C` be a dense functor and `J` a
topology on `D` such that `X` is a sheaf for `J`. Suppose that every point `Y U ⟶ G` is locally one
of the sections `s i`, and that if two distinct sections agree over `Y U`, then the empty sieve
covers `U`. Then the sections `s i` cover `G` as seen from `X`. -/
theorem SectionsCover.of_isSheaf [Y.IsDense] {G X : C} {s : Γ → (𝟙_ C ⟶ G)}
    (hX : Presieve.IsSheaf J (Y.op ⋙ yoneda.obj X))
    (hs : ∀ ⦃U : D⦄ (g : Y.obj U ⟶ G), sectionsSieve Y s g ∈ J U)
    (hd : ∀ ⦃U : D⦄ ⦃i j : Γ⦄, toUnit (Y.obj U) ≫ s i = toUnit (Y.obj U) ≫ s j → i ≠ j → ⊥ ∈ J U) :
    SectionsCover s X := by
  intro T
  constructor
  · intro f f' hff
    refine (Presheaf.restrictedYoneda Y).map_injective ?_
    ext U p
    refine (existsUnique_glue hX hs hd (fun i ↦ constLift (s i) T ≫ f) p).unique
      (fun V k i hi ↦ ?_) fun V k i hi ↦ ?_
    · have := eq_comp_constLift (Y.map k ≫ p) (by rwa [Category.assoc])
      calc Y.map k ≫ p ≫ f = (Y.map k ≫ p) ≫ f := (Category.assoc _ _ _).symm
        _ = _ := by rw [this]; simp only [Category.assoc]
    · have := eq_comp_constLift (Y.map k ≫ p) (by rwa [Category.assoc])
      have hff' : constLift (s i) T ≫ f = constLift (s i) T ≫ f' := congrFun hff i
      calc Y.map k ≫ p ≫ f' = (Y.map k ≫ p) ≫ f' := (Category.assoc _ _ _).symm
        _ = _ := by rw [this, hff']; simp only [Category.assoc]
  · intro φ
    choose x hx hx' using fun (U : D) (p : Y.obj U ⟶ G ⊗ T) ↦ existsUnique_glue hX hs hd φ p
    -- The images of the points are natural, hence come from a morphism, since `Y` is dense.
    let F : (Presheaf.restrictedYoneda Y).obj (G ⊗ T) ⟶ (Presheaf.restrictedYoneda Y).obj X :=
      { app U := ↾fun p ↦ x U.unop p
        naturality U V l := by
          ext (p : Y.obj U.unop ⟶ G ⊗ T)
          have h : x V.unop (Y.map l.unop ≫ p) = Y.map l.unop ≫ x U.unop p :=
            (hx' _ _ _ fun W k i hi ↦ by
              simpa using hx U.unop p (k ≫ l.unop) i (by simpa using hi)).symm
          simpa using h }
    obtain ⟨f, hf⟩ := (Presheaf.restrictedYoneda Y).map_surjective F
    refine ⟨f, funext fun i ↦ (Presheaf.restrictedYoneda Y).map_injective ?_⟩
    ext ⟨U⟩ (q : Y.obj U ⟶ T)
    have h₁ : (q ≫ constLift (s i) T) ≫ f = x U (q ≫ constLift (s i) T) := by
      simpa only [F, Presheaf.restrictedYoneda_map_app, TypeCat.ofHom_apply] using
        congrArg (fun a ↦ a.app (.op U) (q ≫ constLift (s i) T)) hf
    have h₂ : x U (q ≫ constLift (s i) T) = q ≫ φ i := by
      simpa using hx U (q ≫ constLift (s i) T) (𝟙 U) i (by simp)
    simpa using (Category.assoc _ _ _).symm.trans (h₁.trans h₂)

end Site

variable [Monoid Γ] {G X : C} [GrpObj G]

/-- The homomorphism `Γ →* Aut X` given by an action of `G` on `X` and a homomorphism from `Γ` to
the global sections of `G`: it sends `i` to the translation by `s i`. -/
noncomputable def monoidHomAut (s : Γ →* (𝟙_ C ⟶ G)) (X : C) [ModObj G X] : Γ →* Aut X :=
  .mk' (fun i ↦ ⟨translation X (s i)⟩) fun i j ↦ by
    rw [map_mul, translation_mul, Aut.ext_iff, Aut.mul_asIso]

/-- The automorphism attached to `i` is `x ↦ s i • x` on points. -/
@[simp]
theorem comp_monoidHomAut_apply_hom (s : Γ →* (𝟙_ C ⟶ G)) (X : C) [ModObj G X] (i : Γ) {T : C}
    (x : T ⟶ X) : x ≫ (monoidHomAut s X i).asIso.hom = (toUnit T ≫ s i) • x :=
  comp_translation_hom x (s i)

/-- The automorphism attached to `i` is `x ↦ s i • x`, as a morphism. -/
theorem monoidHomAut_apply_hom (s : Γ →* (𝟙_ C ⟶ G)) (X : C) [ModObj G X] (i : Γ) :
    (monoidHomAut s X i).asIso.hom = constLift (s i) X ≫ γ[G, X] := by
  rw [← Category.id_comp (monoidHomAut s X i).asIso.hom, comp_monoidHomAut_apply_hom, Hom.smul_def,
    constLift]

variable {s : Γ →* (𝟙_ C ⟶ G)}

section OfMonoidHomAut

variable {a : G ⊗ X ⟶ X} {ρ : Γ →* Aut X}

/-- If `a : G ⊗ X ⟶ X` restricts to `ρ i` on the section `s i`, then on points it is `ρ i` wherever
the first component is `s i`. -/
private theorem lift_comp_eq_of_constLift (ha : ∀ i, constLift (s i) X ≫ a = (ρ i).asIso.hom)
    (i : Γ) {T : C} (x : T ⟶ X) : lift (toUnit T ≫ s i) x ≫ a = x ≫ (ρ i).asIso.hom := by
  rw [← ha, ← Category.assoc]
  congr 1
  ext <;> simp

/-- The unit axiom of the action attached to `ρ`. -/
private theorem one_whiskerRight_comp (ha : ∀ i, constLift (s i) X ≫ a = (ρ i).asIso.hom) :
    η[G] ▷ X ≫ a = (λ_ X).hom := by
  have h₁ : lift (toUnit X ≫ η[G]) (𝟙 X) ≫ a = 𝟙 X := by
    have h₂ := lift_comp_eq_of_constLift ha 1 (𝟙 X)
    rw [map_one, map_one, Hom.one_def, toUnit_unit, Category.id_comp, Category.id_comp] at h₂
    exact h₂
  have h₃ : η[G] ▷ X = (λ_ X).hom ≫ lift (toUnit X ≫ η[G]) (𝟙 X) := by
    ext
    · simp only [whiskerRight_fst, comp_lift, lift_fst, ← Category.assoc]
      congr 1
      exact toUnit_unique _ _
    · simp [leftUnitor_hom]
  rw [h₃, Category.assoc, h₁, Category.comp_id]

/-- The multiplication axiom of the action attached to `ρ`. -/
private theorem mul_whiskerRight_comp (h : SectionsCover s X)
    (ha : ∀ i, constLift (s i) X ≫ a = (ρ i).asIso.hom) :
    μ[G] ▷ X ≫ a = (α_ G G X).hom ≫ G ◁ a ≫ a := by
  rw [← cancel_epi (α_ G G X).inv, Iso.inv_hom_id_assoc]
  -- It suffices to compare the two morphisms at the sections `s i` and `s j`.
  refine h.hom_ext fun i ↦ h.hom_ext fun j ↦ ?_
  have h₁ : constLift (s j) X ≫ constLift (s i) (G ⊗ X) ≫ (α_ G G X).inv ≫ μ[G] ▷ X =
      lift (toUnit X ≫ s (i * j)) (𝟙 X) := by
    have h₀ : constLift (s j) X ≫ constLift (s i) (G ⊗ X) ≫ (α_ G G X).inv =
        lift (lift (toUnit X ≫ s i) (toUnit X ≫ s j)) (𝟙 X) := by
      ext <;> simp [constLift]
    rw [reassoc_of% h₀, lift_whiskerRight, map_mul, Hom.mul_def, comp_lift_assoc]
  have h₂ : constLift (s j) X ≫ constLift (s i) (G ⊗ X) ≫ G ◁ a =
      lift (toUnit X ≫ s i) (ρ j).asIso.hom := by
    ext
    · simp [constLift]
    · simp [ha]
  have h₃ := lift_comp_eq_of_constLift ha (i * j) (𝟙 X)
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, lift_comp_eq_of_constLift ha, map_mul, Category.id_comp,
    Aut.mul_asIso, Iso.trans_hom]

end OfMonoidHomAut

/-- The action attached to a homomorphism `ρ : Γ →* Aut X`, when the sections cover `G` as seen from
`X`: on the section `s i` it is `ρ i`. -/
@[implicit_reducible]
noncomputable def ofMonoidHomAut (h : SectionsCover s X) (ρ : Γ →* Aut X) : ModObj G X where
  smul := (h.exists_hom fun i ↦ (ρ i).asIso.hom).choose
  one_smul := one_whiskerRight_comp (h.exists_hom fun i ↦ (ρ i).asIso.hom).choose_spec
  mul_smul := mul_whiskerRight_comp h (h.exists_hom fun i ↦ (ρ i).asIso.hom).choose_spec

/-- The action attached to `ρ` restricts to `ρ` on the sections. -/
theorem monoidHomAut_ofMonoidHomAut (h : SectionsCover s X) (ρ : Γ →* Aut X) :
    letI := ofMonoidHomAut h ρ
    monoidHomAut s X = ρ := by
  let := ofMonoidHomAut h ρ
  ext i
  rw [monoidHomAut_apply_hom]
  exact (h.exists_hom fun i ↦ (ρ i).asIso.hom).choose_spec i

/-- **Actions as homomorphisms to automorphisms.** If the sections `s i` cover `G` as seen from `X`,
then actions of `G` on `X` correspond to homomorphisms `Γ →* Aut X`, by restriction to the
sections. -/
noncomputable def equivMonoidHomAut (h : SectionsCover s X) : ModObj G X ≃ (Γ →* Aut X) where
  toFun _ := monoidHomAut s X
  invFun ρ := ofMonoidHomAut h ρ
  left_inv m := by
    refine CategoryTheory.ModObj.ext _ _ (h.hom_ext fun i ↦ ?_)
    have h₁ := monoidHomAut_apply_hom s X i
    exact ((h.exists_hom fun i ↦ (monoidHomAut s X i).asIso.hom).choose_spec i).trans h₁
  right_inv ρ := monoidHomAut_ofMonoidHomAut h ρ

@[simp]
theorem equivMonoidHomAut_apply (h : SectionsCover s X) [m : ModObj G X] :
    equivMonoidHomAut h m = monoidHomAut s X :=
  (rfl)

@[simp]
theorem equivMonoidHomAut_symm_apply (h : SectionsCover s X) (ρ : Γ →* Aut X) :
    (equivMonoidHomAut h).symm ρ = ofMonoidHomAut h ρ :=
  (rfl)

end TauCeti.ModObj
