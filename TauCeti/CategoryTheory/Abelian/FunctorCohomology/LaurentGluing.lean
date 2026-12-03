/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import TauCeti.Algebra.MonoidAlgebra.LaurentGluing

/-!
# Functorial Laurent gluing of two positive-cone discs

For a commutative ring `R` and a linearly ordered additive commutative group `G` with nonnegative
cone `G₊ = AddSubmonoid.nonneg G`, gluing two copies of the disc `Spec R[G₊]` along the torus
`Spec R[G]` via `Tᵃ ↦ T⁻ᵃ` and `Tᵃ ↦ Tᵃ` produces a natural morphism of free abelian functors
`ℤ[Hom(ψ(R[G]), F -) ⊔ Hom(ψ(R), F -)] ⟶ ℤ[Hom(ψ(R[G₊]), F -) ⊔ Hom(ψ(R[G₊]), F -)]`
for any functor `F : C ⥤ CommAlgCat R` and endofunctor `ψ : CommAlgCat R ⥤ CommAlgCat R`.

## Main definitions and results

* `CategoryTheory.LaurentGluing.evalZero`: evaluation at `T = 0` from `R[G₊]` to any `R`-algebra
  `B`, natural in `B` (`evalZero_comp`) and invariant under character twists
  (`charTwist_comp_evalZero`).
* `CategoryTheory.LaurentGluing.discToTorus`: the `R`-algebra morphism `R[G₊] ⟶ R[G]` induced by
  an additive map `G₊ →+ G`, compatible with character twists (`charTwist_comp_discToTorus`) and
  an epimorphism in `CommAlgCat R` for the subtype inclusion (`epi_discToTorus_subtype`).
* `CategoryTheory.LaurentGluing.pointOrTorus`, `pointsSum` (`pointsSum_map_apply`), `freeOf`,
  `freeLift` (`freeLift_of`, `free_hom_ext`, `free_map_of`), and `gluing` (`gluing_app_of_true`,
  `gluing_app_of_false`): the disjoint union of representable point functors along `F` and the
  gluing morphism on free abelian functors.
* `CategoryTheory.LaurentGluing.mono_gluing`: for `ψ = 𝟭 _`, `gluing` is a monomorphism (via an
  explicit componentwise retraction).
* `CategoryTheory.LaurentGluing.oneSub` (`oneSub_app_of`), `pointOrTorusTwist`, `discTwist`, and
  `oneSub_comp_gluing`: the `1 - Δ` operator on free abelian point functors commutes with `gluing`
  for character twists.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` (`New.Variety.PerfectLine.evalZero`,
`New.Variety.PerfectLine.discToTorus`, `New.Variety.PerfectLine.gluing`,
`New.Variety.PerfectLine.oneSub`, `New.Variety.PerfectLine.oneSub_comp_gluing`, and the `Mono`
instance on `gluing`), generalized from `OFlat` and `ℚ` on `PadicTest` to an arbitrary commutative
ring `R`, linearly ordered additive commutative group `G`, and functor `F : C ⥤ CommAlgCat R`.
-/

public section

open CategoryTheory AddMonoidAlgebra

universe u v w

namespace CategoryTheory.LaurentGluing

section AlgebraMaps

variable (R : Type w) [CommRing R] (G : Type w) [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G]

open scoped Classical in
/-- Evaluation at `T = 0`: the `R`-algebra morphism `R[G₊] ⟶ B` sending `T⁰` to `1` and `Tᵃ` to
`0` for `a ≠ 0`. -/
noncomputable def evalZero (B : CommAlgCat.{w} R) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶ B :=
  CommAlgCat.ofHom <| AddMonoidAlgebra.lift R B (AddSubmonoid.nonneg G)
    { toFun := fun s ↦ if s = 1 then 1 else 0
      map_one' := ite_eq_left rfl
      map_mul' := fun a b ↦ by
        have hmul : a * b = 1 ↔ a = 1 ∧ b = 1 := by
          refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
          have hadd : (a.toAdd : G) + (b.toAdd : G) = 0 :=
            congrArg (fun x : Multiplicative (AddSubmonoid.nonneg G) ↦ (x.toAdd : G)) h
          obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg a.toAdd.property b.toAdd.property).mp hadd
          exact ⟨Multiplicative.toAdd.injective (Subtype.ext ha),
            Multiplicative.toAdd.injective (Subtype.ext hb)⟩
        by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [hmul, ha, hb] }

/-- Evaluation at `T = 0` into `B`, followed by an `R`-algebra morphism `g : B ⟶ B'`, is
evaluation at `T = 0` into `B'`. -/
@[simp]
theorem evalZero_comp {B B' : CommAlgCat.{w} R} (g : B ⟶ B') :
    evalZero R G B ≫ g = evalZero R G B' := by
  ext a
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, evalZero, CommAlgCat.hom_ofHom, lift_single,
    MonoidHom.coe_mk, OneHom.coe_mk, one_smul]
  split_ifs <;> simp

/-- Twisting `R[G₊]` by a character and then evaluating at `T = 0` equals evaluating at `T = 0`. -/
@[simp]
theorem charTwist_comp_evalZero (χ : Multiplicative G →* R) (f : AddSubmonoid.nonneg G →+ G)
    (B : CommAlgCat.{w} R) :
    CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom (χ.comp f.toMultiplicative)) ≫
      evalZero R G B = evalZero R G B := by
  ext a
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, CommAlgCat.hom_ofHom, charTwistAlgHom_single,
    evalZero, lift_single, MonoidHom.coe_mk, OneHom.coe_mk, one_smul]
  split_ifs with h
  · have ha : a = 0 := Multiplicative.ofAdd.injective h
    simp [ha]
  · simp

variable {G}

/-- The `R`-algebra morphism `R[G₊] ⟶ R[G]` sending `Tᵃ` to `T^{f(a)}`. -/
noncomputable def discToTorus (f : AddSubmonoid.nonneg G →+ G) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶
      CommAlgCat.of R (AddMonoidAlgebra R G) :=
  CommAlgCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R f)

/-- Twisting `R[G₊]` by `χ ∘ f` and mapping along `f` agrees with mapping along `f` and twisting
`R[G]` by `χ`. -/
theorem charTwist_comp_discToTorus (χ : Multiplicative G →* R) (f : AddSubmonoid.nonneg G →+ G) :
    CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom (χ.comp f.toMultiplicative)) ≫
      discToTorus R f =
    discToTorus R f ≫ CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ) :=
  CommAlgCat.hom_ext <| AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom f χ

/-- The inclusion `R[G₊] ⟶ R[G]` is an epimorphism in `CommAlgCat R`. -/
instance epi_discToTorus_subtype : Epi (discToTorus R (AddSubmonoid.nonneg G).subtype) :=
  ⟨fun _ _ h ↦ CommAlgCat.hom_ext <|
    AddMonoidAlgebra.algHom_ext_of_comp_nonneg (congrArg CommAlgCat.Hom.hom h)⟩

end AlgebraMaps

section FunctorGluing

variable {C : Type u} [Category.{v} C] {R : Type w} [CommRing R]
  {G : Type w} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The pair of `R`-algebras `(R[G], R)` indexed by `Bool`: the torus at `true`, the point at
`false`. -/
noncomputable abbrev pointOrTorus (R : Type w) [CommRing R] (G : Type w) [AddCommGroup G] :
    Bool → CommAlgCat.{w} R
  | true => CommAlgCat.of R (AddMonoidAlgebra R G)
  | false => CommAlgCat.of R R

/-- The disjoint union of the point functors `c ↦ Hom(B b, F c)` over `b : Bool`. -/
abbrev pointsSum (F : C ⥤ CommAlgCat.{w} R) (B : Bool → CommAlgCat.{w} R) :
    C ⥤ Type w where
  obj c := Σ b : Bool, (B b ⟶ F.obj c)
  map f := TypeCat.ofHom fun x ↦ ⟨x.fst, x.snd ≫ F.map f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦ by simp

/-- Action of `(pointsSum F B).map f` on a pair `⟨b, t⟩`. -/
@[simp]
theorem pointsSum_map_apply (F : C ⥤ CommAlgCat.{w} R) (B : Bool → CommAlgCat.{w} R)
    {c c' : C} (f : c ⟶ c') (x : (pointsSum F B).obj c) :
    (pointsSum F B).map f x = ⟨x.fst, x.snd ≫ F.map f⟩ :=
  rfl

/-- The generator of `(X ⋙ AddCommGrpCat.free).obj c` corresponding to `x : X.obj c`. -/
abbrev freeOf (X : C ⥤ Type w) {c : C} (x : X.obj c) : (X ⋙ AddCommGrpCat.free).obj c :=
  FreeAddCommGroup.of x

/-- Lift a function `X.obj c → M` to a morphism `(X ⋙ AddCommGrpCat.free).obj c ⟶ M`. -/
noncomputable def freeLift {X : C ⥤ Type w} {M : AddCommGrpCat.{w}} {c : C} (f : X.obj c → M) :
    (X ⋙ AddCommGrpCat.free).obj c ⟶ M :=
  AddCommGrpCat.ofHom (FreeAddCommGroup.lift f)

/-- Evaluating `freeLift f` on a generator `freeOf X x`. -/
theorem freeLift_of {X : C ⥤ Type w} {M : AddCommGrpCat.{w}} {c : C} (f : X.obj c → M)
    (x : X.obj c) : freeLift f (freeOf X x) = f x :=
  FreeAddCommGroup.lift_apply_of f x

/-- Two morphisms out of `(X ⋙ AddCommGrpCat.free).obj c` are equal if they agree on all
generators `freeOf X x`. -/
theorem free_hom_ext {X : C ⥤ Type w} {M : AddCommGrpCat.{w}} {c : C}
    {f g : (X ⋙ AddCommGrpCat.free).obj c ⟶ M}
    (h : ∀ x : X.obj c, f (freeOf X x) = g (freeOf X x)) : f = g :=
  AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext f.hom g.hom h

/-- Action of `(X ⋙ AddCommGrpCat.free).map φ` on a generator `freeOf X x`. -/
theorem free_map_of {X : C ⥤ Type w} {c c' : C} (φ : c ⟶ c') (x : X.obj c) :
    (X ⋙ AddCommGrpCat.free).map φ (freeOf X x) = freeOf X (X.map φ x) :=
  FreeAddCommGroup.lift_apply_of _ x

/-- The gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` along `F` and an endofunctor `ψ`,
sending a torus point `t` to `[t⁻¹]_false - [t]_true` and a point `t` to `[0]_false`. -/
noncomputable def gluing (F : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    pointsSum F (fun b ↦ ψ.obj (pointOrTorus R G b)) ⋙ AddCommGrpCat.free ⟶
      pointsSum F (fun _ ↦ ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))) ⋙
        AddCommGrpCat.free where
  app _ := freeLift fun
    | ⟨true, t⟩ =>
      freeOf (pointsSum F fun _ ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))))
        ⟨false, ψ.map (discToTorus R (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
      freeOf (pointsSum F fun _ ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))))
        ⟨true, ψ.map (discToTorus R (AddSubmonoid.nonneg G).subtype) ≫ t⟩
    | ⟨false, t⟩ =>
      freeOf (pointsSum F fun _ ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))))
        ⟨false, ψ.map (evalZero R G (pointOrTorus R G false)) ≫ t⟩
  naturality _ _ f := free_hom_ext fun
    | ⟨true, t⟩ => by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, free_map_of,
        pointsSum_map_apply, freeLift_of, freeLift_of, map_sub, free_map_of, free_map_of,
        pointsSum_map_apply, pointsSum_map_apply]
      dsimp only
      rw [Category.assoc, Category.assoc]
    | ⟨false, t⟩ => by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, free_map_of,
        pointsSum_map_apply, freeLift_of, freeLift_of, free_map_of, pointsSum_map_apply]
      dsimp only
      rw [Category.assoc]

/-- Action of `gluing` on a generator from the torus summand (`true`). -/
theorem gluing_app_of_true (F : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (pointOrTorus R G true) ⟶ F.obj c) :
    (gluing (G := G) F ψ).app c
      (freeOf (pointsSum F fun b ↦ ψ.obj (pointOrTorus R G b)) ⟨true, t⟩) =
      freeOf (pointsSum F fun _ ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))))
        ⟨false, ψ.map (discToTorus R (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
      freeOf (pointsSum F fun _ ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))))
        ⟨true, ψ.map (discToTorus R (AddSubmonoid.nonneg G).subtype) ≫ t⟩ :=
  freeLift_of _ _

/-- Action of `gluing` on a generator from the point summand (`false`). -/
theorem gluing_app_of_false (F : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (pointOrTorus R G false) ⟶ F.obj c) :
    (gluing (G := G) F ψ).app c
      (freeOf (pointsSum F fun b ↦ ψ.obj (pointOrTorus R G b)) ⟨false, t⟩) =
      freeOf (pointsSum F fun _ ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))))
        ⟨false, ψ.map (evalZero R G (pointOrTorus R G false)) ≫ t⟩ :=
  freeLift_of _ _

/-- For `ψ = 𝟭 _`, the gluing morphism is a monomorphism: every component admits a retraction. -/
instance mono_gluing (F : C ⥤ CommAlgCat.{w} R) : Mono (gluing (G := G) F (𝟭 _)) := by
  classical
  refine (NatTrans.mono_iff_mono_app _).mpr fun c ↦ ?_
  let ι : (CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ F.obj c) →
      (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶ F.obj c) :=
    fun s ↦ discToTorus R (AddSubmonoid.nonneg G).subtype ≫ s
  have hι : Function.Injective ι := fun _ _ h ↦
    (epi_discToTorus_subtype R).left_cancellation _ _ h
  let pt : pointOrTorus R G false ⟶ F.obj c :=
    CommAlgCat.ofHom (Algebra.ofId R (F.obj c))
  let S := pointsSum F (fun b ↦ (𝟭 _).obj (pointOrTorus R G b))
  let r : (pointsSum F (fun _ ↦ (𝟭 _).obj
        (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))) ⋙
        AddCommGrpCat.free).obj c ⟶ (S ⋙ AddCommGrpCat.free).obj c :=
    freeLift fun x ↦
      freeOf S ⟨false, pt⟩ -
        cond x.fst (Function.extend ι (fun s ↦ freeOf S ⟨true, s⟩) 0 x.snd) 0
  refine SplitMono.mono ⟨r, free_hom_ext fun y ↦ ?_⟩
  rw [ConcreteCategory.comp_apply]
  rcases y with ⟨false | true, t⟩
  · have ht : t = pt := CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ by
      simpa [pt] using t.hom.commutes a
    rw [gluing_app_of_false]
    dsimp only [r, Functor.id_obj, Functor.id_map]
    rw [freeLift_of, ht]
    dsimp only [S, Bool.cond_false, AddMonoidHom.id_apply]
    exact sub_zero _
  · rw [gluing_app_of_true, map_sub]
    dsimp only [r, Functor.id_obj, Functor.id_map] at t ⊢
    rw [freeLift_of, freeLift_of]
    dsimp only [S, Bool.cond_false, Bool.cond_true, AddMonoidHom.id_apply]
    have hιt : discToTorus R (AddSubmonoid.nonneg G).subtype ≫ t = ι t := rfl
    rw [hιt, hι.extend_apply _ _ t]
    abel

/-- For endomorphisms `Δ b : B b ⟶ B b`, the endomorphism `1 - Δ` of `ℤ[⊔_b Hom(B b, F -)]`
sending `[b, t]` to `[b, t] - [b, Δ b ≫ t]`. -/
noncomputable def oneSub (F : C ⥤ CommAlgCat.{w} R) {B : Bool → CommAlgCat.{w} R}
    (Δ : ∀ b : Bool, B b ⟶ B b) :
    pointsSum F B ⋙ AddCommGrpCat.free ⟶ pointsSum F B ⋙ AddCommGrpCat.free where
  app _ := freeLift fun x ↦
    freeOf (pointsSum F B) x - freeOf (pointsSum F B) ⟨x.fst, Δ x.fst ≫ x.snd⟩
  naturality _ _ f := free_hom_ext fun y ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, free_map_of, pointsSum_map_apply,
      freeLift_of, freeLift_of, map_sub, free_map_of, free_map_of, pointsSum_map_apply,
      pointsSum_map_apply, Category.assoc]

/-- Action of `oneSub` on a generator. -/
theorem oneSub_app_of (F : C ⥤ CommAlgCat.{w} R) {B : Bool → CommAlgCat.{w} R}
    (Δ : ∀ b : Bool, B b ⟶ B b) (c : C) (b : Bool) (t : B b ⟶ F.obj c) :
    (oneSub F Δ).app c (freeOf (pointsSum F B) ⟨b, t⟩) =
      freeOf (pointsSum F B) ⟨b, t⟩ - freeOf (pointsSum F B) ⟨b, Δ b ≫ t⟩ :=
  freeLift_of _ _

/-- The character-twist endomorphism on `(R[G], R)`: `charTwistAlgHom χ` on the torus (`true`) and
the identity on the point (`false`). -/
noncomputable def pointOrTorusTwist (R : Type w) [CommRing R] (χ : Multiplicative G →* R) :
    ∀ b : Bool, pointOrTorus R G b ⟶ pointOrTorus R G b
  | true => CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ)
  | false => 𝟙 _

/-- The character-twist endomorphism on the two discs `R[G₊]`: twisted by `χ ∘ subtype` on `true`
and by `χ ∘ (-subtype)` on `false`. -/
noncomputable def discTwist (R : Type w) [CommRing R] (χ : Multiplicative G →* R) :
    Bool → (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶
      CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))
  | true => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative))
  | false => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative))

/-- The gluing morphism commutes with the `1 - Δ` operators induced by a character twist `χ`. -/
theorem oneSub_comp_gluing (F : C ⥤ CommAlgCat.{w} R) (χ : Multiplicative G →* R) :
    oneSub F (pointOrTorusTwist R χ) ≫ gluing (G := G) F (𝟭 _) =
      gluing (G := G) F (𝟭 _) ≫ oneSub F (discTwist R χ) := by
  refine NatTrans.ext <| funext fun c ↦ free_hom_ext fun y ↦ ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  rcases y with ⟨false | true, t⟩
  · rw [oneSub_app_of, map_sub, gluing_app_of_false, gluing_app_of_false, oneSub_app_of]
    simp [pointOrTorusTwist, discTwist]
  · rw [oneSub_app_of, map_sub, gluing_app_of_true, gluing_app_of_true, map_sub,
      oneSub_app_of, oneSub_app_of]
    dsimp only [Functor.id_obj, Functor.id_map, pointOrTorusTwist, discTwist] at t ⊢
    have hneg : discToTorus R (-(AddSubmonoid.nonneg G).subtype) ≫
        CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ) ≫ t =
        CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom
            (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative)) ≫
          discToTorus R (-(AddSubmonoid.nonneg G).subtype) ≫ t := by
      rw [← Category.assoc, ← charTwist_comp_discToTorus, Category.assoc]
    have hpos : discToTorus R (AddSubmonoid.nonneg G).subtype ≫
        CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ) ≫ t =
        CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom
            (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative)) ≫
          discToTorus R (AddSubmonoid.nonneg G).subtype ≫ t := by
      rw [← Category.assoc, ← charTwist_comp_discToTorus, Category.assoc]
    rw [hneg, hpos]
    abel

end FunctorGluing

end CategoryTheory.LaurentGluing
