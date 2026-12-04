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
public import TauCeti.Algebra.MonoidAlgebra.LaurentGluing
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Gluing map and character twists for the Laurent projective line cover

For a commutative ring `R`, a linearly ordered additive commutative group `G` with nonnegative cone
`G₊ = AddSubmonoid.nonneg G`, a functor `T : C ⥤ CommAlgCat R`, and an endofunctor
`ψ : CommAlgCat R ⥤ CommAlgCat R`, the cover of the Laurent projective line by two discs is
modelled on free abelian functors by the gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]`,
sending a torus point `t` to `[t⁻¹] - [t]` in the two discs and a point to the origin `T = 0` of
the disc `false`. When `ψ = 𝟭 _`, this gluing map is a monomorphism and commutes with the
operators `1 - Δ` attached to any character `χ : Multiplicative G →* R`.

## Main definitions and results

* `CategoryTheory.LaurentLine.pointsSum`, `torusOrPoint`, `twoDiscs`: the functor of points of a
  pair of `R`-algebras valued in `T`, and the pairs `(R[G], R)` and `(R[G₊], R[G₊])`.
* `CategoryTheory.LaurentLine.discToTorus`, `hom_discToTorus`, `epi_discToTorus_subtype`,
  `evalZero`, `hom_evalZero`, `evalZero_single`, `evalZero_comp`: the algebra maps
  `R[G₊] ⟶ R[G]` (epimorphic for the inclusion `G₊ ↪ G`) and evaluation at `0`.
* `CategoryTheory.LaurentLine.free_hom_ext`, `gluing`, `gluing_app_torus`, `gluing_app_point`:
  extensionality on free abelian objects and the gluing morphism
  `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` and its evaluation on generators.
* `CategoryTheory.LaurentLine.oneSub`, `oneSub_app_of`, `torusOrPointTwist`,
  `hom_torusOrPointTwist_true`, `torusOrPointTwist_false`, `discTwist`, `hom_discTwist_true`,
  `hom_discTwist_false`,
  `discTwist_true_comp_discToTorus`, `discTwist_false_comp_discToTorus`,
  `discTwist_comp_evalZero`: the operator `1 - Δ`, the character twists on the torus/point and
  two discs, and their compatibilities with `discToTorus` and `evalZero`.
* `CategoryTheory.LaurentLine.mono_gluing`: for `ψ = 𝟭 _`, `gluing` is a monomorphism.
* `CategoryTheory.LaurentLine.oneSub_comp_gluing`: for `ψ = 𝟭 _` and any character
  `χ : Multiplicative G →* R`, `gluing` commutes with `1 - Δ`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` (`New.Variety.PerfectLine.gluing`,
`New.Variety.PerfectLine.oneSub`, `New.Variety.PerfectLine.oneSub_comp_gluing`, and
`New.Variety.PerfectLine.instMonoGluing`), generalized from `O^♭`-algebras and `ℚ` to an arbitrary
commutative ring `R`, linearly ordered additive commutative group `G`, and functor
`T : C ⥤ CommAlgCat R`.
-/

public section

open CategoryTheory

universe u v w

namespace CategoryTheory.LaurentLine

variable {R : Type w} [CommRing R]

/-- The functor `c ↦ Σ b : Bool, (B b ⟶ T.obj c)` of points of a pair of `R`-algebras `B` valued
in a functor `T : C ⥤ CommAlgCat R`. -/
abbrev pointsSum {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (B : Bool → CommAlgCat.{w} R) : C ⥤ Type w where
  obj c := Σ b : Bool, (B b ⟶ T.obj c)
  map f := TypeCat.ofHom fun x ↦ ⟨x.fst, x.snd ≫ T.map f⟩
  map_id _ := by ext x <;> simp
  map_comp _ _ := by ext x <;> simp

/-- The pair of `R`-algebras consisting of the torus algebra `R[G]` at `true` and the point
algebra `R` at `false`. -/
noncomputable abbrev torusOrPoint (R G : Type w) [CommRing R] [AddCommGroup G] :
    Bool → CommAlgCat.{w} R
  | true => CommAlgCat.of R (AddMonoidAlgebra R G)
  | false => CommAlgCat.of R R

/-- The pair of `R`-algebras consisting of two copies of the disc algebra `R[G₊]`. -/
noncomputable abbrev twoDiscs (R G : Type w) [CommRing R] [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] : Bool → CommAlgCat.{w} R
  | _ => CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))

/-- The `R`-algebra map `R[G₊] ⟶ R[G]` sending `Tᵃ` to `T^{f a}`. -/
noncomputable def discToTorus (R G : Type w) [CommRing R] [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] (f : AddSubmonoid.nonneg G →+ G) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶
      CommAlgCat.of R (AddMonoidAlgebra R G) :=
  CommAlgCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R f)

/-- The underlying `R`-algebra homomorphism of `discToTorus` is `mapDomainAlgHom`. -/
@[simp]
theorem hom_discToTorus {G : Type w} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    (f : AddSubmonoid.nonneg G →+ G) :
    (discToTorus R G f).hom = AddMonoidAlgebra.mapDomainAlgHom R R f := by
  rfl

/-- Evaluation at `0`: the `R`-algebra map `R[G₊] ⟶ B` sending `T⁰` to `1` and `Tᵃ` to `0` for
`a ≠ 0`. -/
noncomputable def evalZero (R G : Type w) [CommRing R] [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] (B : CommAlgCat.{w} R) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶ B :=
  CommAlgCat.ofHom (AddMonoidAlgebra.evalZeroNonneg R B)

/-- The underlying `R`-algebra homomorphism of `evalZero` is `AddMonoidAlgebra.evalZeroNonneg`. -/
@[simp]
theorem hom_evalZero {G : Type w} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    (B : CommAlgCat.{w} R) :
    (evalZero R G B).hom = AddMonoidAlgebra.evalZeroNonneg R B := by
  rfl

open Classical in
/-- Evaluation of `evalZero` on a monomial `single a r`. -/
@[simp]
theorem evalZero_single {G : Type w} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    (B : CommAlgCat.{w} R) (a : AddSubmonoid.nonneg G) (r : R) :
    (evalZero R G B).hom (AddMonoidAlgebra.single a r) =
      if a = 0 then algebraMap R B r else 0 :=
  AddMonoidAlgebra.evalZeroNonneg_single a r

/-- Postcomposing evaluation at `0` with an `R`-algebra map `g : B ⟶ B'` gives evaluation at `0`
into `B'`. -/
@[simp]
theorem evalZero_comp {G : Type w} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    {B B' : CommAlgCat.{w} R} (g : B ⟶ B') :
    evalZero R G B ≫ g = evalZero R G B' :=
  CommAlgCat.hom_ext (AddMonoidAlgebra.comp_evalZeroNonneg g.hom)

/-- The inclusion `R[G₊] ⟶ R[G]` is an epimorphism in `CommAlgCat R`. -/
instance epi_discToTorus_subtype {G : Type w} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    Epi (discToTorus R G (AddSubmonoid.nonneg G).subtype) :=
  ⟨fun _ _ h ↦ CommAlgCat.hom_ext <| AddMonoidAlgebra.algHom_ext_of_comp_nonneg <|
    congrArg CommAlgCat.Hom.hom h⟩

/-- Two morphisms out of `AddCommGrpCat.free.obj α` are equal if they agree on every generator
`FreeAddCommGroup.of a`. -/
theorem free_hom_ext {α : Type w} {A : AddCommGrpCat.{w}} {f g : AddCommGrpCat.free.obj α ⟶ A}
    (h : ∀ a : α, f (FreeAddCommGroup.of a) = g (FreeAddCommGroup.of a)) : f = g :=
  AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ h)

section TorusOrPointTwist

variable {G : Type w} [AddCommGroup G]

/-- The character twist `Tˢ ↦ χ(s) Tˢ` on the torus algebra `R[G]` and the identity on the point
algebra `R`. -/
noncomputable def torusOrPointTwist (χ : Multiplicative G →* R) :
    ∀ b, torusOrPoint R G b ⟶ torusOrPoint R G b
  | true => CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ)
  | false => 𝟙 _

/-- On the torus summand (`true`), `torusOrPointTwist χ` is `charTwistAlgHom χ`. -/
@[simp]
theorem hom_torusOrPointTwist_true (χ : Multiplicative G →* R) :
    (torusOrPointTwist χ true).hom = AddMonoidAlgebra.charTwistAlgHom χ := by
  rfl

/-- On the point summand (`false`), `torusOrPointTwist χ` is the identity. -/
@[simp]
theorem torusOrPointTwist_false (χ : Multiplicative G →* R) :
    torusOrPointTwist χ false = 𝟙 _ := by
  rfl

end TorusOrPointTwist

variable {G : Type w} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- The gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]`, sending a torus point `t` to
`[t⁻¹]` in disc `false` minus `[t]` in disc `true`, and a point `t` to the origin of disc `false`.
-/
noncomputable def gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    pointsSum T (fun b ↦ ψ.obj (torusOrPoint R G b)) ⋙ AddCommGrpCat.free ⟶
      pointsSum T (fun b ↦ ψ.obj (twoDiscs R G b)) ⋙ AddCommGrpCat.free where
  app _ := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun
    | ⟨true, t⟩ =>
      FreeAddCommGroup.of ⟨false, ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
        FreeAddCommGroup.of ⟨true, ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype) ≫ t⟩
    | ⟨false, t⟩ =>
      FreeAddCommGroup.of ⟨false, ψ.map (evalZero R G (CommAlgCat.of R R)) ≫ t⟩
  naturality _ _ _ := free_hom_ext fun
    | ⟨true, _⟩ => (FreeAddCommGroup.lift_apply_of _ _).trans (map_sub _ _ _).symm
    | ⟨false, _⟩ => FreeAddCommGroup.lift_apply_of _ _

/-- Evaluation of `gluing` on a generator from the torus summand (`true`). -/
@[simp]
theorem gluing_app_torus {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R G)) ⟶ T.obj c) :
    (gluing (G := G) T ψ).app c (FreeAddCommGroup.of ⟨true, t⟩) =
      FreeAddCommGroup.of
          ⟨false, ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
        FreeAddCommGroup.of
          ⟨true, ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype) ≫ t⟩ :=
  FreeAddCommGroup.lift_apply_of _ _

/-- Evaluation of `gluing` on a generator from the point summand (`false`). -/
@[simp]
theorem gluing_app_point {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (CommAlgCat.of R R) ⟶ T.obj c) :
    (gluing (G := G) T ψ).app c (FreeAddCommGroup.of ⟨false, t⟩) =
      FreeAddCommGroup.of ⟨false, ψ.map (evalZero R G (CommAlgCat.of R R)) ≫ t⟩ :=
  FreeAddCommGroup.lift_apply_of _ _

/-- The endomorphism `1 - Δ` on `ℤ[pointsSum T B]` sending `[⟨b, t⟩]` to
`[⟨b, t⟩] - [⟨b, Δ b ≫ t⟩]`. -/
noncomputable def oneSub {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    {B : Bool → CommAlgCat.{w} R} (Δ : ∀ b, B b ⟶ B b) :
    pointsSum T B ⋙ AddCommGrpCat.free ⟶ pointsSum T B ⋙ AddCommGrpCat.free where
  app _ := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun x ↦
    FreeAddCommGroup.of x - FreeAddCommGroup.of ⟨x.fst, Δ x.fst ≫ x.snd⟩
  naturality _ _ _ := free_hom_ext fun ⟨_, _⟩ ↦
    (FreeAddCommGroup.lift_apply_of _ _).trans (map_sub _ _ _).symm

/-- Evaluation of `oneSub` on a generator. -/
@[simp]
theorem oneSub_app_of {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    {B : Bool → CommAlgCat.{w} R} (Δ : ∀ b, B b ⟶ B b) (c : C) (b : Bool) (t : B b ⟶ T.obj c) :
    (oneSub T Δ).app c (FreeAddCommGroup.of ⟨b, t⟩) =
      FreeAddCommGroup.of ⟨b, t⟩ - FreeAddCommGroup.of ⟨b, Δ b ≫ t⟩ :=
  FreeAddCommGroup.lift_apply_of _ _

/-- The character twist `Tᵃ ↦ χ(a) Tᵃ` on disc `true` and `Tᵃ ↦ χ(-a) Tᵃ` on disc `false`. -/
noncomputable def discTwist (χ : Multiplicative G →* R) :
    ∀ b, twoDiscs R G b ⟶ twoDiscs R G b
  | true => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative))
  | false => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative))

/-- On disc `true`, `discTwist χ` is the twist by `χ` restricted to `G₊`. -/
@[simp]
theorem hom_discTwist_true (χ : Multiplicative G →* R) :
    (discTwist χ true).hom =
      AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative) := by
  rfl

/-- On disc `false`, `discTwist χ` is the twist by `χ ∘ (-·)` on `G₊`. -/
@[simp]
theorem hom_discTwist_false (χ : Multiplicative G →* R) :
    (discTwist χ false).hom =
      AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative) := by
  rfl

/-- The character twist on disc `true` intertwines with the inclusion `R[G₊] ⟶ R[G]`. -/
@[reassoc]
theorem discTwist_true_comp_discToTorus (χ : Multiplicative G →* R) :
    discTwist χ true ≫ discToTorus R G (AddSubmonoid.nonneg G).subtype =
      discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ torusOrPointTwist χ true :=
  CommAlgCat.hom_ext <|
    AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom (AddSubmonoid.nonneg G).subtype χ

/-- The character twist on disc `false` intertwines with the inverted inclusion `R[G₊] ⟶ R[G]`. -/
@[reassoc]
theorem discTwist_false_comp_discToTorus (χ : Multiplicative G →* R) :
    discTwist χ false ≫ discToTorus R G (-(AddSubmonoid.nonneg G).subtype) =
      discToTorus R G (-(AddSubmonoid.nonneg G).subtype) ≫ torusOrPointTwist χ true :=
  CommAlgCat.hom_ext <|
    AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom (-(AddSubmonoid.nonneg G).subtype) χ

/-- The character twist on either disc fixes evaluation at `0`. -/
@[simp]
theorem discTwist_comp_evalZero (χ : Multiplicative G →* R) (b : Bool) (B : CommAlgCat.{w} R) :
    discTwist χ b ≫ evalZero R G B = evalZero R G B := by
  cases b <;> exact CommAlgCat.hom_ext (AddMonoidAlgebra.evalZeroNonneg_comp_charTwistAlgHom _)

/-- For `ψ = 𝟭 _`, the gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` is a monomorphism. -/
instance mono_gluing {G : Type w} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R) :
    Mono (gluing (G := G) T (𝟭 (CommAlgCat.{w} R))) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  intro c
  -- The unique `R`-algebra morphism `R ⟶ T.obj c`.
  let pt : CommAlgCat.of R R ⟶ T.obj c := CommAlgCat.ofHom (Algebra.ofId R (T.obj c))
  -- Objectwise retraction `r`: sends every disc-`false` point to `[pt]`, and sends a disc-`true`
  -- point `x` to `[pt] - [s]` when `x` extends uniquely to a torus point `s` (else `[pt]`).
  -- Then `r([origin_false]) = [pt]` and `r([t⁻¹_false] - [t_true]) = [pt] - ([pt] - [t]) = [t]`.
  let r : (pointsSum T (twoDiscs R G) ⋙ AddCommGrpCat.free).obj c ⟶
      (pointsSum T (torusOrPoint R G) ⋙ AddCommGrpCat.free).obj c :=
    AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun x ↦
      FreeAddCommGroup.of ⟨false, pt⟩ -
        cond x.fst (Function.extend
          (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
            discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s)
          (fun s ↦ FreeAddCommGroup.of ⟨true, s⟩) 0 x.snd) 0
  refine SplitMono.mono ⟨r, free_hom_ext fun
    | ⟨false, t⟩ => ?_
    | ⟨true, t⟩ => ?_⟩
  · have ht : t = pt := CommAlgCat.hom_ext (Subsingleton.elim (α := R →ₐ[R] T.obj c) t.hom pt.hom)
    refine (FreeAddCommGroup.lift_apply_of _ _).trans ?_
    simp [ht]; rfl
  · have hinj : Function.Injective
        (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
          discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s) :=
      fun _ _ h ↦ (cancel_epi (discToTorus R G (AddSubmonoid.nonneg G).subtype)).mp h
    refine (r.hom.map_sub (FreeAddCommGroup.of _) (FreeAddCommGroup.of _)).trans ?_
    refine (congrArg₂ (· - ·) (FreeAddCommGroup.lift_apply_of _ _)
      (FreeAddCommGroup.lift_apply_of _ _)).trans ?_
    simp only [Bool.cond_false, Bool.cond_true, sub_zero, Functor.id_map, hinj.extend_apply]
    exact sub_sub_cancel _ _

/-- For `ψ = 𝟭 _` and any character `χ : Multiplicative G →* R`, the gluing morphism commutes with
the operators `1 - Δ`. -/
theorem oneSub_comp_gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (χ : Multiplicative G →* R) :
    oneSub T (torusOrPointTwist χ) ≫ gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) =
      gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) ≫ oneSub T (discTwist χ) := by
  refine NatTrans.ext (funext fun c ↦ free_hom_ext fun
    | ⟨false, t⟩ => ?_
    | ⟨true, t⟩ => ?_)
  · refine (((gluing (G := G) T (𝟭 _)).app c).hom.map_sub
      (FreeAddCommGroup.of _) (FreeAddCommGroup.of _)).trans ?_
    refine Eq.trans ?_ (oneSub_app_of _ _ _ _ _).symm
    simp only [torusOrPointTwist_false, Category.id_comp, Functor.id_map, sub_self]
    have h0 : evalZero R G (CommAlgCat.of R R) ≫ t =
        discTwist χ false ≫ evalZero R G (CommAlgCat.of R R) ≫ t := by
      rw [← Category.assoc, discTwist_comp_evalZero]
    exact (sub_eq_zero.mpr <| congrArg
      (fun u : (𝟭 (CommAlgCat.{w} R)).obj (twoDiscs R G false) ⟶ T.obj c ↦
        FreeAddCommGroup.of
          (⟨false, u⟩ : (pointsSum T (fun b ↦ (𝟭 _).obj (twoDiscs R G b))).obj c))
      h0).symm
  · refine (((gluing (G := G) T (𝟭 _)).app c).hom.map_sub
      (FreeAddCommGroup.of _) (FreeAddCommGroup.of _)).trans ?_
    refine Eq.trans ?_ (((oneSub T (discTwist χ)).app c).hom.map_sub
      (FreeAddCommGroup.of _) (FreeAddCommGroup.of _)).symm
    refine (congrArg₂ (· - ·) (gluing_app_torus _ _ _ _)
      (gluing_app_torus _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· - ·) (oneSub_app_of _ _ _ _ _)
      (oneSub_app_of _ _ _ _ _)).symm
    simp only [Functor.id_map, discTwist_true_comp_discToTorus_assoc,
      discTwist_false_comp_discToTorus_assoc]
    exact sub_sub_sub_comm _ _ _ _

end CategoryTheory.LaurentLine
