/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import TauCeti.Algebra.Category.Grp.Adjunctions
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
* `CategoryTheory.LaurentLine.gluing`, `gluing_app_torus`, `gluing_app_point`:
  the gluing morphism
  `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` and its evaluation on generators.
* `CategoryTheory.LaurentLine.oneSub`, `oneSub_app_freeMk`, `torusOrPointTwist`,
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
@[reassoc (attr := simp)]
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
  app _ := AddCommGrpCat.freeDesc fun
    | ⟨true, t⟩ =>
      AddCommGrpCat.freeMk ⟨false, ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
        AddCommGrpCat.freeMk ⟨true, ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype) ≫ t⟩
    | ⟨false, t⟩ =>
      AddCommGrpCat.freeMk ⟨false, ψ.map (evalZero R G (CommAlgCat.of R R)) ≫ t⟩
  naturality _ _ _ := AddCommGrpCat.free_hom_ext fun
    | ⟨true, _⟩ => by
      rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
      simp only [Functor.comp_map, AddCommGrpCat.freeDesc_apply, map_sub]
      rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
      simp only [TypeCat.ofHom_apply, Category.assoc]
      rw [AddCommGrpCat.freeDesc_apply]
    | ⟨false, _⟩ => by
      rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
      simp only [Functor.comp_map, AddCommGrpCat.freeDesc_apply]
      rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
      simp only [TypeCat.ofHom_apply, Category.assoc]
      rw [AddCommGrpCat.freeDesc_apply]

/-- Evaluation of `gluing` on a generator from the torus summand (`true`). -/
@[simp]
theorem gluing_app_torus {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R G)) ⟶ T.obj c) :
    (gluing (G := G) T ψ).app c (AddCommGrpCat.freeMk ⟨true, t⟩) =
      AddCommGrpCat.freeMk
          ⟨false, ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
        AddCommGrpCat.freeMk
          ⟨true, ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype) ≫ t⟩ :=
  AddCommGrpCat.freeDesc_apply _ _

/-- Evaluation of `gluing` on a generator from the point summand (`false`). -/
@[simp]
theorem gluing_app_point {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (CommAlgCat.of R R) ⟶ T.obj c) :
    (gluing (G := G) T ψ).app c (AddCommGrpCat.freeMk ⟨false, t⟩) =
      AddCommGrpCat.freeMk ⟨false, ψ.map (evalZero R G (CommAlgCat.of R R)) ≫ t⟩ :=
  AddCommGrpCat.freeDesc_apply _ _

/-- The endomorphism `1 - Δ` on `ℤ[pointsSum T B]` sending `[⟨b, t⟩]` to
`[⟨b, t⟩] - [⟨b, Δ b ≫ t⟩]`. -/
noncomputable def oneSub {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    {B : Bool → CommAlgCat.{w} R} (Δ : ∀ b, B b ⟶ B b) :
    pointsSum T B ⋙ AddCommGrpCat.free ⟶ pointsSum T B ⋙ AddCommGrpCat.free where
  app _ := AddCommGrpCat.freeDesc fun x ↦
    AddCommGrpCat.freeMk x - AddCommGrpCat.freeMk ⟨x.fst, Δ x.fst ≫ x.snd⟩
  naturality _ _ _ := AddCommGrpCat.free_hom_ext fun ⟨_, _⟩ ↦ by
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
    simp only [Functor.comp_map, AddCommGrpCat.freeDesc_apply, map_sub]
    rw [AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply]
    simp only [TypeCat.ofHom_apply, Category.assoc]
    rw [AddCommGrpCat.freeDesc_apply]

/-- Evaluation of `oneSub` on a generator. -/
@[simp]
theorem oneSub_app_freeMk {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    {B : Bool → CommAlgCat.{w} R} (Δ : ∀ b, B b ⟶ B b) (c : C) (b : Bool) (t : B b ⟶ T.obj c) :
    (oneSub T Δ).app c (AddCommGrpCat.freeMk ⟨b, t⟩) =
      AddCommGrpCat.freeMk ⟨b, t⟩ - AddCommGrpCat.freeMk ⟨b, Δ b ≫ t⟩ :=
  AddCommGrpCat.freeDesc_apply _ _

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
@[reassoc (attr := simp)]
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
  let r : (pointsSum T (fun b ↦ (𝟭 (CommAlgCat.{w} R)).obj (twoDiscs R G b)) ⋙
        AddCommGrpCat.free).obj c ⟶
      (pointsSum T (fun b ↦ (𝟭 (CommAlgCat.{w} R)).obj (torusOrPoint R G b)) ⋙
        AddCommGrpCat.free).obj c :=
    AddCommGrpCat.freeDesc fun x ↦
      AddCommGrpCat.freeMk ⟨false, pt⟩ -
        cond x.fst (Function.extend
          (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
            discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s)
          (fun s ↦ AddCommGrpCat.freeMk ⟨true, s⟩) 0 x.snd) 0
  refine SplitMono.mono ⟨r, AddCommGrpCat.free_hom_ext fun
    | ⟨false, t⟩ => ?_
    | ⟨true, t⟩ => ?_⟩
  · have ht : t = pt := CommAlgCat.hom_ext (Subsingleton.elim (α := R →ₐ[R] T.obj c) t.hom pt.hom)
    dsimp only [Functor.comp_obj]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply, gluing_app_point]
    simp only [r, AddCommGrpCat.freeDesc_apply, Bool.cond_false, sub_zero, ht]
  · have hinj : Function.Injective
        (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
          discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s) :=
      fun _ _ h ↦ (cancel_epi (discToTorus R G (AddSubmonoid.nonneg G).subtype)).mp h
    dsimp only [Functor.comp_obj]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply, gluing_app_torus, map_sub]
    simp only [r, AddCommGrpCat.freeDesc_apply, Bool.cond_false, Bool.cond_true, sub_zero,
      Functor.id_map, hinj.extend_apply, sub_sub_cancel]

/-- For `ψ = 𝟭 _` and any character `χ : Multiplicative G →* R`, the gluing morphism commutes with
the operators `1 - Δ`. -/
theorem oneSub_comp_gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (χ : Multiplicative G →* R) :
    oneSub T (torusOrPointTwist χ) ≫ gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) =
      gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) ≫ oneSub T (discTwist χ) := by
  refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.free_hom_ext fun
    | ⟨false, t⟩ => ?_
    | ⟨true, t⟩ => ?_)
  · simp only [NatTrans.comp_app]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, oneSub_app_freeMk, gluing_app_point,
      oneSub_app_freeMk]
    simp only [torusOrPointTwist_false, Category.id_comp, Functor.id_map, sub_self, map_zero]
    rw [discTwist_comp_evalZero_assoc χ false _ t, sub_self]
  · simp only [NatTrans.comp_app]
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, oneSub_app_freeMk, gluing_app_torus,
      map_sub, map_sub, gluing_app_torus, gluing_app_torus, oneSub_app_freeMk, oneSub_app_freeMk]
    simp only [Functor.id_map, discTwist_true_comp_discToTorus_assoc,
      discTwist_false_comp_discToTorus_assoc]
    abel

end CategoryTheory.LaurentLine
