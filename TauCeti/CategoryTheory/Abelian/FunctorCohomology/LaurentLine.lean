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
* `CategoryTheory.LaurentLine.discToTorus`, `epi_discToTorus_subtype`, `evalZero`, `evalZero_comp`:
  the algebra maps `R[G₊] ⟶ R[G]` (epimorphic for the inclusion `G₊ ↪ G`) and evaluation at `0`.
* `CategoryTheory.LaurentLine.gluing`, `gluing_app_torus`, `gluing_app_point`: the gluing morphism
  `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` and its evaluation on generators.
* `CategoryTheory.LaurentLine.oneSub`, `oneSub_app_of`, `torusOrPointTwist`, `discTwist`,
  `discTwist_comp_evalZero`: the operator `1 - Δ`, the character twists on the torus/point and
  two discs, and invariance of `evalZero` under `discTwist`.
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
variable {G : Type w} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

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
noncomputable abbrev torusOrPoint (R G : Type w) [CommRing R] [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] : Bool → CommAlgCat.{w} R
  | true => CommAlgCat.of R (AddMonoidAlgebra R G)
  | false => CommAlgCat.of R R

/-- The pair of `R`-algebras consisting of two copies of the disc algebra `R[G₊]`. -/
noncomputable abbrev twoDiscs (R G : Type w) [CommRing R] [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] : Bool → CommAlgCat.{w} R
  | _ => CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G))

/-- The `R`-algebra map `R[G₊] ⟶ R[G]` sending `Tᵃ` to `T^{f a}`. -/
noncomputable def discToTorus (R G : Type w) [CommRing R] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : AddSubmonoid.nonneg G →+ G) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶
      CommAlgCat.of R (AddMonoidAlgebra R G) :=
  CommAlgCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R f)

/-- Evaluation at `0`: the `R`-algebra map `R[G₊] ⟶ B` sending `T⁰` to `1` and `Tᵃ` to `0` for
`a > 0`. -/
noncomputable def evalZero (R G : Type w) [CommRing R] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (B : CommAlgCat.{w} R) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶ B := by
  classical
  exact CommAlgCat.ofHom <| AddMonoidAlgebra.lift R B (AddSubmonoid.nonneg G)
    { toFun := fun s ↦ if s = 1 then 1 else 0
      map_one' := ite_eq_left rfl
      map_mul' := fun x y ↦ by
        have hmul : x * y = 1 ↔ x = 1 ∧ y = 1 := by
          constructor
          · intro h
            have h1 : Multiplicative.toAdd (x * y) = 0 := by rw [h, toAdd_one]
            have hadd : (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val = 0 := by
              simpa [toAdd_mul] using congrArg Subtype.val h1
            obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg (Multiplicative.toAdd x).property
              (Multiplicative.toAdd y).property).mp hadd
            exact ⟨Multiplicative.toAdd.injective (Subtype.ext hx0),
              Multiplicative.toAdd.injective (Subtype.ext hy0)⟩
          · rintro ⟨rfl, rfl⟩; exact mul_one 1
        by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hmul, hx, hy] }

/-- Postcomposing evaluation at `0` with an `R`-algebra map `g : B ⟶ B'` gives evaluation at `0`
into `B'`. -/
@[simp]
theorem evalZero_comp {B B' : CommAlgCat.{w} R} (g : B ⟶ B') :
    evalZero R G B ≫ g = evalZero R G B' := by
  classical
  refine CommAlgCat.hom_ext <| AddMonoidAlgebra.algHom_ext' (MonoidHom.ext fun s ↦ ?_) (by ext)
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, evalZero, CommAlgCat.hom_ofHom,
    MonoidHom.comp_apply, AlgHom.coe_toMonoidHom, AddMonoidAlgebra.lift_of,
    MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> simp

/-- The inclusion `R[G₊] ⟶ R[G]` is an epimorphism in `CommAlgCat R`. -/
instance epi_discToTorus_subtype :
    Epi (discToTorus R G (AddSubmonoid.nonneg G).subtype) :=
  ⟨fun _ _ h ↦ CommAlgCat.hom_ext <| AddMonoidAlgebra.algHom_ext_of_comp_nonneg <|
    congrArg CommAlgCat.Hom.hom h⟩

/-- The gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]`, sending a torus point `t` to
`[t⁻¹]` in disc `false` minus `[t]` in disc `true`, and a point `t` to the origin of disc `false`.
-/
noncomputable def gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    pointsSum T (fun b ↦ ψ.obj (torusOrPoint R G b)) ⋙ AddCommGrpCat.free ⟶
      pointsSum T (fun b ↦ ψ.obj (twoDiscs R G b)) ⋙ AddCommGrpCat.free where
  app c := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun
    | ⟨true, t⟩ =>
      FreeAddCommGroup.of ⟨false, ψ.map (discToTorus R G (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ -
        FreeAddCommGroup.of ⟨true, ψ.map (discToTorus R G (AddSubmonoid.nonneg G).subtype) ≫ t⟩
    | ⟨false, t⟩ =>
      FreeAddCommGroup.of ⟨false, ψ.map (evalZero R G (CommAlgCat.of R R)) ≫ t⟩
  naturality _ _ f := by
    dsimp only [Functor.comp_map, AddCommGrpCat.free]
    rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_comp]
    congr 1
    refine FreeAddCommGroup.lift_ext _ _ fun
      | ⟨true, t⟩ => by simp [FreeAddCommGroup.map_of_apply, Category.assoc]
      | ⟨false, t⟩ => by simp [FreeAddCommGroup.map_of_apply, Category.assoc]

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
  app c := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun x ↦
    FreeAddCommGroup.of x - FreeAddCommGroup.of ⟨x.fst, Δ x.fst ≫ x.snd⟩
  naturality _ _ f := by
    dsimp only [Functor.comp_map, AddCommGrpCat.free]
    rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_comp]
    congr 1
    refine FreeAddCommGroup.lift_ext _ _ fun ⟨b, t⟩ ↦ by
      simp [FreeAddCommGroup.map_of_apply, Category.assoc]

/-- Evaluation of `oneSub` on a generator. -/
@[simp]
theorem oneSub_app_of {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    {B : Bool → CommAlgCat.{w} R} (Δ : ∀ b, B b ⟶ B b) (c : C) (b : Bool) (t : B b ⟶ T.obj c) :
    (oneSub T Δ).app c (FreeAddCommGroup.of ⟨b, t⟩) =
      FreeAddCommGroup.of ⟨b, t⟩ - FreeAddCommGroup.of ⟨b, Δ b ≫ t⟩ :=
  FreeAddCommGroup.lift_apply_of _ _

/-- The character twist `Tˢ ↦ χ(s) Tˢ` on the torus algebra `R[G]` and the identity on the point
algebra `R`. -/
noncomputable def torusOrPointTwist (χ : Multiplicative G →* R) :
    ∀ b, torusOrPoint R G b ⟶ torusOrPoint R G b
  | true => CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ)
  | false => 𝟙 _

/-- The character twist `Tᵃ ↦ χ(a) Tᵃ` on disc `true` and `Tᵃ ↦ χ(-a) Tᵃ` on disc `false`. -/
noncomputable def discTwist (χ : Multiplicative G →* R) :
    ∀ b, twoDiscs R G b ⟶ twoDiscs R G b
  | true => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (AddSubmonoid.nonneg G).subtype.toMultiplicative))
  | false => CommAlgCat.ofHom
      (AddMonoidAlgebra.charTwistAlgHom
        (χ.comp (-(AddSubmonoid.nonneg G).subtype).toMultiplicative))

/-- The character twist on either disc fixes evaluation at `0`. -/
@[simp]
theorem discTwist_comp_evalZero (χ : Multiplicative G →* R) (b : Bool) (B : CommAlgCat.{w} R) :
    discTwist χ b ≫ evalZero R G B = evalZero R G B := by
  classical
  cases b <;>
    refine CommAlgCat.hom_ext ?_ <;>
    rw [CommAlgCat.hom_comp] <;>
    refine AddMonoidAlgebra.algHom_ext' (MonoidHom.ext fun s ↦ ?_) (by ext) <;>
    simp only [discTwist, evalZero, AlgHom.comp_apply, CommAlgCat.hom_ofHom,
      MonoidHom.comp_apply, AlgHom.coe_toMonoidHom, AddMonoidAlgebra.of_apply,
      AddMonoidAlgebra.charTwistAlgHom_single, AddMonoidAlgebra.lift_single,
      MonoidHom.coe_mk, OneHom.coe_mk] <;>
    split_ifs with h <;> simp [h]

/-- For `ψ = 𝟭 _`, the gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` is a monomorphism. -/
instance mono_gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R) :
    Mono (gluing (G := G) T (𝟭 (CommAlgCat.{w} R))) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  intro c
  let pt : CommAlgCat.of R R ⟶ T.obj c := CommAlgCat.ofHom (Algebra.ofId R (T.obj c))
  let r : (pointsSum T (twoDiscs R G) ⋙ AddCommGrpCat.free).obj c ⟶
      (pointsSum T (torusOrPoint R G) ⋙ AddCommGrpCat.free).obj c :=
    AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun x ↦
      FreeAddCommGroup.of ⟨false, pt⟩ -
        cond x.fst (Function.extend
          (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
            discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s)
          (fun s ↦ FreeAddCommGroup.of ⟨true, s⟩) 0 x.snd) 0
  refine SplitMono.mono ⟨r, ?_⟩
  dsimp only [gluing, r, Functor.comp_obj, AddCommGrpCat.free, Functor.id_obj]
  rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_id]
  congr 1
  refine FreeAddCommGroup.lift_ext _ _ fun
    | ⟨false, t⟩ => by
      have ht : t = pt := CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ by
        simpa [pt] using t.hom.commutes a
      simp [ht]
    | ⟨true, t⟩ => by
      have hinj : Function.Injective
          (fun s : CommAlgCat.of R (AddMonoidAlgebra R G) ⟶ T.obj c ↦
            discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ s) :=
        fun _ _ h ↦ (cancel_epi (discToTorus R G (AddSubmonoid.nonneg G).subtype)).mp h
      simp [hinj.extend_apply]

/-- For `ψ = 𝟭 _` and any character `χ : Multiplicative G →* R`, the gluing morphism commutes with
the operators `1 - Δ`. -/
theorem oneSub_comp_gluing {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} R)
    (χ : Multiplicative G →* R) :
    oneSub T (torusOrPointTwist χ) ≫ gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) =
      gluing (G := G) T (𝟭 (CommAlgCat.{w} R)) ≫ oneSub T (discTwist χ) := by
  refine NatTrans.ext (funext fun c ↦ ?_)
  dsimp only [NatTrans.comp_app, oneSub, gluing, Functor.comp_obj, AddCommGrpCat.free,
    Functor.id_obj]
  rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_comp]
  congr 1
  refine FreeAddCommGroup.lift_ext _ _ fun
    | ⟨false, t⟩ => by simp [torusOrPointTwist]
    | ⟨true, t⟩ => by
      have hpos : discTwist χ true ≫ discToTorus R G (AddSubmonoid.nonneg G).subtype =
          discToTorus R G (AddSubmonoid.nonneg G).subtype ≫ torusOrPointTwist χ true :=
        CommAlgCat.hom_ext <|
          AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom (AddSubmonoid.nonneg G).subtype χ
      have hneg : discTwist χ false ≫ discToTorus R G (-(AddSubmonoid.nonneg G).subtype) =
          discToTorus R G (-(AddSubmonoid.nonneg G).subtype) ≫ torusOrPointTwist χ true :=
        CommAlgCat.hom_ext <|
          AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom (-(AddSubmonoid.nonneg G).subtype) χ
      simp only [AddMonoidHom.comp_apply, FreeAddCommGroup.lift_apply_of, map_sub, Functor.id_map]
      rw [← Category.assoc (discTwist χ false), hneg, ← Category.assoc (discTwist χ true), hpos,
        Category.assoc, Category.assoc]
      exact sub_sub_sub_comm _ _ _ _

end CategoryTheory.LaurentLine
