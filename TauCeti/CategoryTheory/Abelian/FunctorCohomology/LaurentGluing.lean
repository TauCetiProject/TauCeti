/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.MonoidAlgebra.LaurentGluing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Functorial Laurent gluing of two positive-cone discs

Gluing two copies of the positive-cone disc `Spec R[G₊]` along the torus `Spec R[G]` models the
(perfect) projective line over a linearly ordered additive commutative group `G`. On free abelian
point functors along any `F : C ⥤ CommAlgCat R` and endofunctor `ψ : CommAlgCat R ⥤ CommAlgCat R`,
this gluing gives the Mayer–Vietoris presentation morphism
`ℤ[Hom(ψ(R[G]), F -) ⊔ Hom(ψ(R), F -)] ⟶ ℤ[Hom(ψ(R[G₊]), F -) ⊔ Hom(ψ(R[G₊]), F -)]`.
Its monomorphism property (`mono_gluing`) and commutation with the `1 - Δ` character-twist
operators (`oneSub_comp_gluing`) feed the cohomology computation of the projective line.

## Main definitions and results

* `CategoryTheory.LaurentGluing.evalZero`: `CommAlgCat` wrapper for evaluation at `T = 0` on
  `R[G₊]`, with `evalZero_single`, `evalZero_comp`, and `charTwistAlgHom_comp_evalZero`.
* `CategoryTheory.LaurentGluing.discToTorus`: `CommAlgCat` wrapper for the map `R[G₊] ⟶ R[G]`
  induced by `f : G₊ →+ G`, with `discToTorus_single`, `charTwistAlgHom_comp_discToTorus`, and
  `epi_discToTorus_subtype`.
* `CategoryTheory.LaurentGluing.pointOrTorus` and `CategoryTheory.LaurentGluing.gluing`
  (`gluing_app_of_true`, `gluing_app_of_false`): the gluing morphism on free abelian point functors.
* `CategoryTheory.LaurentGluing.mono_gluing`: for `ψ = 𝟭 _`, `gluing` is a monomorphism of
  functors.
* `CategoryTheory.LaurentGluing.pointOrTorusTwist`, `discTwist`, and `oneSub_comp_gluing`:
  `gluing` intertwines the `1 - Δ` operators induced by a character twist `χ`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean` (`New.Variety.PerfectLine.evalZero`,
`New.Variety.PerfectLine.discToTorus`, `New.Variety.PerfectLine.gluing`,
`New.Variety.PerfectLine.oneSub_comp_gluing`, and the `Mono` instance on `gluing`), generalized
from `OFlat` and `ℚ` on `PadicTest` to an arbitrary commutative ring `R`, linearly ordered additive
commutative group `G`, and functor `F : C ⥤ CommAlgCat R`.
-/

public section

open CategoryTheory AddMonoidAlgebra

universe u v w

namespace CategoryTheory.LaurentGluing

section AlgebraMaps

variable (R : Type w) [CommRing R] (G : Type w) [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G]

/-- Evaluation at `T = 0` in `CommAlgCat R`: the morphism `R[G₊] ⟶ B` sending `T⁰` to `1` and
`Tᵃ` to `0` for `a ≠ 0`. -/
noncomputable def evalZero (B : CommAlgCat.{w} R) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶ B :=
  CommAlgCat.ofHom (AddMonoidAlgebra.evalZeroNonneg (M := G) R B)

open scoped Classical in
/-- Evaluation of `evalZero` on a monomial `single a r`. -/
@[simp]
theorem evalZero_single (B : CommAlgCat.{w} R) (a : AddSubmonoid.nonneg G) (r : R) :
    (evalZero R G B).hom (single a r) = if a = 0 then algebraMap R B r else 0 := by
  rw [evalZero, CommAlgCat.hom_ofHom]
  convert evalZeroNonneg_single (M := G) (R := R) (B := B) a r

/-- Evaluation at `T = 0` into `B`, followed by an `R`-algebra morphism `g : B ⟶ B'`, is
evaluation at `T = 0` into `B'`. -/
@[simp]
theorem evalZero_comp {B B' : CommAlgCat.{w} R} (g : B ⟶ B') :
    evalZero R G B ≫ g = evalZero R G B' :=
  CommAlgCat.hom_ext <| comp_evalZeroNonneg (M := G) g.hom

/-- Twisting `R[G₊]` by any character of `G₊` and then evaluating at `T = 0` equals evaluating at
`T = 0`. -/
@[simp]
theorem charTwistAlgHom_comp_evalZero (χ : Multiplicative (AddSubmonoid.nonneg G) →* R)
    (B : CommAlgCat.{w} R) :
    CommAlgCat.ofHom (AddMonoidAlgebra.charTwistAlgHom χ) ≫ evalZero R G B = evalZero R G B :=
  CommAlgCat.hom_ext <| evalZeroNonneg_comp_charTwistAlgHom (M := G) (R := R) (B := B) χ

variable {G}

/-- The `R`-algebra morphism `R[G₊] ⟶ R[G]` sending `Tᵃ` to `T^{f(a)}`. -/
noncomputable def discToTorus (f : AddSubmonoid.nonneg G →+ G) :
    CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)) ⟶
      CommAlgCat.of R (AddMonoidAlgebra R G) :=
  CommAlgCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R f)

/-- Evaluation of `discToTorus` on a monomial `single a r`. -/
@[simp]
theorem discToTorus_single (f : AddSubmonoid.nonneg G →+ G) (a : AddSubmonoid.nonneg G) (r : R) :
    (discToTorus R f).hom (single a r) = single (f a) r := by
  simp [discToTorus, mapDomain_single]

/-- Twisting `R[G₊]` by `χ ∘ f` and mapping along `f` agrees with mapping along `f` and twisting
`R[G]` by `χ`. -/
@[reassoc]
theorem charTwistAlgHom_comp_discToTorus (χ : Multiplicative G →* R)
    (f : AddSubmonoid.nonneg G →+ G) :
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

/-- The pair of `R`-algebras `(R[G], R)` indexed by `Bool`: the torus at `true`, the point at
`false`. -/
noncomputable abbrev pointOrTorus (R : Type w) [CommRing R] (G : Type w) [AddCommGroup G] :
    Bool → CommAlgCat.{w} R
  | true => CommAlgCat.of R (AddMonoidAlgebra R G)
  | false => CommAlgCat.of R R

variable (G : Type w) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The gluing morphism `ℤ[torus ⊔ point] ⟶ ℤ[two discs]` along `F` and an endofunctor `ψ`,
sending a torus generator `[true, t]` to
`[false, ψ.map (discToTorus R (-subtype)) ≫ t] - [true, ψ.map (discToTorus R subtype) ≫ t]`
and a point generator `[false, t]` to `[false, ψ.map (evalZero R G _) ≫ t]`. -/
noncomputable def gluing (F : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) :
    pointsSum F (fun b ↦ ψ.obj (pointOrTorus R G b)) ⋙ AddCommGrpCat.free ⟶
      pointsSum F (fun _ : Bool ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))) ⋙
        AddCommGrpCat.free where
  app c := AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun
    | ⟨true, t⟩ =>
      FreeAddCommGroup.of
        (⟨false, ψ.map (discToTorus R (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ :
          (pointsSum F fun _ : Bool ↦
            ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))).obj c) -
      FreeAddCommGroup.of
        (⟨true, ψ.map (discToTorus R (AddSubmonoid.nonneg G).subtype) ≫ t⟩ :
          (pointsSum F fun _ : Bool ↦
            ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))).obj c)
    | ⟨false, t⟩ =>
      FreeAddCommGroup.of
        (⟨false, ψ.map (evalZero R G (pointOrTorus R G false)) ≫ t⟩ :
          (pointsSum F fun _ : Bool ↦
            ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))).obj c)
  naturality _ _ f := by
    refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun y ↦ ?_
    refine (FreeAddCommGroup.lift_apply_of _ _).trans ?_
    refine Eq.trans ?_ (congrArg
      (((pointsSum F fun _ : Bool ↦
        ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))) ⋙
        AddCommGrpCat.free).map f)
      (FreeAddCommGroup.lift_apply_of _ y)).symm
    rcases y with ⟨false | true, t⟩
    · exact Eq.trans (by simp [Category.assoc]) (FreeAddCommGroup.map_of_apply _).symm
    · refine Eq.trans ?_ (map_sub _ _ _).symm
      exact congrArg₂ (· - ·)
        (Eq.trans (by simp [Category.assoc]) (FreeAddCommGroup.map_of_apply _).symm)
        (Eq.trans (by simp [Category.assoc]) (FreeAddCommGroup.map_of_apply _).symm)

/-- Action of `gluing` on a generator from the torus summand (`true`). Not a `simp` lemma: its
left-hand side is not in `simp` normal form, since `simp` rewrites the domain type via
`Functor.comp_obj` and `AddCommGrpCat.free_obj_coe`. -/
theorem gluing_app_of_true (F : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (pointOrTorus R G true) ⟶ F.obj c) :
    (gluing G F ψ).app c
      (FreeAddCommGroup.of (⟨true, t⟩ : (pointsSum F fun b ↦ ψ.obj (pointOrTorus R G b)).obj c)) =
      FreeAddCommGroup.of
        (⟨false, ψ.map (discToTorus R (-(AddSubmonoid.nonneg G).subtype)) ≫ t⟩ :
          (pointsSum F fun _ : Bool ↦
            ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))).obj c) -
      FreeAddCommGroup.of
        (⟨true, ψ.map (discToTorus R (AddSubmonoid.nonneg G).subtype) ≫ t⟩ :
          (pointsSum F fun _ : Bool ↦
            ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))).obj c) :=
  FreeAddCommGroup.lift_apply_of _ _

/-- Action of `gluing` on a generator from the point summand (`false`). Not a `simp` lemma: its
left-hand side is not in `simp` normal form, since `simp` rewrites the domain type via
`Functor.comp_obj` and `AddCommGrpCat.free_obj_coe`. -/
theorem gluing_app_of_false (F : C ⥤ CommAlgCat.{w} R)
    (ψ : CommAlgCat.{w} R ⥤ CommAlgCat.{w} R) (c : C)
    (t : ψ.obj (pointOrTorus R G false) ⟶ F.obj c) :
    (gluing G F ψ).app c
      (FreeAddCommGroup.of (⟨false, t⟩ :
        (pointsSum F fun b ↦ ψ.obj (pointOrTorus R G b)).obj c)) =
      FreeAddCommGroup.of
        (⟨false, ψ.map (evalZero R G (pointOrTorus R G false)) ≫ t⟩ :
          (pointsSum F fun _ : Bool ↦
            ψ.obj (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))).obj c) :=
  FreeAddCommGroup.lift_apply_of _ _

/-- For `ψ = 𝟭 _`, `gluing` is a monomorphism of functors. -/
instance mono_gluing (F : C ⥤ CommAlgCat.{w} R) : Mono (gluing G F (𝟭 _)) := by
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
  let r : (pointsSum F (fun _ : Bool ↦ (𝟭 _).obj
        (CommAlgCat.of R (AddMonoidAlgebra R (AddSubmonoid.nonneg G)))) ⋙
        AddCommGrpCat.free).obj c ⟶ (S ⋙ AddCommGrpCat.free).obj c :=
    AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun x ↦
      FreeAddCommGroup.of (α := S.obj c) ⟨false, pt⟩ -
        cond x.fst (Function.extend ι (fun s ↦ FreeAddCommGroup.of (α := S.obj c) ⟨true, s⟩) 0
          x.snd) 0
  refine SplitMono.mono ⟨r, AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift_ext _ _ fun y ↦ ?_⟩
  rcases y with ⟨false | true, t⟩
  · have ht : t = pt := CommAlgCat.hom_ext <| @Subsingleton.elim (R →ₐ[R] F.obj c) _ t.hom pt.hom
    refine (congrArg r (gluing_app_of_false G F (𝟭 _) c t)).trans ?_
    refine (FreeAddCommGroup.lift_apply_of _ _).trans ?_
    simp [S, ht]
    rfl
  · have hιt : discToTorus R (AddSubmonoid.nonneg G).subtype ≫ t = ι t := rfl
    refine (congrArg r (gluing_app_of_true G F (𝟭 _) c t)).trans ?_
    refine (map_sub r.hom _ _).trans ?_
    refine (congrArg₂ (· - ·) (FreeAddCommGroup.lift_apply_of _ _)
      (FreeAddCommGroup.lift_apply_of _ _)).trans ?_
    simp [S, hιt, hι.extend_apply]
    abel

variable {G}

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
    oneSub F (pointOrTorusTwist R χ) ≫ gluing G F (𝟭 _) =
      gluing G F (𝟭 _) ≫ oneSub F (discTwist R χ) := by
  refine NatTrans.ext <| funext fun c ↦ AddCommGrpCat.hom_ext <|
    FreeAddCommGroup.lift_ext _ _ fun y ↦ ?_
  rcases y with ⟨false | true, t⟩
  · refine (congrArg ((gluing G F (𝟭 _)).app c)
      (oneSub_app_of F (pointOrTorusTwist R χ) c false t)).trans ?_
    refine Eq.trans ?_ (congrArg ((oneSub F (discTwist R χ)).app c)
      (gluing_app_of_false G F (𝟭 _) c t)).symm
    refine Eq.trans ?_ (oneSub_app_of F (discTwist R χ) c false _).symm
    simp only [pointOrTorusTwist, discTwist, Category.id_comp, sub_self, Functor.id_obj,
      Functor.id_map, evalZero_comp, charTwistAlgHom_comp_evalZero]
    exact map_zero ((gluing G F (𝟭 _)).app c).hom
  · refine (congrArg ((gluing G F (𝟭 _)).app c)
      (oneSub_app_of F (pointOrTorusTwist R χ) c true t)).trans ?_
    refine Eq.trans ?_ (congrArg ((oneSub F (discTwist R χ)).app c)
      (gluing_app_of_true G F (𝟭 _) c t)).symm
    refine (map_sub ((gluing G F (𝟭 _)).app c).hom _ _).trans ?_
    refine Eq.trans ?_ (map_sub ((oneSub F (discTwist R χ)).app c).hom _ _).symm
    refine (congrArg₂ (· - ·) (gluing_app_of_true G F (𝟭 _) c t)
      (gluing_app_of_true G F (𝟭 _) c _)).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· - ·) (oneSub_app_of F (discTwist R χ) c false _)
      (oneSub_app_of F (discTwist R χ) c true _)).symm
    simp only [Functor.id_obj, Functor.id_map, pointOrTorusTwist, discTwist,
      ← charTwistAlgHom_comp_discToTorus_assoc]
    abel

end FunctorGluing

end CategoryTheory.LaurentGluing
