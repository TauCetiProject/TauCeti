/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Pushforward of graded quasicoherent algebras

For a quasi-compact quasi-separated morphism of schemes `f : Y ⟶ X` and a nonnegatively graded
quasicoherent algebra `A = ⨁ₙ Aₙ` on `Y`, the pushforward `f_* A = ⨁ₙ f_* Aₙ` is a graded
quasicoherent algebra on `X`. Its homogeneous components `f_* Aₙ` are quasicoherent because `f`
is quasi-compact and quasi-separated (Stacks Project, Tag 01LC). Its unit is
`𝒪_X ⟶ f_* 𝒪_Y ⟶ f_* A₀` and its homogeneous multiplications are

`f_* Aᵢ ⊗ f_* Aⱼ ⟶ f_* (Aᵢ ⊗ Aⱼ) ⟶ f_* Aᵢ₊ⱼ`,

built from the lax symmetric monoidal structure of pushforward of modules
(`AlgebraicGeometry.Scheme.Modules.pushforwardLaxBraided`); the algebra laws are transported by
`CategoryTheory.GradedObject.one_mul_of_laxMonoidal`, `mul_one_of_laxMonoidal`,
`mul_assoc_of_laxMonoidal` and `mul_comm_of_laxBraided`. This is the graded counterpart of the
direct-image algebra `AlgebraicGeometry.Scheme.Hom.pushforwardAlgebra`. For instance, for an
invertible sheaf `L` on `Y`, the pushforward of the graded algebra `⨁ₙ L^{⊗n}` is the section
algebra `⨁ₙ f_* L^{⊗n}` of `L` relative to `X`, the graded algebra through whose relative `Proj`
a scheme with a relatively ample invertible sheaf is recovered (SGA 1, Exposé VIII, §7).

Pushforward is right adjoint to pullback of graded quasicoherent algebras
(`GradedQuasicoherentAlgebra.pullbackPushforwardAdjunction`). In each degree, the unit
`A ⟶ f_* f^* A` and the counit `f^* f_* B ⟶ B` are those of the pullback--pushforward adjunction
of modules; they respect units and multiplications because that adjunction is monoidal
(`AlgebraicGeometry.Scheme.Modules.isMonoidal_pullbackPushforwardAdjunction`). For the section
algebra, the counit in degree `n` is the evaluation `f^* f_* L^{⊗n} ⟶ L^{⊗n}`, the datum from
which the canonical morphism from `Y` to the relative `Proj` of its section algebra is built.

## Main declarations

* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforward`: pushforward of graded
  quasicoherent algebras along a quasi-compact quasi-separated morphism;
* `GradedQuasicoherentAlgebra.pushforward_obj_obj_X`, `pushforward_obj_one`,
  `pushforward_obj_mul` and `pushforward_map_hom_hom_hom`: its homogeneous components, unit,
  homogeneous multiplications and action on morphisms, with
  `GradedQuasicoherentAlgebra.pushforward_tensorHom_comp_mul` pushing forward maps into the
  components that are compatible with the multiplication;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackPushforwardAdjunction`: pullback
  is left adjoint to pushforward, with unit and counit computed degreewise by
  `pullbackPushforwardAdjunction_unit_app_hom_hom_hom` and
  `pullbackPushforwardAdjunction_counit_app_hom_hom_hom`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §3.1 and §4.6.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* The Stacks Project, [Tag 01LC](https://stacks.math.columbia.edu/tag/01LC) (quasi-coherence of
  direct images) and [Tag 01O3](https://stacks.math.columbia.edu/tag/01O3) (relative `Proj`).
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

section Construction

variable (A : GradedQuasicoherentAlgebra Y)

/-- The homogeneous components `f_* Aₙ` of the pushforward of a graded quasicoherent algebra. -/
private abbrev pushforwardComponents : GradedObject ℕ X.Modules :=
  fun n ↦ (Scheme.Modules.pushforward f).obj (A.obj.X n)

/-- The unit `𝒪_X ⟶ f_* 𝒪_Y ⟶ f_* A₀` of the pushforward of a graded quasicoherent algebra. -/
private def pushforwardOne : 𝟙_ X.Modules ⟶ pushforwardComponents f A 0 :=
  ε (Scheme.Modules.pushforward f) ≫ (Scheme.Modules.pushforward f).map A.obj.toMon.one

/-- The homogeneous multiplication `f_* Aᵢ ⊗ f_* Aⱼ ⟶ f_* (Aᵢ ⊗ Aⱼ) ⟶ f_* Aᵢ₊ⱼ` of the
pushforward of a graded quasicoherent algebra. -/
private def pushforwardMul (i j : ℕ) :
    pushforwardComponents f A i ⊗ pushforwardComponents f A j ⟶
      pushforwardComponents f A (i + j) :=
  μ (Scheme.Modules.pushforward f) _ _ ≫
    (Scheme.Modules.pushforward f).map (A.obj.toMon.mul i j)

private lemma pushforwardMul_eq (i j : ℕ) :
    pushforwardMul f A i j =
      ((Iso.refl _).hom ⊗ₘ (Iso.refl _).hom) ≫
        μ (Scheme.Modules.pushforward f) (A.obj.X i) (A.obj.X j) ≫
          (Scheme.Modules.pushforward f).map (A.obj.toMon.mul i j) ≫ (Iso.refl _).inv := by
  rw [Iso.refl_hom, Iso.refl_hom, Iso.refl_inv, id_tensorHom_id, Category.id_comp,
    Category.comp_id]
  rfl

private lemma pushforwardOne_eq :
    pushforwardOne f A =
      ε (Scheme.Modules.pushforward f) ≫
        (Scheme.Modules.pushforward f).map A.obj.toMon.one ≫ (Iso.refl _).inv := by
  rw [Iso.refl_inv, Category.comp_id]
  rfl

end Construction

section Hom

variable {A B : GradedQuasicoherentAlgebra Y}

private lemma pushforwardOne_map (g : A ⟶ B) :
    pushforwardOne f A ≫ (Scheme.Modules.pushforward f).map (g.hom.hom.hom 0) =
      pushforwardOne f B := by
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (((Scheme.Modules.pushforward f).map_comp _ _).symm.trans
      (congrArg (Scheme.Modules.pushforward f).map (Mon.one_map g.hom.hom))))

private lemma pushforwardMul_map (g : A ⟶ B) (i j : ℕ) :
    ((Scheme.Modules.pushforward f).map (g.hom.hom.hom i) ⊗ₘ
        (Scheme.Modules.pushforward f).map (g.hom.hom.hom j)) ≫ pushforwardMul f B i j =
      pushforwardMul f A i j ≫ (Scheme.Modules.pushforward f).map (g.hom.hom.hom (i + j)) :=
  GradedObject.map_mul_of_laxMonoidal _ _ (pushforwardMul_eq f A) _ _ (pushforwardMul_eq f B)
    (fun n ↦ g.hom.hom.hom n) (fun n ↦ (Scheme.Modules.pushforward f).map (g.hom.hom.hom n))
    (fun n ↦ by rw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id])
    (Mon.map_mul g.hom.hom) i j

end Hom

variable [QuasiCompact f] [QuasiSeparated f]

section Construction

variable (A : GradedQuasicoherentAlgebra Y)

/-- The pushforward `f_* A = ⨁ₙ f_* Aₙ` of a single graded quasicoherent algebra, assembled from
its homogeneous components by `GradedQuasicoherentAlgebra.ofHomogeneous`. -/
private def pushforwardObj : GradedQuasicoherentAlgebra X :=
  ofHomogeneous (pushforwardComponents f A) (pushforwardOne f A) (pushforwardMul f A)
    (GradedObject.one_mul_of_laxMonoidal _ _ (pushforwardMul_eq f A) _ _ (pushforwardOne_eq f A)
      A.obj.toMon.one_mul)
    (GradedObject.mul_one_of_laxMonoidal _ _ (pushforwardMul_eq f A) _ _ (pushforwardOne_eq f A)
      A.obj.toMon.mul_one)
    (GradedObject.mul_assoc_of_laxMonoidal _ _ (pushforwardMul_eq f A) A.obj.toMon.mul_assoc)
    (GradedObject.mul_comm_of_laxBraided _ _ (pushforwardMul_eq f A) A.obj.mul_comm)

private theorem pushforwardObj_X :
    (pushforwardObj f A).obj.X = fun n ↦ (Scheme.Modules.pushforward f).obj (A.obj.X n) :=
  ofHomogeneous_obj_X _ _ _ _ _ _ _

private theorem one_pushforwardObj :
    (pushforwardObj f A).obj.toMon.one =
      pushforwardOne f A ≫ eqToHom (congrFun (pushforwardObj_X f A) 0).symm :=
  one_ofHomogeneous _ _ _ _ _ _ _

private theorem mul_pushforwardObj (i j : ℕ) :
    (pushforwardObj f A).obj.toMon.mul i j =
      (eqToHom (by rw [pushforwardObj_X]) :
        (pushforwardObj f A).obj.X i ⊗ (pushforwardObj f A).obj.X j ⟶ _) ≫
        pushforwardMul f A i j ≫ eqToHom (congrFun (pushforwardObj_X f A) (i + j)).symm :=
  mul_ofHomogeneous _ _ _ _ _ _ _ i j

end Construction


/-- **Pushforward of graded quasicoherent algebras.** For a quasi-compact quasi-separated
morphism of schemes `f : Y ⟶ X`, the pushforward of a graded quasicoherent algebra
`A = ⨁ₙ Aₙ` on `Y` is the graded quasicoherent algebra `f_* A = ⨁ₙ f_* Aₙ` on `X`, with unit
`𝒪_X ⟶ f_* 𝒪_Y ⟶ f_* A₀` and homogeneous multiplications
`f_* Aᵢ ⊗ f_* Aⱼ ⟶ f_* (Aᵢ ⊗ Aⱼ) ⟶ f_* Aᵢ₊ⱼ` (`pushforward_obj_one`, `pushforward_obj_mul`).
Its components are quasicoherent because `f` is quasi-compact and quasi-separated. A morphism of
graded algebras acts by pushforward in each degree (`pushforward_map_hom_hom_hom`). -/
def pushforward : GradedQuasicoherentAlgebra Y ⥤ GradedQuasicoherentAlgebra X where
  obj := pushforwardObj f
  map {A B} g := homMkOfEq (pushforwardObj_X f A) (pushforwardObj_X f B) (one_pushforwardObj f A)
    (one_pushforwardObj f B) (mul_pushforwardObj f A) (mul_pushforwardObj f B)
    (fun n ↦ (Scheme.Modules.pushforward f).map (g.hom.hom.hom n)) (pushforwardOne_map f g)
    (pushforwardMul_map f g)
  map_id _ := homMkOfEq_id _ _ _ _ _ _ fun _ ↦ (Scheme.Modules.pushforward f).map_id _
  map_comp _ _ := homMkOfEq_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ ↦
    ((Scheme.Modules.pushforward f).map_comp _ _).symm

/-- The degree-`n` component of the pushforward `f_* A` is the pushforward `f_* Aₙ` of the
degree-`n` component of `A`. -/
@[simp]
theorem pushforward_obj_obj_X (A : GradedQuasicoherentAlgebra Y) (n : ℕ) :
    ((pushforward f).obj A).obj.X n = (Scheme.Modules.pushforward f).obj (A.obj.X n) :=
  congrFun (pushforwardObj_X f A) n

/-- In degree `n`, the pushforward of a morphism `g` of graded quasicoherent algebras is the
pushforward of the degree-`n` component of `g`, up to the identifications
`pushforward_obj_obj_X`. -/
@[simp]
theorem pushforward_map_hom_hom_hom {A B : GradedQuasicoherentAlgebra Y} (g : A ⟶ B) (n : ℕ) :
    ((pushforward f).map g).hom.hom.hom n =
      eqToHom (pushforward_obj_obj_X f A n) ≫
        (Scheme.Modules.pushforward f).map (g.hom.hom.hom n) ≫
          eqToHom (pushforward_obj_obj_X f B n).symm :=
  homMkOfEq_hom_hom_hom _ _ _ _ _ _ _ _ _ n

/-- The unit of the pushforward `f_* A` is the unit `𝒪_X ⟶ f_* 𝒪_Y` of pushforward followed by
the pushforward of the unit of `A`, up to the identification `pushforward_obj_obj_X`. -/
@[simp]
theorem pushforward_obj_one (A : GradedQuasicoherentAlgebra Y) :
    ((pushforward f).obj A).obj.toMon.one =
      ε (Scheme.Modules.pushforward f) ≫ (Scheme.Modules.pushforward f).map A.obj.toMon.one ≫
        eqToHom (pushforward_obj_obj_X f A 0).symm :=
  (one_pushforwardObj f A).trans (Category.assoc _ _ _)

/-- The homogeneous multiplication of the pushforward `f_* A` is the tensor comparison
`f_* Aᵢ ⊗ f_* Aⱼ ⟶ f_* (Aᵢ ⊗ Aⱼ)` of pushforward followed by the pushforward of the homogeneous
multiplication of `A`, up to the identifications `pushforward_obj_obj_X`. -/
@[simp]
theorem pushforward_obj_mul (A : GradedQuasicoherentAlgebra Y) (i j : ℕ) :
    ((pushforward f).obj A).obj.toMon.mul i j =
      (eqToHom (pushforward_obj_obj_X f A i) ⊗ₘ eqToHom (pushforward_obj_obj_X f A j)) ≫
        μ (Scheme.Modules.pushforward f) (A.obj.X i) (A.obj.X j) ≫
          (Scheme.Modules.pushforward f).map (A.obj.toMon.mul i j) ≫
            eqToHom (pushforward_obj_obj_X f A (i + j)).symm := by
  refine (mul_pushforwardObj f A i j).trans ?_
  -- Both sides start with a transport of `f_* Aᵢ ⊗ f_* Aⱼ`; written as one `eqToHom`, they agree.
  simp only [tensorHom_def, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans,
    pushforwardMul, Category.assoc]
  rfl

/-- **Pushing forward a multiplicative family of maps.** Let `a : M ⟶ Aᵢ`, `b : N ⟶ Aⱼ` and
`c : P ⟶ Aⱼ₊ᵢ` be morphisms into the homogeneous components of `A`, compatible with a morphism
`g : M ⊗ N ⟶ P` in the sense that `(a ⊗ b) ≫ mul = g ≫ c`. Then their direct images into the
components of `f_* A` are compatible with the tensor comparison `f_* M ⊗ f_* N ⟶ f_* (M ⊗ N)` of
pushforward followed by `f_* g`. -/
theorem pushforward_tensorHom_comp_mul (A : GradedQuasicoherentAlgebra Y) {M N P : Y.Modules}
    {i j : ℕ} (a : M ⟶ A.obj.X i) (b : N ⟶ A.obj.X j) (g : M ⊗ N ⟶ P) (c : P ⟶ A.obj.X (j + i))
    (h : (a ⊗ₘ b) ≫ A.obj.toMon.mul i j ≫ eqToHom (congrArg A.obj.X (add_comm i j)) = g ≫ c) :
    (((Scheme.Modules.pushforward f).map a ≫ eqToHom (pushforward_obj_obj_X f A i).symm) ⊗ₘ
        ((Scheme.Modules.pushforward f).map b ≫ eqToHom (pushforward_obj_obj_X f A j).symm)) ≫
        ((pushforward f).obj A).obj.toMon.mul i j ≫
          eqToHom (congrArg ((pushforward f).obj A).obj.X (add_comm i j)) =
      μ (Scheme.Modules.pushforward f) M N ≫ (Scheme.Modules.pushforward f).map g ≫
        (Scheme.Modules.pushforward f).map c ≫
          eqToHom (pushforward_obj_obj_X f A (j + i)).symm := by
  rw [pushforward_obj_mul]
  -- `CommMon.toMon` is not exposed, so its projections are unfolded before rewriting.
  dsimp only [CommMon.toMon] at h ⊢
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  rw [μ_natural_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← h]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]

section Transport

variable {C D : Type*} [Category* C] [Category* D]

/-- The left triangle identity of an adjunction, with the unit and counit conjugated by
transports along equalities of objects. -/
private lemma left_triangle_eqToHom {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {M Q : C} {P R : D}
    (hP : F.obj M = P) (hQ : G.obj (F.obj M) = Q) (h₁ : P = F.obj M) (h₂ : F.obj Q = R)
    (h₃ : R = F.obj (G.obj P)) :
    (eqToHom h₁ ≫ F.map (adj.unit.app M ≫ eqToHom hQ) ≫ eqToHom h₂) ≫ eqToHom h₃ ≫
      adj.counit.app P = 𝟙 P := by
  subst hP hQ h₂
  simp

/-- The right triangle identity of an adjunction, with the unit and counit conjugated by
transports along equalities of objects. -/
private lemma right_triangle_eqToHom {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {N : D} {P S : C}
    {T : D} (hP : G.obj N = P) (h₁ : G.obj (F.obj P) = S) (h₂ : S = G.obj T)
    (h₃ : T = F.obj (G.obj N)) (h₄ : G.obj N = P) :
    (adj.unit.app P ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ G.map (eqToHom h₃ ≫ adj.counit.app N) ≫
      eqToHom h₄ = 𝟙 P := by
  subst hP h₁ h₃
  simp

end Transport

section Adjunction

section Unit

variable (A : GradedQuasicoherentAlgebra X)

private lemma pushforward_pullback_obj_X :
    ((pushforward f).obj ((pullback f).obj A)).obj.X =
      fun n ↦ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj (A.obj.X n)) :=
  funext fun n ↦ by rw [pushforward_obj_obj_X, pullback_obj_obj_X]

private lemma pushforward_pullback_obj_one :
    ((pushforward f).obj ((pullback f).obj A)).obj.toMon.one =
      (ε (Scheme.Modules.pushforward f) ≫
        (Scheme.Modules.pushforward f).map (Scheme.Modules.pullbackObjUnitIso f).inv ≫
          (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map A.obj.toMon.one)) ≫
        eqToHom (congrFun (pushforward_pullback_obj_X f A) 0).symm := by
  rw [pushforward_obj_one, pullback_obj_one]
  dsimp only [CommMon.toMon]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

private lemma pushforward_pullback_obj_mul (i j : ℕ) :
    ((pushforward f).obj ((pullback f).obj A)).obj.toMon.mul i j =
      (eqToHom (by rw [pushforward_pullback_obj_X]) :
        ((pushforward f).obj ((pullback f).obj A)).obj.X i ⊗
          ((pushforward f).obj ((pullback f).obj A)).obj.X j ⟶ _) ≫
        (μ (Scheme.Modules.pushforward f) ((Scheme.Modules.pullback f).obj (A.obj.X i))
            ((Scheme.Modules.pullback f).obj (A.obj.X j)) ≫
          (Scheme.Modules.pushforward f).map
            (CategoryTheory.inv (δ (Scheme.Modules.pullback f) (A.obj.X i) (A.obj.X j)) ≫
              (Scheme.Modules.pullback f).map (A.obj.toMon.mul i j))) ≫
        eqToHom (congrFun (pushforward_pullback_obj_X f A) (i + j)).symm := by
  rw [pushforward_obj_mul, pullback_obj_mul]
  -- `CommMon.toMon` is not exposed, so its projections are unfolded before rewriting.
  dsimp only [CommMon.toMon]
  simp only [Functor.map_comp, eqToHom_tensorHom_eqToHom, Category.assoc]
  rw [Functor.μ_comp_map_eqToHom_assoc _ (pullback_obj_obj_X f A i) (pullback_obj_obj_X f A j)]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]

/-- The unit `A ⟶ f_* f^* A` of the graded adjunction, given in each degree by the unit of the
pullback--pushforward adjunction of modules. -/
private def unitApp : A ⟶ (pushforward f).obj ((pullback f).obj A) :=
  homMkOfEq rfl (pushforward_pullback_obj_X f A) (one_eq_comp_eqToHom A)
    (pushforward_pullback_obj_one f A) (mul_eq_comp_eqToHom A) (pushforward_pullback_obj_mul f A)
    (fun n ↦ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A.obj.X n))
    (by
      dsimp only [CommMon.toMon]
      rw [← Adjunction.unit_naturality,
        ← (Scheme.Modules.pullbackPushforwardAdjunction f).unit_app_unit_comp_map_η_assoc,
        Scheme.Modules.pullback_η, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        (Scheme.Modules.pushforward f).map_id, Category.id_comp])
    (fun i j ↦ by
      dsimp only [CommMon.toMon]
      rw [← Adjunction.unit_app_tensor_comp_map_δ_assoc, ← Functor.map_comp,
        IsIso.hom_inv_id_assoc, Adjunction.unit_naturality])

private lemma unitApp_hom_hom_hom (n : ℕ) :
    (unitApp f A).hom.hom.hom n =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A.obj.X n) ≫
        eqToHom (congrFun (pushforward_pullback_obj_X f A) n).symm :=
  (homMkOfEq_hom_hom_hom _ _ _ _ _ _ _ _ _ n).trans (Category.id_comp _)

end Unit

section Counit

variable (B : GradedQuasicoherentAlgebra Y)

private lemma pullback_pushforward_obj_X :
    ((pullback f).obj ((pushforward f).obj B)).obj.X =
      fun n ↦ (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj (B.obj.X n)) :=
  funext fun n ↦ by rw [pullback_obj_obj_X, pushforward_obj_obj_X]

private lemma pullback_pushforward_obj_one :
    ((pullback f).obj ((pushforward f).obj B)).obj.toMon.one =
      ((Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map (ε (Scheme.Modules.pushforward f)) ≫
          (Scheme.Modules.pullback f).map ((Scheme.Modules.pushforward f).map B.obj.toMon.one)) ≫
        eqToHom (congrFun (pullback_pushforward_obj_X f B) 0).symm := by
  rw [pullback_obj_one, pushforward_obj_one]
  dsimp only [CommMon.toMon]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

private lemma pullback_pushforward_obj_mul (i j : ℕ) :
    ((pullback f).obj ((pushforward f).obj B)).obj.toMon.mul i j =
      (eqToHom (by rw [pullback_pushforward_obj_X]) :
        ((pullback f).obj ((pushforward f).obj B)).obj.X i ⊗
          ((pullback f).obj ((pushforward f).obj B)).obj.X j ⟶ _) ≫
        (CategoryTheory.inv (δ (Scheme.Modules.pullback f)
            ((Scheme.Modules.pushforward f).obj (B.obj.X i))
            ((Scheme.Modules.pushforward f).obj (B.obj.X j))) ≫
          (Scheme.Modules.pullback f).map
            (μ (Scheme.Modules.pushforward f) (B.obj.X i) (B.obj.X j) ≫
              (Scheme.Modules.pushforward f).map (B.obj.toMon.mul i j))) ≫
        eqToHom (congrFun (pullback_pushforward_obj_X f B) (i + j)).symm := by
  rw [pullback_obj_mul, pushforward_obj_mul]
  -- `CommMon.toMon` is not exposed, so its projections are unfolded before rewriting.
  dsimp only [CommMon.toMon]
  simp only [Functor.map_comp, eqToHom_tensorHom_eqToHom, Category.assoc]
  rw [Functor.inv_δ_comp_map_eqToHom_assoc _ (pushforward_obj_obj_X f B i)
    (pushforward_obj_obj_X f B j)]
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]

/-- The counit `f^* f_* B ⟶ B` of the graded adjunction, given in each degree by the counit of
the pullback--pushforward adjunction of modules. -/
private def counitApp : (pullback f).obj ((pushforward f).obj B) ⟶ B :=
  homMkOfEq (pullback_pushforward_obj_X f B) rfl (pullback_pushforward_obj_one f B)
    (one_eq_comp_eqToHom B) (pullback_pushforward_obj_mul f B) (mul_eq_comp_eqToHom B)
    (fun n ↦ (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app (B.obj.X n))
    (by
      dsimp only [CommMon.toMon]
      rw [Category.assoc, Category.assoc, Adjunction.counit_naturality,
        (Scheme.Modules.pullbackPushforwardAdjunction f).map_ε_comp_counit_app_unit_assoc,
        Scheme.Modules.pullback_η, Iso.inv_hom_id_assoc])
    (fun i j ↦ by
      dsimp only [CommMon.toMon]
      rw [Functor.map_comp, Category.assoc, Category.assoc, Adjunction.counit_naturality,
        Adjunction.map_μ_comp_counit_app_tensor_assoc, IsIso.inv_hom_id_assoc])

private lemma counitApp_hom_hom_hom (n : ℕ) :
    (counitApp f B).hom.hom.hom n =
      eqToHom (congrFun (pullback_pushforward_obj_X f B) n) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app (B.obj.X n) :=
  (homMkOfEq_hom_hom_hom _ _ _ _ _ _ _ _ _ n).trans (by rw [eqToHom_refl, Category.comp_id])

end Counit

/-- **The pullback--pushforward adjunction of graded quasicoherent algebras.** Along a
quasi-compact quasi-separated morphism `f : Y ⟶ X`, pullback of graded quasicoherent algebras is
left adjoint to pushforward. In each degree, the unit `A ⟶ f_* f^* A` and the counit
`f^* f_* B ⟶ B` are the unit and counit of the pullback--pushforward adjunction of modules
(`pullbackPushforwardAdjunction_unit_app_hom_hom_hom`,
`pullbackPushforwardAdjunction_counit_app_hom_hom_hom`); they are morphisms of graded algebras
because that adjunction is monoidal. -/
def pullbackPushforwardAdjunction : pullback f ⊣ pushforward f where
  unit :=
    { app := unitApp f
      naturality := fun A A' g ↦ hom_ext _ _ fun n ↦ by
        simp only [Functor.id_map, Functor.comp_map, comp_hom_hom_hom, unitApp_hom_hom_hom,
          pushforward_map_hom_hom_hom, pullback_map_hom_hom_hom]
        generalize g.hom.hom.hom n = φ
        -- `CommMon.toMon` is not exposed; unfolding it puts the component `φ` and the goal on
        -- the same objects, so that the naturality of the module adjunction applies.
        dsimp only [CommMon.toMon] at φ ⊢
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        rw [eqToHom_trans]
        exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality_assoc φ _).symm }
  counit :=
    { app := counitApp f
      naturality := fun B B' g ↦ hom_ext _ _ fun n ↦ by
        simp only [Functor.id_map, Functor.comp_map, comp_hom_hom_hom, counitApp_hom_hom_hom,
          pushforward_map_hom_hom_hom, pullback_map_hom_hom_hom]
        generalize g.hom.hom.hom n = φ
        -- `CommMon.toMon` is not exposed; unfolding it puts the component `φ` and the goal on
        -- the same objects, so that the naturality of the module adjunction applies.
        dsimp only [CommMon.toMon] at φ ⊢
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        exact congrArg (eqToHom _ ≫ ·)
          ((Scheme.Modules.pullbackPushforwardAdjunction f).counit_naturality φ) }
  left_triangle_components A := hom_ext _ _ fun n ↦ by
    simp only [comp_hom_hom_hom, ObjectProperty.FullSubcategory.id_hom, CommMon.id_hom,
      GradedObject.categoryOfGradedObjects_id, unitApp_hom_hom_hom, counitApp_hom_hom_hom,
      pullback_map_hom_hom_hom]
    -- `CommMon.toMon` is not exposed; unfolding it identifies the identity's object.
    dsimp only [CommMon.toMon]
    exact left_triangle_eqToHom _ (pullback_obj_obj_X f A n).symm _ _ _ _
  right_triangle_components B := hom_ext _ _ fun n ↦ by
    simp only [comp_hom_hom_hom, ObjectProperty.FullSubcategory.id_hom, CommMon.id_hom,
      GradedObject.categoryOfGradedObjects_id, unitApp_hom_hom_hom, counitApp_hom_hom_hom,
      pushforward_map_hom_hom_hom]
    dsimp only [CommMon.toMon]
    exact right_triangle_eqToHom _ (pushforward_obj_obj_X f B n).symm _ _ _ _

/-- In degree `n`, the unit `A ⟶ f_* f^* A` of the graded adjunction is the unit
`Aₙ ⟶ f_* f^* Aₙ` of the pullback--pushforward adjunction of modules, up to the identification of
the degree-`n` component of `f_* f^* A`. -/
@[simp]
theorem pullbackPushforwardAdjunction_unit_app_hom_hom_hom (A : GradedQuasicoherentAlgebra X)
    (n : ℕ) :
    ((pullbackPushforwardAdjunction f).unit.app A).hom.hom.hom n =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A.obj.X n) ≫
        eqToHom ((pushforward_obj_obj_X f _ n).trans
          (congrArg _ (pullback_obj_obj_X f A n))).symm :=
  unitApp_hom_hom_hom f A n

/-- In degree `n`, the counit `f^* f_* B ⟶ B` of the graded adjunction is the counit
`f^* f_* Bₙ ⟶ Bₙ` of the pullback--pushforward adjunction of modules, up to the identification
of the degree-`n` component of `f^* f_* B`. -/
@[simp]
theorem pullbackPushforwardAdjunction_counit_app_hom_hom_hom (B : GradedQuasicoherentAlgebra Y)
    (n : ℕ) :
    ((pullbackPushforwardAdjunction f).counit.app B).hom.hom.hom n =
      eqToHom ((pullback_obj_obj_X f _ n).trans (congrArg _ (pushforward_obj_obj_X f B n))) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app (B.obj.X n) :=
  counitApp_hom_hom_hom f B n

end Adjunction

end GradedQuasicoherentAlgebra

end

end AlgebraicGeometry

end TauCeti
