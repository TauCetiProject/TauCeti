/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.DirectSum
public import TauCeti.AlgebraicGeometry.RelativeSpec.PullbackAlgebra
public import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Pullback of graded quasicoherent algebras

For a morphism of schemes `f : Y ⟶ X` and a nonnegatively graded quasicoherent algebra
`A = ⨁ₙ Aₙ` on `X`, the pullback `f^* A = ⨁ₙ f^* Aₙ` is a graded quasicoherent algebra on `Y`.
Its homogeneous components are the pullbacks `f^* Aₙ`, its unit is `𝒪_Y ≅ f^* 𝒪_X ⟶ f^* A₀`, and
its homogeneous multiplications are

`f^* Aᵢ ⊗ f^* Aⱼ ≅ f^* (Aᵢ ⊗ Aⱼ) ⟶ f^* Aᵢ₊ⱼ`,

where the first map inverts the tensor comparison of pullback, which is an isomorphism for all
module sheaves (Stacks Project, Tag 03EL). This is base change of graded algebras along
`f`, the graded counterpart of `TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.pullback`. It is
the algebraic side of base change for graded relative spectra, such as the linear scheme
`Spec_X (Sym F)`.

The algebra laws of `f^* A` are those of `A`, stated for its unit and homogeneous
multiplications as morphisms of quasicoherent sheaves (`GradedQuasicoherentAlgebra.one` and
`GradedQuasicoherentAlgebra.mul`), transported along the strong symmetric monoidal pullback of
quasicoherent sheaves to modules on `Y`, by the transport lemmas
`CategoryTheory.GradedObject.one_mul_of_laxMonoidal`, `mul_one_of_laxMonoidal`,
`mul_assoc_of_laxMonoidal` and `mul_comm_of_laxBraided`.

Pullback along the identity and along a composite are identified with the identity and with the
composite of pullbacks (`pullbackId`, `pullbackComp`), degree by degree through the corresponding
comparisons for modules, and the composition comparisons are associative
(`pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app`). Around a commutative square
`t ≫ r = l ≫ b` these give the comparison `t^* r^* ≅ l^* b^*` of the two composite pullbacks
(`pullbackCompIsoOfCommSq`); these comparisons compose along adjacent squares and are carried by
pullback along `d` to the comparison around the square `(d ≫ t) ≫ r = (d ≫ l) ≫ b`
(`pullback_map_pullbackCompIsoOfCommSq_hom_app`).

For `r₁, r₂ : K ⟶ S'` with `r₁ ≫ p = r₂ ≫ p`, such as the projections of the kernel pair of
`p : S' ⟶ S`, the comparison `r₁^* p^* B ≅ r₂^* p^* B` is the canonical gluing of the pullback of
an algebra `B` on `S`. It satisfies the cocycle and unit conditions of a descent datum
(`cocycle_pullbackCompIsoOfCommSq`, `pullback_map_pullbackCompIsoOfCommSq_hom_app_of_commSq`),
and so does every gluing that an isomorphism `p^* B ≅ P` carries to it
(`cocycle_of_pullback_map_comp_eq`, `pullback_map_eq_of_pullback_map_comp_eq`). This applies to
gluings of graded algebras known to be isomorphic to the pullback of an algebra on `S`, such as
the gluing of the section algebra of a descended polarisation.

Pullback commutes with the two ways of forgetting structure. Pulling back commutes with taking
homogeneous components (`pullbackDegreeIso`); in particular the degree-one component of `f^* A` is
the pullback of the degree-one component of `A`. The underlying direct-sum algebra of `f^* A` is
the pullback of the direct-sum algebra, `f^* (⨁ₙ Aₙ) ≅ ⨁ₙ f^* Aₙ` as quasicoherent algebras
(`pullbackToQuasicoherentAlgebraIso`), because pullback preserves direct sums. These are the
comparisons through which base change of graded relative spectra, such as linear schemes, reduces
to base change of relative spectra.

## Main declarations

* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullback`: pullback of graded
  quasicoherent algebras along a morphism of schemes;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullback_obj_obj_X`,
  `pullback_obj_one`, `pullback_obj_mul` and `pullback_map_hom_hom_hom`: its homogeneous
  components, unit, homogeneous multiplications and action on morphisms;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackHomComponent`: the degree-`n`
  component `f^* Bₙ ⟶ f^* Cₙ` of a morphism `f^* B ⟶ f^* C` of graded algebras, which determines
  the morphism (`eq_of_pullbackHomComponent_eq`) and preserves the pulled-back unit and
  multiplications;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackId` and
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackComp`: its identity and
  composition isomorphisms, given in each degree by Mathlib's `Scheme.Modules.pullbackId` and
  `Scheme.Modules.pullbackComp`;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq`: the comparison
  of the two composite pullbacks around a commutative square, given in each degree by
  `Scheme.Modules.pullbackCompIsoOfCommSq`;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.cocycle_of_pullback_map_comp_eq` and
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullback_map_eq_of_pullback_map_comp_eq`:
  a gluing carried to the canonical gluing of a pullback by an isomorphism satisfies the cocycle
  and unit conditions;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackDegreeIso`: the degree-`n`
  component of `f^* A` is the pullback of the degree-`n` component of `A`, naturally in `A`,
  compatibly with composition of pullbacks
  (`pullbackDegreeIso_inv_app_comp_degree_map_pullbackComp_inv_app`);
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso`: the
  isomorphism `f^* (⨁ₙ Aₙ) ≅ ⨁ₙ f^* Aₙ` of quasicoherent algebras, natural in `A`, whose inverse
  is the pullback of the inclusion of `Aₙ` on the summand `f^* Aₙ`
  (`ιTotal_pullbackToQuasicoherentAlgebraIso_inv_app`);
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.ιTotal_comp_pullbackHomEquiv`: the
  transpose `⨁ₙ Aₙ ⟶ f_* B` of an algebra map `⨁ₙ f^* Aₙ ⟶ B`, on the summand `Aₙ`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §1.5 and §8.
* The Stacks Project, [Tag 01LQ](https://stacks.math.columbia.edu/tag/01LQ) (relative spectrum as
  a functor).
* The Stacks Project, [Tag 03EL](https://stacks.math.columbia.edu/tag/03EL) (pullback of tensor
  products).
-/

public section

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Pullback of quasicoherent sheaves on `X` to modules on `Y`, a strong symmetric monoidal
functor. -/
private abbrev pullbackQ : QuasicoherentSheaf X ⥤ Y.Modules :=
  QuasicoherentSheaf.toModules X ⋙ Scheme.Modules.pullback f

variable (A : GradedQuasicoherentAlgebra X)

/-- The pullback of the underlying module of the degree-`n` component of `A` is the pullback of
that component as a quasicoherent sheaf. -/
private def pullbackComponentIso (n : ℕ) :
    (Scheme.Modules.pullback f).obj (A.obj.X n) ≅ (pullbackQ f).obj ((degree n).obj A) :=
  eqToIso (congrArg (Scheme.Modules.pullback f).obj (degree_obj_obj A n).symm)

/-- The unit `𝒪_Y ≅ f^* 𝒪_X ⟶ f^* A₀` of the pullback of a graded quasicoherent algebra. -/
private def pullbackOne :
    𝟙_ Y.Modules ⟶ (Scheme.Modules.pullback f).obj (A.obj.X 0) :=
  ε (pullbackQ f) ≫ (pullbackQ f).map A.one ≫ (pullbackComponentIso f A 0).inv

/-- The homogeneous multiplication `f^* Aᵢ ⊗ f^* Aⱼ ≅ f^* (Aᵢ ⊗ Aⱼ) ⟶ f^* Aᵢ₊ⱼ` of the pullback of
a graded quasicoherent algebra. -/
private def pullbackMul (i j : ℕ) :
    (Scheme.Modules.pullback f).obj (A.obj.X i) ⊗ (Scheme.Modules.pullback f).obj (A.obj.X j) ⟶
      (Scheme.Modules.pullback f).obj (A.obj.X (i + j)) :=
  ((pullbackComponentIso f A i).hom ⊗ₘ (pullbackComponentIso f A j).hom) ≫
    μ (pullbackQ f) ((degree i).obj A) ((degree j).obj A) ≫ (pullbackQ f).map (A.mul i j) ≫
      (pullbackComponentIso f A (i + j)).inv

private lemma pullbackOne_def :
    pullbackOne f A = (Scheme.Modules.pullbackObjUnitIso f).inv ≫
      (Scheme.Modules.pullback f).map A.obj.toMon.one := by
  simp only [pullbackOne, Scheme.Modules.pullbackToModules_ε]
  -- `pullbackQ f` acts on morphisms of quasicoherent sheaves by pullback of the underlying maps.
  exact congrArg (_ ≫ ·) (eq_of_heq ((comp_eqToHom_heq _
    (congrArg (Scheme.Modules.pullback f).obj (degree_obj_obj A 0).symm).symm).trans
      (Functor.map_heq _ rfl (degree_obj_obj A 0)
        ((heq_of_eq A.one_hom).trans (comp_eqToHom_heq _ _)))))

private lemma pullbackMul_def (i j : ℕ) :
    pullbackMul f A i j =
      inv (δ (Scheme.Modules.pullback f) (A.obj.X i) (A.obj.X j)) ≫
        (Scheme.Modules.pullback f).map (A.obj.toMon.mul i j) := by
  simp only [pullbackMul, Scheme.Modules.pullbackToModules_μ,
    ← Functor.Monoidal.inv_δ (Scheme.Modules.pullback f)
      ((degree i).obj A).obj ((degree j).obj A).obj]
  -- The transport lemma needs invertibility at the degree objects with their scheme-module carrier.
  have := Scheme.Modules.isIso_pullback_δ f ((degree i).obj A).obj ((degree j).obj A).obj
  exact Functor.eqToHom_conjugate_inv_δ_comp_map (C := X.Modules) (D := Y.Modules)
    (Scheme.Modules.pullback f) (degree_obj_obj A i).symm
    (degree_obj_obj A j).symm (degree_obj_obj A (i + j)).symm _ _ (A.mul_hom i j)

/-- The homogeneous components `f^* Aₙ` of the pullback of a graded quasicoherent algebra. -/
private abbrev pullbackComponents : GradedObject ℕ Y.Modules :=
  fun n ↦ (Scheme.Modules.pullback f).obj (A.obj.X n)

private lemma pullbackOne_mul (n : ℕ) :
    (pullbackOne f A ▷ pullbackComponents f A n) ≫ pullbackMul f A 0 n =
      (λ_ (pullbackComponents f A n)).hom ≫
        eqToHom (congrArg (pullbackComponents f A) (zero_add n).symm) :=
  GradedObject.one_mul_of_laxMonoidal (F := pullbackQ f) (X := fun n ↦ (degree n).obj A)
    (Y := pullbackComponents f A) (e := pullbackComponentIso f A) A.mul (pullbackMul f A)
    (fun _ _ ↦ rfl) A.one (pullbackOne f A) rfl A.one_mul n

private lemma pullbackMul_one (n : ℕ) :
    (pullbackComponents f A n ◁ pullbackOne f A) ≫ pullbackMul f A n 0 =
      (ρ_ (pullbackComponents f A n)).hom ≫
        eqToHom (congrArg (pullbackComponents f A) (add_zero n).symm) :=
  GradedObject.mul_one_of_laxMonoidal (F := pullbackQ f) (X := fun n ↦ (degree n).obj A)
    (Y := pullbackComponents f A) (e := pullbackComponentIso f A) A.mul (pullbackMul f A)
    (fun _ _ ↦ rfl) A.one (pullbackOne f A) rfl A.mul_one n

private lemma pullbackMul_assoc (i j k : ℕ) :
    (pullbackMul f A i j ▷ pullbackComponents f A k) ≫ pullbackMul f A (i + j) k =
      (α_ _ _ _).hom ≫ (pullbackComponents f A i ◁ pullbackMul f A j k) ≫
        pullbackMul f A i (j + k) ≫
          eqToHom (congrArg (pullbackComponents f A) (add_assoc i j k).symm) :=
  GradedObject.mul_assoc_of_laxMonoidal (F := pullbackQ f) (X := fun n ↦ (degree n).obj A)
    (Y := pullbackComponents f A) (e := pullbackComponentIso f A) A.mul (pullbackMul f A)
    (fun _ _ ↦ rfl) A.mul_assoc i j k

private lemma pullbackMul_comm (i j : ℕ) :
    (β_ (pullbackComponents f A i) (pullbackComponents f A j)).hom ≫ pullbackMul f A j i =
      pullbackMul f A i j ≫ eqToHom (congrArg (pullbackComponents f A) (add_comm i j)) :=
  GradedObject.mul_comm_of_laxBraided (F := pullbackQ f) (X := fun n ↦ (degree n).obj A)
    (Y := pullbackComponents f A) (e := pullbackComponentIso f A) A.mul (pullbackMul f A)
    (fun _ _ ↦ rfl) A.mul_comm i j

/-- The pullback `f^* A = ⨁ₙ f^* Aₙ` of a single graded quasicoherent algebra, assembled from its
homogeneous components by `GradedQuasicoherentAlgebra.ofHomogeneous`. -/
private def pullbackObj : GradedQuasicoherentAlgebra Y :=
  ofHomogeneous (pullbackComponents f A) (pullbackOne f A) (pullbackMul f A)
    (pullbackOne_mul f A) (pullbackMul_one f A) (pullbackMul_assoc f A) (pullbackMul_comm f A)

private theorem pullbackObj_X :
    (pullbackObj f A).obj.X = fun n ↦ (Scheme.Modules.pullback f).obj (A.obj.X n) :=
  ofHomogeneous_obj_X _ _ _ _ _ _ _

private theorem one_pullbackObj :
    (pullbackObj f A).obj.toMon.one =
      pullbackOne f A ≫ eqToHom (congrFun (pullbackObj_X f A) 0).symm :=
  one_ofHomogeneous _ _ _ _ _ _ _

private theorem mul_pullbackObj (i j : ℕ) :
    (pullbackObj f A).obj.toMon.mul i j =
      (eqToHom (by rw [pullbackObj_X]) :
        (pullbackObj f A).obj.X i ⊗ (pullbackObj f A).obj.X j ⟶ _) ≫
        pullbackMul f A i j ≫ eqToHom (congrFun (pullbackObj_X f A) (i + j)).symm :=
  mul_ofHomogeneous _ _ _ _ _ _ _ i j

section Hom

variable {A} {B : GradedQuasicoherentAlgebra X}

/-- In degree `n`, the pullback of a morphism of graded quasicoherent algebras, read through
`pullbackComponentIso`, is the pullback of its degree-`n` component. -/
private lemma pullback_map_degree_map (g : A ⟶ B) (n : ℕ) :
    (Scheme.Modules.pullback f).map (g.hom.hom.hom n) =
      (pullbackComponentIso f A n).hom ≫ (pullbackQ f).map ((degree n).map g) ≫
        (pullbackComponentIso f B n).inv :=
  -- `pullbackQ f` acts on morphisms of quasicoherent sheaves by pullback of the underlying maps.
  (conj_eqToHom_iff_heq _ _ (congrArg (Scheme.Modules.pullback f).obj (degree_obj_obj A n).symm)
    (congrArg (Scheme.Modules.pullback f).obj (degree_obj_obj B n).symm)).mpr
      (Functor.map_heq _ (degree_obj_obj A n).symm (degree_obj_obj B n).symm
        ((conj_eqToHom_iff_heq _ _ (degree_obj_obj A n) (degree_obj_obj B n)).mp
          (degree_map_hom g n)).symm)

private lemma pullbackOne_map (g : A ⟶ B) :
    pullbackOne f A ≫ (Scheme.Modules.pullback f).map (g.hom.hom.hom 0) = pullbackOne f B := by
  rw [pullbackOne_def, pullbackOne_def]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (((Scheme.Modules.pullback f).map_comp _ _).symm.trans
      (congrArg (Scheme.Modules.pullback f).map (Mon.one_map g.hom.hom))))

private lemma pullbackMul_map (g : A ⟶ B) (i j : ℕ) :
    ((Scheme.Modules.pullback f).map (g.hom.hom.hom i) ⊗ₘ
        (Scheme.Modules.pullback f).map (g.hom.hom.hom j)) ≫ pullbackMul f B i j =
      pullbackMul f A i j ≫ (Scheme.Modules.pullback f).map (g.hom.hom.hom (i + j)) :=
  GradedObject.map_mul_of_laxMonoidal (F := pullbackQ f) (X := fun n ↦ (degree n).obj A)
    (Y := pullbackComponents f A) (e := pullbackComponentIso f A) A.mul (pullbackMul f A)
    (fun _ _ ↦ rfl) (X' := fun n ↦ (degree n).obj B) (Y' := pullbackComponents f B)
    (e' := pullbackComponentIso f B) B.mul (pullbackMul f B) (fun _ _ ↦ rfl)
    (fun n ↦ (degree n).map g)
    (fun n ↦ (Scheme.Modules.pullback f).map (g.hom.hom.hom n))
    (pullback_map_degree_map f g)
    (GradedQuasicoherentAlgebra.map_mul g) i j

end Hom

/-- **Pullback of graded quasicoherent algebras.** For a morphism of schemes `f : Y ⟶ X`, the
pullback of a graded quasicoherent algebra `A = ⨁ₙ Aₙ` on `X` is the graded quasicoherent algebra
`f^* A = ⨁ₙ f^* Aₙ` on `Y`, with unit `𝒪_Y ≅ f^* 𝒪_X ⟶ f^* A₀` and homogeneous multiplications
`f^* Aᵢ ⊗ f^* Aⱼ ≅ f^* (Aᵢ ⊗ Aⱼ) ⟶ f^* Aᵢ₊ⱼ` (`pullback_obj_one`, `pullback_obj_mul`). A morphism
of graded algebras acts by pullback in each degree (`pullback_map_hom_hom_hom`). -/
def pullback : GradedQuasicoherentAlgebra X ⥤ GradedQuasicoherentAlgebra Y where
  obj := pullbackObj f
  map {A B} g := homMkOfEq (pullbackObj_X f A) (pullbackObj_X f B) (one_pullbackObj f A)
    (one_pullbackObj f B) (mul_pullbackObj f A) (mul_pullbackObj f B)
    (fun n ↦ (Scheme.Modules.pullback f).map (g.hom.hom.hom n)) (pullbackOne_map f g)
    (pullbackMul_map f g)
  map_id _ := homMkOfEq_id _ _ _ _ _ _ fun _ ↦ (Scheme.Modules.pullback f).map_id _
  map_comp _ _ := homMkOfEq_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ ↦
    ((Scheme.Modules.pullback f).map_comp _ _).symm

/-- The degree-`n` component of the pullback `f^* A` is the pullback `f^* Aₙ` of the degree-`n`
component of `A`. -/
@[simp]
theorem pullback_obj_obj_X (A : GradedQuasicoherentAlgebra X) (n : ℕ) :
    ((pullback f).obj A).obj.X n = (Scheme.Modules.pullback f).obj (A.obj.X n) :=
  congrFun (pullbackObj_X f A) n

/-- In degree `n`, the pullback of a morphism `g` of graded quasicoherent algebras is the pullback
of the degree-`n` component of `g`, up to the identifications `pullback_obj_obj_X`. -/
@[simp]
theorem pullback_map_hom_hom_hom {A B : GradedQuasicoherentAlgebra X} (g : A ⟶ B) (n : ℕ) :
    ((pullback f).map g).hom.hom.hom n =
      eqToHom (pullback_obj_obj_X f A n) ≫ (Scheme.Modules.pullback f).map (g.hom.hom.hom n) ≫
        eqToHom (pullback_obj_obj_X f B n).symm :=
  homMkOfEq_hom_hom_hom _ _ _ _ _ _ _ _ _ n

/-- The unit of the pullback `f^* A` is the pullback of the unit of `A`, preceded by the
identification `𝒪_Y ≅ f^* 𝒪_X`, up to the identification `pullback_obj_obj_X`. -/
@[simp]
theorem pullback_obj_one (A : GradedQuasicoherentAlgebra X) :
    ((pullback f).obj A).obj.toMon.one =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map A.obj.toMon.one ≫
          eqToHom (pullback_obj_obj_X f A 0).symm :=
  (one_pullbackObj f A).trans
    ((congrArg (· ≫ _) (pullbackOne_def f A)).trans (Category.assoc _ _ _))

/-- If the unit `𝒪_X ⟶ A₀` of `A` is an isomorphism, so is the unit `𝒪_Y ⟶ f^* A₀` of the
pullback `f^* A`. -/
instance isIso_one_pullback_obj (A : GradedQuasicoherentAlgebra X) [IsIso A.obj.toMon.one] :
    IsIso ((pullback f).obj A).obj.toMon.one := by
  rw [pullback_obj_one]
  have : IsIso ((Scheme.Modules.pullback f).map A.obj.toMon.one) := Functor.map_isIso _ _
  -- The transport `eqToHom` is stated in the category of graded components, where instance
  -- search does not find `IsIso (eqToHom _)`, so it is supplied through `eqToIso`.
  exact IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' this (eqToIso (pullback_obj_obj_X f A 0).symm).isIso_hom)

/-- The homogeneous multiplication of the pullback `f^* A` is the pullback of that of `A`,
preceded by the inverse of the tensor comparison `f^* (Aᵢ ⊗ Aⱼ) ≅ f^* Aᵢ ⊗ f^* Aⱼ`, up to the
identifications `pullback_obj_obj_X`. -/
@[simp]
theorem pullback_obj_mul (A : GradedQuasicoherentAlgebra X) (i j : ℕ) :
    ((pullback f).obj A).obj.toMon.mul i j =
      (eqToHom (pullback_obj_obj_X f A i) ⊗ₘ eqToHom (pullback_obj_obj_X f A j)) ≫
        inv (δ (Scheme.Modules.pullback f) (A.obj.X i) (A.obj.X j)) ≫
          (Scheme.Modules.pullback f).map (A.obj.toMon.mul i j) ≫
            eqToHom (pullback_obj_obj_X f A (i + j)).symm := by
  refine (mul_pullbackObj f A i j).trans
    ((congrArg (_ ≫ · ≫ _) (pullbackMul_def f A i j)).trans ?_)
  -- Both sides start with a transport `f^* Aᵢ ⊗ f^* Aⱼ`; written as one `eqToHom`, they agree.
  simp only [tensorHom_def, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

/-- The degree-`n` component of the pullback `f^* A` and the pullback of the degree-`n`
component of `A` have the same underlying module `f^* Aₙ`. -/
private lemma degree_pullback_obj_obj (A : GradedQuasicoherentAlgebra X) (n : ℕ) :
    ((degree n).obj ((pullback f).obj A)).obj =
      ((QuasicoherentSheaf.pullback f).obj ((degree n).obj A)).obj :=
  ((degree_obj_obj _ n).trans (pullback_obj_obj_X f A n)).trans
    ((QuasicoherentSheaf.pullback_obj_obj f _).trans (congrArg _ (degree_obj_obj A n))).symm

/-- In degree `n`, pulling back a morphism of graded algebras and then taking its component agrees
with taking its component and then pulling back, up to the identifications of the objects. -/
private lemma degree_map_pullback_map_hom_heq {A B : GradedQuasicoherentAlgebra X} (g : A ⟶ B)
    (n : ℕ) :
    ((degree n).map ((pullback f).map g)).hom ≍
      ((QuasicoherentSheaf.pullback f).map ((degree n).map g)).hom :=
  -- Each side is a pullback of the component `g.hom.hom.hom n`, conjugated by transports.
  ((heq_of_eq (degree_map_hom _ n)).trans ((eqToHom_comp_heq _ _).trans
    (comp_eqToHom_heq _ _))).trans <|
  ((heq_of_eq (pullback_map_hom_hom_hom f g n)).trans ((eqToHom_comp_heq _ _).trans
    (comp_eqToHom_heq _ _))).trans <|
  (Functor.map_heq (Scheme.Modules.pullback f) (degree_obj_obj A n).symm
    (degree_obj_obj B n).symm ((heq_of_eq (degree_map_hom g n)).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))).symm).trans <|
  ((heq_of_eq (QuasicoherentSheaf.pullback_map_hom f _)).trans ((eqToHom_comp_heq _ _).trans
    (comp_eqToHom_heq _ _))).symm

/-- Taking the degree-`n` component commutes with pullback: the degree-`n` component of the
pullback `f^* A` of a graded quasicoherent algebra is the pullback of its degree-`n` component,
naturally in `A`. -/
def pullbackDegreeIso (n : ℕ) :
    pullback f ⋙ degree n ≅ degree n ⋙ QuasicoherentSheaf.pullback f :=
  NatIso.ofComponents
    (fun A ↦ ObjectProperty.isoMk _ (eqToIso (degree_pullback_obj_obj f A n)))
    (fun g ↦ ObjectProperty.hom_ext _ (eq_of_heq
      ((comp_eqToHom_heq _ (degree_pullback_obj_obj f _ n)).trans
        ((degree_map_pullback_map_hom_heq f g n).trans
          (eqToHom_comp_heq _ (degree_pullback_obj_obj f _ n)).symm))))

/-- The component of `pullbackDegreeIso` at `A` is the identification of the degree-`n` component
of `f^* A` with the pullback of the degree-`n` component of `A`. -/
@[simp]
theorem pullbackDegreeIso_hom_app_hom (n : ℕ) (A : GradedQuasicoherentAlgebra X) :
    ((pullbackDegreeIso f n).hom.app A).hom =
      eqToHom (((degree_obj_obj _ n).trans (pullback_obj_obj_X f A n)).trans
        ((QuasicoherentSheaf.pullback_obj_obj f _).trans (congrArg _ (degree_obj_obj A n))).symm) :=
  (rfl)

/-- The inverse component of `pullbackDegreeIso` at `A` is the identification of the pullback of
the degree-`n` component of `A` with the degree-`n` component of `f^* A`. -/
@[simp]
theorem pullbackDegreeIso_inv_app_hom (n : ℕ) (A : GradedQuasicoherentAlgebra X) :
    ((pullbackDegreeIso f n).inv.app A).hom =
      eqToHom (((QuasicoherentSheaf.pullback_obj_obj f _).trans
        (congrArg _ (degree_obj_obj A n))).trans
          ((degree_obj_obj _ n).trans (pullback_obj_obj_X f A n)).symm) :=
  (rfl)

section IdComp

variable {Z : Scheme.{u}}

/-- `pullback_obj_one`, bracketed as required by `isoMkOfEq`. -/
private lemma pullback_obj_one_eq :
    ((pullback f).obj A).obj.toMon.one =
      ((Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map A.obj.toMon.one) ≫
          eqToHom (pullback_obj_obj_X f A 0).symm := by
  rw [pullback_obj_one, Category.assoc]

/-- The homogeneous components of the pullback `f^* A`, as one family, in the form required by
`isoMkOfEq`. -/
private lemma pullback_obj_X :
    ((pullback f).obj A).obj.X = fun n ↦ (Scheme.Modules.pullback f).obj (A.obj.X n) :=
  pullbackObj_X f A

/-- `pullback_obj_mul`, with a single transport on the source, bracketed as required by
`isoMkOfEq`. -/
private lemma pullback_obj_mul_eq (i j : ℕ) :
    ((pullback f).obj A).obj.toMon.mul i j =
      (eqToHom (by rw [pullback_obj_X]) :
        ((pullback f).obj A).obj.X i ⊗ ((pullback f).obj A).obj.X j ⟶ _) ≫
        (inv (δ (Scheme.Modules.pullback f) (A.obj.X i) (A.obj.X j)) ≫
          (Scheme.Modules.pullback f).map (A.obj.toMon.mul i j)) ≫
            eqToHom (pullback_obj_obj_X f A (i + j)).symm :=
  (mul_pullbackObj f A i j).trans (congrArg (_ ≫ · ≫ _) (pullbackMul_def f A i j))

/-- The component at `P` of `pullbackId`, given degreewise by `Scheme.Modules.pullbackId`. -/
private def pullbackIdApp (P : GradedQuasicoherentAlgebra X) : (pullback (𝟙 X)).obj P ≅ P :=
  isoMkOfEq (pullback_obj_X (𝟙 X) P) rfl (pullback_obj_one_eq (𝟙 X) P)
    (one_eq_comp_eqToHom P) (pullback_obj_mul_eq (𝟙 X) P) (mul_eq_comp_eqToHom P)
    (fun n ↦ (Scheme.Modules.pullbackId X).app (P.obj.X n))
    (by
      -- Unfolding `CommMon.toMon` types the unit of `P` on the carrier `P.obj.X`.
      dsimp only [CommMon.toMon]
      rw [Iso.app_hom, Category.assoc, NatTrans.naturality, Functor.id_map,
        ← Scheme.Modules.pullbackObjUnitIso_id, Iso.inv_hom_id_assoc])
    (fun i j ↦ by
      dsimp only [CommMon.toMon]
      rw [Iso.app_hom, Iso.app_hom, Iso.app_hom, Category.assoc, NatTrans.naturality,
        Functor.id_map, ← Scheme.Modules.pullback_id_δ_assoc, IsIso.inv_hom_id_assoc])

private lemma pullbackIdApp_hom_hom_hom (P : GradedQuasicoherentAlgebra X) (n : ℕ) :
    (pullbackIdApp P).hom.hom.hom.hom n =
      eqToHom (pullback_obj_obj_X (𝟙 X) P n) ≫
        (Scheme.Modules.pullbackId X).hom.app (P.obj.X n) :=
  -- The transport on the target is along `rfl`.
  (isoMkOfEq_hom_hom_hom_hom ..).trans (congrArg _ (Category.comp_id _))

private lemma pullbackIdApp_inv_hom_hom (P : GradedQuasicoherentAlgebra X) (n : ℕ) :
    (pullbackIdApp P).inv.hom.hom.hom n =
      (Scheme.Modules.pullbackId X).inv.app (P.obj.X n) ≫
        eqToHom (pullback_obj_obj_X (𝟙 X) P n).symm :=
  -- The transport on the source is along `rfl`.
  (isoMkOfEq_inv_hom_hom_hom ..).trans (Category.id_comp _)

variable (X) in
/-- Pullback of graded quasicoherent algebras along the identity is naturally the identity. -/
def pullbackId : pullback (𝟙 X) ≅ 𝟭 (GradedQuasicoherentAlgebra X) :=
  NatIso.ofComponents pullbackIdApp fun φ ↦ hom_ext _ _ fun n ↦ by
    simp only [Functor.id_obj, Functor.id_map, ObjectProperty.FullSubcategory.comp_hom,
      CommMon.comp_hom, GradedObject.categoryOfGradedObjects_comp]
    rw [pullbackIdApp_hom_hom_hom, pullbackIdApp_hom_hom_hom, pullback_map_hom_hom_hom]
    dsimp only [CommMon.toMon]
    simp

/-- The identity comparison of graded algebra pullback is Mathlib's identity comparison of module
pullback in each degree. -/
@[simp]
theorem pullbackId_hom_app_hom_hom_hom (P : GradedQuasicoherentAlgebra X) (n : ℕ) :
    ((pullbackId X).hom.app P).hom.hom.hom n =
      eqToHom (pullback_obj_obj_X (𝟙 X) P n) ≫
        (Scheme.Modules.pullbackId X).hom.app (P.obj.X n) :=
  pullbackIdApp_hom_hom_hom P n

/-- The inverse identity comparison of graded algebra pullback is Mathlib's inverse identity
comparison of module pullback in each degree. -/
@[simp]
theorem pullbackId_inv_app_hom_hom_hom (P : GradedQuasicoherentAlgebra X) (n : ℕ) :
    ((pullbackId X).inv.app P).hom.hom.hom n =
      (Scheme.Modules.pullbackId X).inv.app (P.obj.X n) ≫
        eqToHom (pullback_obj_obj_X (𝟙 X) P n).symm :=
  pullbackIdApp_inv_hom_hom P n

/-- The component at `P` of `pullbackComp`, given degreewise by `Scheme.Modules.pullbackComp`. -/
private def pullbackCompApp (g : X ⟶ Z) (P : GradedQuasicoherentAlgebra Z) :
    (pullback f).obj ((pullback g).obj P) ≅ (pullback (f ≫ g)).obj P :=
  isoMkOfEq
    ((pullback_obj_X f ((pullback g).obj P)).trans
      (funext fun n ↦ congrArg _ (pullback_obj_obj_X g P n)))
    (pullback_obj_X (f ≫ g) P)
    (oneM := (Scheme.Modules.pullbackObjUnitIso f).inv ≫
      (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso g).inv ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map P.obj.toMon.one))
    (by
      simp only [pullback_obj_one]
      -- Unfolding `CommMon.toMon` types the units on their carriers, so the transports
      -- pulled back along `f` combine.
      dsimp only [CommMon.toMon]
      simp only [Functor.map_comp, Category.assoc]
      rw [eqToHom_map, eqToHom_trans])
    (pullback_obj_one_eq (f ≫ g) P)
    (mulM := fun i j ↦ inv (δ (Scheme.Modules.pullback f) _ _) ≫
      (Scheme.Modules.pullback f).map
        (inv (δ (Scheme.Modules.pullback g) (P.obj.X i) (P.obj.X j))) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map (P.obj.toMon.mul i j)))
    (fun i j ↦ by
      rw [pullback_obj_mul_eq, pullback_obj_mul_eq]
      -- Unfolding `CommMon.toMon` types the multiplications on their carriers, so the
      -- transports pulled back along `f` can be split off.
      dsimp only [CommMon.toMon]
      simp only [Functor.map_comp, Category.assoc]
      rw [Functor.inv_δ_comp_map_eqToHom_assoc _ (pullback_obj_obj_X g P i)
        (pullback_obj_obj_X g P j), eqToHom_trans_assoc, eqToHom_map, eqToHom_trans])
    (pullback_obj_mul_eq (f ≫ g) P)
    (fun n ↦ (Scheme.Modules.pullbackComp f g).app (P.obj.X n))
    (by
      dsimp only [CommMon.toMon]
      rw [Iso.app_hom, Category.assoc, Category.assoc, ← Functor.comp_map, NatTrans.naturality,
        Scheme.Modules.pullbackObjUnitIso_inv_comp_assoc])
    (fun i j ↦ by
      dsimp only [CommMon.toMon]
      rw [Iso.app_hom, Iso.app_hom, Iso.app_hom, Category.assoc, Category.assoc,
        ← Functor.comp_map, NatTrans.naturality,
        Scheme.Modules.inv_δ_comp_pullbackComp_hom_app_assoc])

private lemma pullbackCompApp_hom_hom_hom (g : X ⟶ Z) (P : GradedQuasicoherentAlgebra Z)
    (n : ℕ) :
    (pullbackCompApp f g P).hom.hom.hom.hom n =
      eqToHom ((pullback_obj_obj_X f _ n).trans
        (congrArg _ (pullback_obj_obj_X g P n))) ≫
        (Scheme.Modules.pullbackComp f g).hom.app (P.obj.X n) ≫
          eqToHom (pullback_obj_obj_X (f ≫ g) P n).symm :=
  isoMkOfEq_hom_hom_hom_hom ..

private lemma pullbackCompApp_inv_hom_hom (g : X ⟶ Z) (P : GradedQuasicoherentAlgebra Z)
    (n : ℕ) :
    (pullbackCompApp f g P).inv.hom.hom.hom n =
      eqToHom (pullback_obj_obj_X (f ≫ g) P n) ≫
        (Scheme.Modules.pullbackComp f g).inv.app (P.obj.X n) ≫
          eqToHom ((pullback_obj_obj_X f _ n).trans
            (congrArg _ (pullback_obj_obj_X g P n))).symm :=
  isoMkOfEq_inv_hom_hom_hom ..

/-- Pullback of graded quasicoherent algebras respects composition. -/
def pullbackComp (g : X ⟶ Z) : pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (pullbackCompApp f g) fun φ ↦ hom_ext _ _ fun n ↦ by
    simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
      CommMon.comp_hom, GradedObject.categoryOfGradedObjects_comp]
    rw [pullbackCompApp_hom_hom_hom, pullbackCompApp_hom_hom_hom, pullback_map_hom_hom_hom,
      pullback_map_hom_hom_hom, pullback_map_hom_hom_hom]
    -- As in `pullbackId`, unfold `CommMon.toMon` to cancel the transports.
    dsimp only [CommMon.toMon]
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc]
    rw [eqToHom_map, eqToHom_map]
    simp [← Functor.comp_map]

/-- The composition comparison of graded algebra pullback is Mathlib's composition comparison of
module pullback in each degree. -/
@[simp]
theorem pullbackComp_hom_app_hom_hom_hom (g : X ⟶ Z) (P : GradedQuasicoherentAlgebra Z)
    (n : ℕ) :
    ((pullbackComp f g).hom.app P).hom.hom.hom n =
      eqToHom ((pullback_obj_obj_X f _ n).trans
        (congrArg _ (pullback_obj_obj_X g P n))) ≫
        (Scheme.Modules.pullbackComp f g).hom.app (P.obj.X n) ≫
          eqToHom (pullback_obj_obj_X (f ≫ g) P n).symm :=
  pullbackCompApp_hom_hom_hom f g P n

/-- The inverse composition comparison of graded algebra pullback is Mathlib's inverse
composition comparison of module pullback in each degree. -/
@[simp]
theorem pullbackComp_inv_app_hom_hom_hom (g : X ⟶ Z) (P : GradedQuasicoherentAlgebra Z)
    (n : ℕ) :
    ((pullbackComp f g).inv.app P).hom.hom.hom n =
      eqToHom (pullback_obj_obj_X (f ≫ g) P n) ≫
        (Scheme.Modules.pullbackComp f g).inv.app (P.obj.X n) ≫
          eqToHom ((pullback_obj_obj_X f _ n).trans
            (congrArg _ (pullback_obj_obj_X g P n))).symm :=
  pullbackCompApp_inv_hom_hom f g P n

/-- The identification of homogeneous components of a pullback is compatible with composition:
identifying the degree-`n` component of `(f ≫ g)^* P` with `(f ≫ g)^* Pₙ` and then with
`f^* g^* Pₙ` agrees with first passing to `f^* g^* P` and identifying its components degree by
degree. -/
theorem pullbackDegreeIso_inv_app_comp_degree_map_pullbackComp_inv_app (g : X ⟶ Z)
    (P : GradedQuasicoherentAlgebra Z) (n : ℕ) :
    (pullbackDegreeIso (f ≫ g) n).inv.app P ≫ (degree n).map ((pullbackComp f g).inv.app P) =
      (QuasicoherentSheaf.pullbackComp f g).inv.app _ ≫
        (QuasicoherentSheaf.pullback f).map ((pullbackDegreeIso g n).inv.app P) ≫
          (pullbackDegreeIso f n).inv.app _ := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackDegreeIso_inv_app_hom,
    degree_map_hom, pullbackComp_inv_app_hom_hom_hom, QuasicoherentSheaf.pullbackComp_inv_app_hom,
    QuasicoherentSheaf.pullback_map_hom]
  -- Both sides are `Scheme.Modules.pullbackComp f g` between transports along equalities of
  -- objects, stated partly in `Y.Modules` and partly in the unfolded sheaf category; they are
  -- compared with the objects generalised.
  have key {M M' : Z.Modules} (hM : M = M') {W₁ W₂ W₃ W₄ W₅ V₁ V₂ : Y.Modules}
      {U₁ U₂ : X.Modules} (a : W₁ = W₂) (b : W₂ = W₃)
      (c : W₃ = (Scheme.Modules.pullback (f ≫ g)).obj M)
      (d : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) = W₄)
      (e : W₄ = W₅) (o : W₁ = (Scheme.Modules.pullback (f ≫ g)).obj M')
      (i : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M') = V₁)
      (j : V₁ = (Scheme.Modules.pullback f).obj U₁) (k : U₁ = U₂)
      (l : (Scheme.Modules.pullback f).obj U₂ = V₂) (m : V₂ = W₅) :
      eqToHom a ≫ eqToHom b ≫
          (eqToHom c ≫ (Scheme.Modules.pullbackComp f g).inv.app M ≫ eqToHom d) ≫ eqToHom e =
        (eqToHom o ≫ (Scheme.Modules.pullbackComp f g).inv.app M' ≫ eqToHom i) ≫
          (eqToHom j ≫ (Scheme.Modules.pullback f).map (eqToHom k) ≫ eqToHom l) ≫
            eqToHom m := by
    subst hM k a b e m j l
    simp
  exact key (degree_obj_obj P n).symm _ _ _ _ _ _ _ _ _ _ _

/-- Pullback along equal morphisms, transported by `eqToHom`, is `Scheme.Modules.pullbackCongr` in
each degree. -/
theorem eqToHom_app_pullback_hom_hom_hom {a b : X ⟶ Z} (h : a = b)
    (A : GradedQuasicoherentAlgebra Z) (n : ℕ) :
    ((eqToHom (congrArg pullback h)).app A).hom.hom.hom n =
      eqToHom (pullback_obj_obj_X a A n) ≫
        (Scheme.Modules.pullbackCongr h).hom.app (A.obj.X n) ≫
          eqToHom (pullback_obj_obj_X b A n).symm := by
  subst h
  simp [Scheme.Modules.pullbackCongr]
  -- The two identities are stated in the scheme and in the unfolded sheaf module categories.
  rfl

/-- **Associativity of the composition comparisons.** The two ways of identifying `f^* g^* h^* A`
with the pullback of `A` along `(f ≫ g) ≫ h = f ≫ (g ≫ h)` agree. In each degree this is the
associativity of `Scheme.Modules.pullbackComp`
(`AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app`). -/
@[reassoc]
theorem pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app (g : X ⟶ Z) {W : Scheme.{u}}
    (h : Z ⟶ W) (A : GradedQuasicoherentAlgebra W) :
    (pullback f).map ((pullbackComp g h).hom.app A) ≫ (pullbackComp f (g ≫ h)).hom.app A =
      (pullbackComp f g).hom.app ((pullback h).obj A) ≫ (pullbackComp (f ≫ g) h).hom.app A ≫
        (eqToHom (congrArg pullback (Category.assoc f g h))).app A := by
  refine hom_ext _ _ fun n ↦ ?_
  simp only [comp_hom_hom_hom, pullback_map_hom_hom_hom, pullbackComp_hom_app_hom_hom_hom]
  rw [eqToHom_app_pullback_hom_hom_hom (Category.assoc f g h)]
  have h₀ := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app f g h
    (A.obj.X n)
  -- As in `pullbackId`, unfold `CommMon.toMon` to cancel the transports.
  dsimp only [CommMon.toMon] at h₀ ⊢
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
  -- The comparison along `f` and `g` is taken at the degree-`n` component of `h^* A` on the right
  -- and at `h^* Aₙ` in `h₀`; these are identified by `pullback_obj_obj_X`.
  rw [reassoc_of% h₀, eqToHom_naturality_assoc
    (fun M ↦ (Scheme.Modules.pullbackComp f g).hom.app M) (pullback_obj_obj_X h A n)]
  simp

/-- The composition comparison `f^* u^* ≅ (f ≫ u)^*` is natural in `u` along an equality
`u = v`. -/
@[reassoc]
theorem pullback_map_eqToHom_app_comp_pullbackComp_hom_app {u v : X ⟶ Z} (h : u = v)
    (A : GradedQuasicoherentAlgebra Z) :
    (pullback f).map ((eqToHom (congrArg pullback h)).app A) ≫ (pullbackComp f v).hom.app A =
      (pullbackComp f u).hom.app A ≫
        (eqToHom (congrArg pullback (congrArg (f ≫ ·) h))).app A := by
  subst h
  simp

end IdComp

section CommSq

variable {W Z : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}

/-- The comparison `t^* r^* ≅ l^* b^*` of the two composite pullbacks of graded quasicoherent
algebras around a commutative square `t ≫ r = l ≫ b`. In each degree it is the corresponding
comparison `Scheme.Modules.pullbackCompIsoOfCommSq` of module pullbacks
(`pullbackCompIsoOfCommSq_hom_app_hom_hom_hom`, `pullbackCompIsoOfCommSq_inv_app_hom_hom_hom`). -/
def pullbackCompIsoOfCommSq (sq : CommSq t l r b) :
    pullback r ⋙ pullback t ≅ pullback b ⋙ pullback l :=
  pullbackComp t r ≪≫ eqToIso (congrArg pullback sq.w) ≪≫ (pullbackComp l b).symm

/-- The components of the comparison `t^* r^* A ≅ l^* b^* A`: the composition comparison along
`t ≫ r`, the transport along `t ≫ r = l ≫ b`, and the inverse composition comparison along
`l ≫ b`. -/
theorem pullbackCompIsoOfCommSq_hom_app (sq : CommSq t l r b) (A : GradedQuasicoherentAlgebra Z) :
    (pullbackCompIsoOfCommSq sq).hom.app A =
      (pullbackComp t r).hom.app A ≫ (eqToHom (congrArg pullback sq.w)).app A ≫
        (pullbackComp l b).inv.app A :=
  (rfl)

/-- In degree `n`, the comparison `t^* r^* A ≅ l^* b^* A` is the comparison of module pullbacks
of `Aₙ`, up to the identifications `pullback_obj_obj_X`. -/
@[simp]
theorem pullbackCompIsoOfCommSq_hom_app_hom_hom_hom (sq : CommSq t l r b)
    (A : GradedQuasicoherentAlgebra Z) (n : ℕ) :
    ((pullbackCompIsoOfCommSq sq).hom.app A).hom.hom.hom n =
      eqToHom ((pullback_obj_obj_X t _ n).trans (congrArg _ (pullback_obj_obj_X r A n))) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app (A.obj.X n) ≫
          eqToHom ((pullback_obj_obj_X l _ n).trans
            (congrArg _ (pullback_obj_obj_X b A n))).symm := by
  simp only [pullbackCompIsoOfCommSq, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    NatTrans.comp_app, comp_hom_hom_hom, pullbackComp_hom_app_hom_hom_hom,
    pullbackComp_inv_app_hom_hom_hom, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
  rw [eqToHom_app_pullback_hom_hom_hom sq.w]
  -- As in `pullbackId`, unfold `CommMon.toMon` to cancel the transports.
  dsimp only [CommMon.toMon]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- In degree `n`, the comparison `l^* b^* A ≅ t^* r^* A` is the comparison of module pullbacks
of `Aₙ`, up to the identifications `pullback_obj_obj_X`. -/
@[simp]
theorem pullbackCompIsoOfCommSq_inv_app_hom_hom_hom (sq : CommSq t l r b)
    (A : GradedQuasicoherentAlgebra Z) (n : ℕ) :
    ((pullbackCompIsoOfCommSq sq).inv.app A).hom.hom.hom n =
      eqToHom ((pullback_obj_obj_X l _ n).trans (congrArg _ (pullback_obj_obj_X b A n))) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).inv.app (A.obj.X n) ≫
          eqToHom ((pullback_obj_obj_X t _ n).trans
            (congrArg _ (pullback_obj_obj_X r A n))).symm := by
  simp only [pullbackCompIsoOfCommSq, Iso.trans_inv, Iso.symm_inv, eqToIso.inv,
    NatTrans.comp_app, comp_hom_hom_hom, pullbackComp_hom_app_hom_hom_hom,
    pullbackComp_inv_app_hom_hom_hom, Scheme.Modules.pullbackCompIsoOfCommSq_inv_app]
  rw [eqToHom_app_pullback_hom_hom_hom sq.w.symm]
  -- As in `pullbackId`, unfold `CommMon.toMon` to cancel the transports.
  dsimp only [CommMon.toMon]
  simp only [Category.assoc, eqToHom_trans_assoc, Scheme.Modules.pullbackCongr, eqToIso.hom,
    eqToIso.inv, eqToHom_app, eqToHom_refl, Category.id_comp]

/-- Following the comparison around a square by the transport along an equality `l = l'` of its
left side gives the comparison around the square with left side `l'`. -/
@[reassoc]
theorem pullbackCompIsoOfCommSq_hom_app_comp_eqToHom_app {l' : X ⟶ W} (sq : CommSq t l r b)
    (h : l = l') (sq' : CommSq t l' r b) (A : GradedQuasicoherentAlgebra Z) :
    (pullbackCompIsoOfCommSq sq).hom.app A ≫
        (eqToHom (congrArg pullback h)).app ((pullback b).obj A) =
      (pullbackCompIsoOfCommSq sq').hom.app A := by
  subst h
  simp

/-- Preceding the comparison around a square by the transport along an equality `t = t'` of its
top side gives the comparison around the square with top side `t`. -/
@[reassoc]
theorem eqToHom_app_comp_pullbackCompIsoOfCommSq_hom_app {t' : X ⟶ Y} (h : t = t')
    (sq : CommSq t l r b) (sq' : CommSq t' l r b) (A : GradedQuasicoherentAlgebra Z) :
    (eqToHom (congrArg pullback h)).app ((pullback r).obj A) ≫
        (pullbackCompIsoOfCommSq sq').hom.app A =
      (pullbackCompIsoOfCommSq sq).hom.app A := by
  subst h
  simp

/-- The comparisons around two squares `t ≫ r = l ≫ b` and `l ≫ b = m ≫ c` compose to the
comparison around the square `t ≫ r = m ≫ c`. -/
@[reassoc]
theorem pullbackCompIsoOfCommSq_hom_app_comp_pullbackCompIsoOfCommSq_hom_app {V : Scheme.{u}}
    {m : X ⟶ V} {c : V ⟶ Z} (sq₁ : CommSq t l r b) (sq₂ : CommSq l m b c)
    (sq₃ : CommSq t m r c) (A : GradedQuasicoherentAlgebra Z) :
    (pullbackCompIsoOfCommSq sq₁).hom.app A ≫ (pullbackCompIsoOfCommSq sq₂).hom.app A =
      (pullbackCompIsoOfCommSq sq₃).hom.app A := by
  simp [pullbackCompIsoOfCommSq_hom_app]

/-- The comparison around a square `t ≫ r = t' ≫ r` whose two sides `t = t'` are equal is the
transport along that equality. -/
theorem pullbackCompIsoOfCommSq_hom_app_of_eq {t' : X ⟶ Y} (h : t = t') (sq : CommSq t t' r r)
    (A : GradedQuasicoherentAlgebra Z) :
    (pullbackCompIsoOfCommSq sq).hom.app A =
      (eqToHom (congrArg pullback h)).app ((pullback r).obj A) := by
  subst h
  simp [pullbackCompIsoOfCommSq_hom_app]

/-- **Pulling back the comparison around a square.** The pullback along `d` of the comparison
`t^* r^* A ≅ l^* b^* A` is, through the composition comparisons along `d`, the comparison around
the square `(d ≫ t) ≫ r = (d ≫ l) ≫ b`. -/
theorem pullback_map_pullbackCompIsoOfCommSq_hom_app {V : Scheme.{u}} (d : V ⟶ X)
    (sq : CommSq t l r b) (sq' : CommSq (d ≫ t) (d ≫ l) r b) (A : GradedQuasicoherentAlgebra Z) :
    (pullback d).map ((pullbackCompIsoOfCommSq sq).hom.app A) =
      (pullbackComp d t).hom.app ((pullback r).obj A) ≫ (pullbackCompIsoOfCommSq sq').hom.app A ≫
        (pullbackComp d l).inv.app ((pullback b).obj A) := by
  rw [← cancel_mono ((pullbackComp d l).hom.app ((pullback b).obj A)),
    ← cancel_mono ((pullbackComp (d ≫ l) b).hom.app A),
    ← cancel_mono ((eqToHom (congrArg pullback (Category.assoc d l b))).app A)]
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app]
  -- Move the composition comparisons along `d` past the transport by associativity.
  rw [← pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app d l b A,
    ← Functor.map_comp_assoc (pullback d) ((pullbackComp l b).inv.app A), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp,
    pullback_map_eqToHom_app_comp_pullbackComp_hom_app d sq.w,
    reassoc_of% pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app d t r A]
  simp

end CommSq

section HomComponent

variable {B C : GradedQuasicoherentAlgebra X}

/-! ### Homogeneous components of morphisms between pullbacks

The lemmas `pullback_obj_obj_X`, `pullback_map_hom_hom_hom`, `pullback_obj_one`,
`pullback_obj_mul` and `pullbackCompIsoOfCommSq_hom_app_hom_hom_hom` state the components of
pulled-back algebras on the carriers `A.obj.X n`, while the components of morphisms of graded
algebras live on the carriers `A.obj.toMon.X n`. The two agree only after unfolding
`CommMon.toMon`, which defeats `rw` and `simp`, so they are restated here on the carriers
`A.obj.toMon.X n` (`pullback_obj_toMon_X`, `pullback_map_hom_hom_hom_toMon`,
`pullback_obj_toMon_one`, `pullback_obj_toMon_mul`,
`pullbackCompIsoOfCommSq_hom_app_hom_hom_hom_toMon`). Each restatement has the same left-hand
side as the lemma it restates, so only the latter is a simp lemma.

On these carriers, the degree-`n` component `f^* Bₙ ⟶ f^* Cₙ` of a morphism `φ : f^* B ⟶ f^* C`
is `pullbackHomComponent f φ n`. It is functorial in `φ` (`pullbackHomComponent_id`,
`pullbackHomComponent_comp`), determines `φ` (`eq_of_pullbackHomComponent_eq`), is the
pullback of the component of `g` when `φ = f^* g` (`pullbackHomComponent_pullback_map`), preserves
the pulled-back unit and multiplications (`pullback_map_one_comp_pullbackHomComponent`,
`pullback_map_mul_comp_pullbackHomComponent`), and is compatible on a fibre product when the
morphisms are (`pullback_map_pullbackHomComponent_comp`). -/

/-- `pullback_obj_obj_X` on the carriers of the underlying monoid. -/
theorem pullback_obj_toMon_X (f : Y ⟶ X) (A : GradedQuasicoherentAlgebra X) (n : ℕ) :
    ((pullback f).obj A).obj.toMon.X n = (Scheme.Modules.pullback f).obj (A.obj.toMon.X n) :=
  pullback_obj_obj_X f A n

/-- `pullback_map_hom_hom_hom` on the carriers of the underlying monoid. -/
theorem pullback_map_hom_hom_hom_toMon (f : Y ⟶ X) (g : B ⟶ C) (n : ℕ) :
    ((pullback f).map g).hom.hom.hom n =
      eqToHom (pullback_obj_toMon_X f B n) ≫ (Scheme.Modules.pullback f).map (g.hom.hom.hom n) ≫
        eqToHom (pullback_obj_toMon_X f C n).symm :=
  pullback_map_hom_hom_hom f g n

/-- `pullbackCompIsoOfCommSq_hom_app_hom_hom_hom` on the carriers of the underlying monoid. -/
theorem pullbackCompIsoOfCommSq_hom_app_hom_hom_hom_toMon {W Z V : Scheme.{u}} {t : Y ⟶ W}
    {l : Y ⟶ Z} {r : W ⟶ V} {b : Z ⟶ V} (sq : CommSq t l r b) (A : GradedQuasicoherentAlgebra V)
    (n : ℕ) :
    ((pullbackCompIsoOfCommSq sq).hom.app A).hom.hom.hom n =
      eqToHom ((pullback_obj_toMon_X t _ n).trans (congrArg _ (pullback_obj_toMon_X r A n))) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app (A.obj.toMon.X n) ≫
          eqToHom ((pullback_obj_toMon_X l _ n).trans
            (congrArg _ (pullback_obj_toMon_X b A n))).symm :=
  pullbackCompIsoOfCommSq_hom_app_hom_hom_hom sq A n

/-- `pullback_obj_one` on the carriers of the underlying monoid. -/
theorem pullback_obj_toMon_one (f : Y ⟶ X) (A : GradedQuasicoherentAlgebra X) :
    ((pullback f).obj A).obj.toMon.one =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map A.obj.toMon.one ≫
          eqToHom (pullback_obj_toMon_X f A 0).symm :=
  pullback_obj_one f A

/-- `pullback_obj_mul` on the carriers of the underlying monoid. -/
theorem pullback_obj_toMon_mul (f : Y ⟶ X) (A : GradedQuasicoherentAlgebra X) (i j : ℕ) :
    ((pullback f).obj A).obj.toMon.mul i j =
      (eqToHom (pullback_obj_toMon_X f A i) ⊗ₘ eqToHom (pullback_obj_toMon_X f A j)) ≫
        inv (δ (Scheme.Modules.pullback f) (A.obj.toMon.X i) (A.obj.toMon.X j)) ≫
          (Scheme.Modules.pullback f).map (A.obj.toMon.mul i j) ≫
            eqToHom (pullback_obj_toMon_X f A (i + j)).symm :=
  pullback_obj_mul f A i j

/-- The degree-`n` component `f^* Bₙ ⟶ f^* Cₙ` of a morphism `φ : f^* B ⟶ f^* C` of graded
algebras, as a morphism of pulled-back modules. -/
def pullbackHomComponent (f : Y ⟶ X)
    (φ : (pullback f).obj B ⟶ (pullback f).obj C) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (B.obj.toMon.X n) ⟶
      (Scheme.Modules.pullback f).obj (C.obj.toMon.X n) :=
  eqToHom (pullback_obj_toMon_X f B n).symm ≫ φ.hom.hom.hom n ≫
    eqToHom (pullback_obj_toMon_X f C n)

/-- `pullbackHomComponent f φ n` is the degree-`n` component of `φ`, transported along
`pullback_obj_toMon_X`. -/
theorem pullbackHomComponent_def (f : Y ⟶ X) (φ : (pullback f).obj B ⟶ (pullback f).obj C)
    (n : ℕ) :
    pullbackHomComponent f φ n =
      eqToHom (pullback_obj_toMon_X f B n).symm ≫ φ.hom.hom.hom n ≫
        eqToHom (pullback_obj_toMon_X f C n) :=
  (rfl)

/-- The components of the pullback of a morphism of graded algebras are the pullbacks of its
components. -/
@[simp]
theorem pullbackHomComponent_pullback_map (f : Y ⟶ X) (g : B ⟶ C) (n : ℕ) :
    pullbackHomComponent f ((pullback f).map g) n =
      (Scheme.Modules.pullback f).map (g.hom.hom.hom n) := by
  simp only [pullbackHomComponent, pullback_map_hom_hom_hom_toMon, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]

/-- The components of the identity of a pullback are identities. -/
@[simp]
theorem pullbackHomComponent_id (f : Y ⟶ X) (n : ℕ) :
    pullbackHomComponent f (𝟙 ((pullback f).obj B)) n = 𝟙 _ := by
  simp only [pullbackHomComponent_def, ObjectProperty.FullSubcategory.id_hom, CommMon.id_hom,
    GradedObject.categoryOfGradedObjects_id]
  -- The identity component is stated on the carrier `obj.X n`, the transports on
  -- `obj.toMon.X n`. `CommMon.toMon` is not exposed, so `Category.id_comp` matches only after
  -- unfolding it, and `eqToHom_trans` is applied with `exact`, which unifies the two carriers.
  dsimp only [CommMon.toMon]
  rw [Category.id_comp]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- The components of a composite of morphisms between pullbacks are the composites of the
components. -/
@[simp]
theorem pullbackHomComponent_comp {D : GradedQuasicoherentAlgebra X} (f : Y ⟶ X)
    (φ : (pullback f).obj B ⟶ (pullback f).obj C) (φ' : (pullback f).obj C ⟶ (pullback f).obj D)
    (n : ℕ) :
    pullbackHomComponent f (φ ≫ φ') n =
      pullbackHomComponent f φ n ≫ pullbackHomComponent f φ' n := by
  simp only [pullbackHomComponent, comp_hom_hom_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- A morphism of graded algebras between pullbacks is determined by its components. -/
theorem eq_of_pullbackHomComponent_eq {f : Y ⟶ X}
    {φ φ' : (pullback f).obj B ⟶ (pullback f).obj C}
    (h : ∀ n, pullbackHomComponent f φ n = pullbackHomComponent f φ' n) : φ = φ' := by
  refine hom_ext _ _ fun n ↦ ?_
  have hn := h n
  rwa [pullbackHomComponent, pullbackHomComponent, cancel_epi, cancel_mono] at hn

/-- The components of a morphism `f^* B ⟶ f^* C` of graded algebras preserve the pulled-back
unit. -/
@[reassoc]
theorem pullback_map_one_comp_pullbackHomComponent (f : Y ⟶ X)
    (φ : (pullback f).obj B ⟶ (pullback f).obj C) :
    (Scheme.Modules.pullback f).map B.obj.toMon.one ≫ pullbackHomComponent f φ 0 =
      (Scheme.Modules.pullback f).map C.obj.toMon.one := by
  have h := Mon.one_map φ.hom.hom
  rw [pullback_obj_toMon_one, pullback_obj_toMon_one] at h
  rw [← cancel_epi (Scheme.Modules.pullbackObjUnitIso f).inv,
    ← cancel_mono (eqToHom (pullback_obj_toMon_X f C 0).symm)]
  simpa only [pullbackHomComponent, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, eqToHom_trans_assoc, Category.id_comp] using h

/-- The components of a morphism `f^* B ⟶ f^* C` of graded algebras preserve the pulled-back
homogeneous multiplications, written through the inverse tensor comparisons of pullback. -/
@[reassoc]
theorem pullback_map_mul_comp_pullbackHomComponent (f : Y ⟶ X)
    (φ : (pullback f).obj B ⟶ (pullback f).obj C) (i j : ℕ) :
    inv (δ (Scheme.Modules.pullback f) (B.obj.toMon.X i) (B.obj.toMon.X j)) ≫
        (Scheme.Modules.pullback f).map (B.obj.toMon.mul i j) ≫
          pullbackHomComponent f φ (i + j) =
      (pullbackHomComponent f φ i ⊗ₘ pullbackHomComponent f φ j) ≫
        inv (δ (Scheme.Modules.pullback f) (C.obj.toMon.X i) (C.obj.toMon.X j)) ≫
          (Scheme.Modules.pullback f).map (C.obj.toMon.mul i j) := by
  have h := Mon.map_mul φ.hom.hom i j
  rw [pullback_obj_toMon_mul, pullback_obj_toMon_mul] at h
  rw [← cancel_epi (eqToHom (pullback_obj_toMon_X f B i) ⊗ₘ eqToHom (pullback_obj_toMon_X f B j)),
    ← cancel_mono (eqToHom (pullback_obj_toMon_X f C (i + j)).symm)]
  simp only [pullbackHomComponent, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, tensorHom_comp_tensorHom_assoc, eqToHom_trans_assoc, Category.id_comp]
  simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc] using h.symm

/-- Compatibility of morphisms of graded algebras on a fibre product gives compatibility of their
components, as morphisms of modules. -/
@[reassoc]
theorem pullback_map_pullbackHomComponent_comp {Z W : Scheme.{u}} {f : Y ⟶ X}
    {f' : W ⟶ X} {a : Z ⟶ Y} {b : Z ⟶ W} (sq : CommSq a b f f')
    {φ : (pullback f).obj B ⟶ (pullback f).obj C} {φ' : (pullback f').obj B ⟶ (pullback f').obj C}
    (h : (pullback a).map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app C =
      (pullbackCompIsoOfCommSq sq).hom.app B ≫ (pullback b).map φ') (n : ℕ) :
    (Scheme.Modules.pullback a).map (pullbackHomComponent f φ n) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app (C.obj.toMon.X n) =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app (B.obj.toMon.X n) ≫
        (Scheme.Modules.pullback b).map (pullbackHomComponent f' φ' n) := by
  have hn := congrArg (fun k ↦ k.hom.hom.hom n) h
  simp only [comp_hom_hom_hom, pullback_map_hom_hom_hom_toMon,
    pullbackCompIsoOfCommSq_hom_app_hom_hom_hom_toMon] at hn
  simp only [pullbackHomComponent, Functor.map_comp, eqToHom_map, Category.assoc]
  rw [← cancel_epi (eqToHom ((pullback_obj_toMon_X a _ n).trans
      (congrArg _ (pullback_obj_toMon_X f B n)))),
    ← cancel_mono (eqToHom ((pullback_obj_toMon_X b _ n).trans
      (congrArg _ (pullback_obj_toMon_X f' C n))).symm)]
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hn

end HomComponent

section Gluing

/-! ### Gluings of graded algebras along a kernel pair

Let `r₁, r₂ : K ⟶ S'` be two morphisms with `r₁ ≫ p = r₂ ≫ p`, such as the two projections of the
kernel pair `S' ×_S S'` of `p : S' ⟶ S`. A gluing of a graded quasicoherent algebra `A` on `S'` is
a morphism `ψ : r₁^* A ⟶ r₂^* A`. Its cocycle condition is stated over any `d₀, d₁, d₂ : T ⟶ K`
with `d₁ ≫ r₁ = d₀ ≫ r₁`, `d₁ ≫ r₂ = d₂ ≫ r₁` and `d₂ ≫ r₂ = d₀ ≫ r₂`, such as the three
projections `S' ×_S S' ×_S S' ⟶ S' ×_S S'`, with the comparisons around these squares
identifying the pullbacks of `A` along equal composites. The pullback `p^* B` of an algebra on `S`
carries the canonical gluing `r₁^* p^* B ≅ r₂^* p^* B` (`pullbackCompIsoOfCommSq`), which satisfies
the cocycle condition (`cocycle_pullbackCompIsoOfCommSq`), and so does every gluing that an
isomorphism `p^* B ≅ A` carries to it (`cocycle_of_pullback_map_comp_eq`). The pullback of such a
gluing along any `d : T ⟶ K` with `d ≫ r₁ = d ≫ r₂`, such as the diagonal `S' ⟶ S' ×_S S'`, is
the comparison of the two equal pullbacks (`pullback_map_eq_of_pullback_map_comp_eq`): the unit
condition. -/

variable {S S' K T : Scheme.{u}} {p : S' ⟶ S} {r₁ r₂ : K ⟶ S'} (hK : CommSq r₁ r₂ p p)
  {d₀ d₁ d₂ : T ⟶ K} (h₁ : CommSq d₁ d₀ r₁ r₁) (h₂ : CommSq d₁ d₂ r₂ r₁)
  (h₃ : CommSq d₂ d₀ r₂ r₂)

include hK h₁ h₂ h₃ in
/-- **The canonical gluing of a pullback satisfies the cocycle condition.** For a graded
quasicoherent algebra `B` on `S`, the comparison `r₁^* p^* B ≅ r₂^* p^* B` satisfies
`d₁^* ψ ≫ d₂^* ψ = d₀^* ψ`, up to the comparisons identifying `d₁^* r₂^* = d₂^* r₁^*`,
`d₁^* r₁^* = d₀^* r₁^*` and `d₂^* r₂^* = d₀^* r₂^*`. -/
theorem cocycle_pullbackCompIsoOfCommSq (B : GradedQuasicoherentAlgebra S) :
    (pullback d₁).map ((pullbackCompIsoOfCommSq hK).hom.app B) ≫
        (pullbackCompIsoOfCommSq h₂).hom.app ((pullback p).obj B) ≫
          (pullback d₂).map ((pullbackCompIsoOfCommSq hK).hom.app B) ≫
            (pullbackCompIsoOfCommSq h₃).hom.app ((pullback p).obj B) =
      (pullbackCompIsoOfCommSq h₁).hom.app ((pullback p).obj B) ≫
        (pullback d₀).map ((pullbackCompIsoOfCommSq hK).hom.app B) := by
  -- Every composite `T ⟶ S` through the squares is `d₀ ≫ r₂ ≫ p`.
  have e₁ : d₁ ≫ r₁ ≫ p = d₀ ≫ r₂ ≫ p := by rw [reassoc_of% h₁.w, hK.w]
  have e₂ : d₁ ≫ r₂ ≫ p = d₀ ≫ r₂ ≫ p := by rw [← hK.w, reassoc_of% h₁.w]
  have e₃ : d₂ ≫ r₁ ≫ p = d₀ ≫ r₂ ≫ p := by rw [← reassoc_of% h₂.w, e₂]
  have e₄ : d₂ ≫ r₂ ≫ p = d₀ ≫ r₂ ≫ p := by rw [reassoc_of% h₃.w]
  have e₅ : d₀ ≫ r₁ ≫ p = d₀ ≫ r₂ ≫ p := by rw [hK.w]
  -- Write both sides through the composition comparisons along `d₀`, `d₁`, `d₂`, which cancel,
  -- leaving comparisons around squares over `p` and transports, which compose.
  rw [pullback_map_pullbackCompIsoOfCommSq_hom_app d₁ hK ⟨by simp only [Category.assoc, e₁, e₂]⟩,
    pullback_map_pullbackCompIsoOfCommSq_hom_app d₂ hK ⟨by simp only [Category.assoc, e₃, e₄]⟩,
    pullback_map_pullbackCompIsoOfCommSq_hom_app d₀ hK ⟨by simp only [Category.assoc, e₅]⟩,
    pullbackCompIsoOfCommSq_hom_app h₁, pullbackCompIsoOfCommSq_hom_app h₂,
    pullbackCompIsoOfCommSq_hom_app h₃]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [pullbackCompIsoOfCommSq_hom_app_comp_eqToHom_app_assoc _ h₂.w
      ⟨by simp only [Category.assoc, e₁, e₃]⟩,
    pullbackCompIsoOfCommSq_hom_app_comp_pullbackCompIsoOfCommSq_hom_app_assoc _ _
      ⟨by simp only [Category.assoc, e₁, e₄]⟩,
    pullbackCompIsoOfCommSq_hom_app_comp_eqToHom_app_assoc _ h₃.w
      ⟨by simp only [Category.assoc, e₁]⟩,
    eqToHom_app_comp_pullbackCompIsoOfCommSq_hom_app_assoc h₁.w
      ⟨by simp only [Category.assoc, e₁]⟩]

include hK in
/-- **The canonical gluing of a pullback satisfies the unit condition.** For `d : T ⟶ K` with
`d ≫ r₁ = d ≫ r₂`, such as the diagonal of a kernel pair, the pullback along `d` of the comparison
`r₁^* p^* B ≅ r₂^* p^* B` is the comparison `d^* r₁^* p^* B ≅ d^* r₂^* p^* B`. -/
theorem pullback_map_pullbackCompIsoOfCommSq_hom_app_of_commSq {d : T ⟶ K}
    (h : CommSq d d r₁ r₂) (B : GradedQuasicoherentAlgebra S) :
    (pullback d).map ((pullbackCompIsoOfCommSq hK).hom.app B) =
      (pullbackCompIsoOfCommSq h).hom.app ((pullback p).obj B) := by
  rw [pullback_map_pullbackCompIsoOfCommSq_hom_app d hK ⟨by simp only [Category.assoc, h.w]⟩,
    pullbackCompIsoOfCommSq_hom_app_of_eq h.w, pullbackCompIsoOfCommSq_hom_app h]

variable {B : GradedQuasicoherentAlgebra S} {P : GradedQuasicoherentAlgebra S'}
  (Ψ : (pullback p).obj B ≅ P) {ψ : (pullback r₁).obj P ⟶ (pullback r₂).obj P}
  (hψ : (pullback r₁).map Ψ.hom ≫ ψ =
    (pullbackCompIsoOfCommSq hK).hom.app B ≫ (pullback r₂).map Ψ.hom)

include hψ in
/-- A gluing that `Ψ : p^* B ≅ P` carries to the canonical gluing is its conjugate by `Ψ`. -/
private lemma eq_of_pullback_map_comp_eq :
    ψ = (pullback r₁).map Ψ.inv ≫ (pullbackCompIsoOfCommSq hK).hom.app B ≫
      (pullback r₂).map Ψ.hom := by
  rw [← hψ, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

include hψ h₁ h₂ h₃ in
/-- **A gluing isomorphic to a canonical one satisfies the cocycle condition.** If an isomorphism
`Ψ : p^* B ≅ P` carries the gluing `ψ : r₁^* P ⟶ r₂^* P` to the canonical gluing of `p^* B`, then
`ψ` satisfies `d₁^* ψ ≫ d₂^* ψ = d₀^* ψ`, up to the comparisons identifying
`d₁^* r₂^* = d₂^* r₁^*`, `d₁^* r₁^* = d₀^* r₁^*` and `d₂^* r₂^* = d₀^* r₂^*`. -/
theorem cocycle_of_pullback_map_comp_eq :
    (pullback d₁).map ψ ≫ (pullbackCompIsoOfCommSq h₂).hom.app P ≫ (pullback d₂).map ψ ≫
        (pullbackCompIsoOfCommSq h₃).hom.app P =
      (pullbackCompIsoOfCommSq h₁).hom.app P ≫ (pullback d₀).map ψ := by
  obtain rfl := eq_of_pullback_map_comp_eq hK Ψ hψ
  have n₁ := (pullbackCompIsoOfCommSq h₁).hom.naturality Ψ.inv
  have n₂ := (pullbackCompIsoOfCommSq h₂).hom.naturality Ψ.hom
  have n₃ := (pullbackCompIsoOfCommSq h₃).hom.naturality Ψ.hom
  simp only [Functor.comp_map] at n₁ n₂ n₃
  simp only [Functor.map_comp, Category.assoc]
  -- Move the copies of `Ψ` outwards by naturality, cancel the inner pair, and apply the cocycle
  -- condition of the canonical gluing.
  rw [reassoc_of% n₂, n₃, ← Functor.map_comp_assoc (pullback d₂) ((pullback r₁).map Ψ.hom),
    ← Functor.map_comp (pullback r₁), Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% cocycle_pullbackCompIsoOfCommSq hK h₁ h₂ h₃ B, reassoc_of% n₁]

include hψ in
/-- **A gluing isomorphic to a canonical one satisfies the unit condition.** If an isomorphism
`Ψ : p^* B ≅ P` carries the gluing `ψ : r₁^* P ⟶ r₂^* P` to the canonical gluing of `p^* B`, then
for `d : T ⟶ K` with `d ≫ r₁ = d ≫ r₂`, such as the diagonal of a kernel pair, the pullback of `ψ`
along `d` is the comparison `d^* r₁^* P ≅ d^* r₂^* P`. -/
theorem pullback_map_eq_of_pullback_map_comp_eq {d : T ⟶ K} (h : CommSq d d r₁ r₂) :
    (pullback d).map ψ = (pullbackCompIsoOfCommSq h).hom.app P := by
  obtain rfl := eq_of_pullback_map_comp_eq hK Ψ hψ
  have n := (pullbackCompIsoOfCommSq h).hom.naturality Ψ.inv
  simp only [Functor.comp_map] at n
  rw [Functor.map_comp, Functor.map_comp,
    pullback_map_pullbackCompIsoOfCommSq_hom_app_of_commSq hK h, reassoc_of% n,
    ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Gluing


section DirectSum

open MonObj

/-- The pullback along `f` of the inclusion of the summand `Aₙ` of `⨁ₙ Aₙ`. -/
private abbrev pullbackιTotal (n : ℕ) :
    ((pullback f).obj A).obj.X n ⟶
      (Scheme.Modules.pullback f).obj (toQuasicoherentAlgebra.obj A).obj.X :=
  eqToHom (pullback_obj_obj_X f A n) ≫ (Scheme.Modules.pullback f).map (ιTotal A n)

/-- Pullback preserves the direct sum `⨁ₙ Aₙ`: the pullbacks of its summand inclusions exhibit
`f^* (⨁ₙ Aₙ)` as a direct sum of the `f^* Aₙ`. -/
private def isColimitPullbackιTotal : IsColimit (Cofan.mk _ (pullbackιTotal f A)) :=
  (IsColimit.precomposeHomEquiv
      (Discrete.natIso fun n ↦ eqToIso (pullback_obj_obj_X f A n.as)) _).symm
    (isColimitCofanMkObjOfIsColimit (Scheme.Modules.pullback f) _ _ (isColimitιTotal A))

/-- The comparison of modules `⨁ₙ f^* Aₙ ≅ f^* (⨁ₙ Aₙ)`, given on the summand `f^* Aₙ` by the
pullback of the inclusion of `Aₙ`. -/
private def directSumPullbackIso :
    (toQuasicoherentAlgebra.obj ((pullback f).obj A)).obj.X ≅
      (Scheme.Modules.pullback f).obj (toQuasicoherentAlgebra.obj A).obj.X :=
  (isColimitιTotal ((pullback f).obj A)).coconePointUniqueUpToIso (isColimitPullbackιTotal f A)

private lemma ιTotal_directSumPullbackIso_hom (n : ℕ) :
    ιTotal ((pullback f).obj A) n ≫ (directSumPullbackIso f A).hom = pullbackιTotal f A n :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitιTotal _) (isColimitPullbackιTotal f A)
    (Discrete.mk n)

private lemma pullbackιTotal_directSumPullbackIso_inv (n : ℕ) :
    pullbackιTotal f A n ≫ (directSumPullbackIso f A).inv = ιTotal ((pullback f).obj A) n :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (isColimitιTotal _) (isColimitPullbackιTotal f A)
    (Discrete.mk n)

private lemma one_directSumPullbackIso_hom :
    η[(toQuasicoherentAlgebra.obj ((pullback f).obj A)).obj.X] ≫ (directSumPullbackIso f A).hom =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map η[(toQuasicoherentAlgebra.obj A).obj.X] := by
  -- The carriers of quasicoherent algebras defeat `rw` and `simp` here, so the composites are
  -- reassociated by explicit equations and the transports cancelled for abstract modules.
  have key {P T Q Q' S : Y.Modules} (u : P ⟶ T) (m : T ⟶ Q') (h : Q' = Q) (h' : Q = Q')
      (n : Q' ⟶ S) : (u ≫ m ≫ eqToHom h) ≫ (eqToHom h' ≫ n) = u ≫ m ≫ n := by
    simp
  rw [← one_ιTotal, ← one_ιTotal]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg _ (ιTotal_directSumPullbackIso_hom f A 0)).trans ?_
  refine (congrArg (· ≫ _) (pullback_obj_one f A)).trans ?_
  refine (key _ _ _ _ _).trans ?_
  exact congrArg _ ((Scheme.Modules.pullback f).map_comp _ _).symm

private lemma mul_directSumPullbackIso_hom :
    μ[(toQuasicoherentAlgebra.obj ((pullback f).obj A)).obj.X] ≫ (directSumPullbackIso f A).hom =
      ((directSumPullbackIso f A).hom ⊗ₘ (directSumPullbackIso f A).hom) ≫
        inv (δ (Scheme.Modules.pullback f)
          (toQuasicoherentAlgebra.obj A).obj.X (toQuasicoherentAlgebra.obj A).obj.X) ≫
          (Scheme.Modules.pullback f).map μ[(toQuasicoherentAlgebra.obj A).obj.X] := by
  refine toQuasicoherentAlgebra_tensor_hom_ext fun i j ↦ ?_
  -- `Mon.mul_eq`, restated on the carrier `B.obj.X`: it is stated on `B.obj.toMon.X`, which
  -- `rw` does not identify with `B.obj.X` because `CommMon.toMon` is not reducible.
  have hmul (B : GradedQuasicoherentAlgebra Y) :
      GradedObject.Monoidal.ιTensorObj B.obj.X B.obj.X i j (i + j) rfl ≫ μ[B.obj.X] (i + j) =
        B.obj.toMon.mul i j :=
    (Mon.mul_eq B.obj.toMon i j).symm
  -- The pullback of `(ιᵢ ⊗ ιⱼ) ≫ μ = mul ≫ ιᵢ₊ⱼ` through the inverse tensor comparisons, stated
  -- for abstract modules: the carriers of quasicoherent algebras defeat `rw` and `simp`.
  have key {Ai Aj Ak M : X.Modules} [Ai.IsQuasicoherent] [M.IsQuasicoherent]
      {Pi Pj Pk : Y.Modules} (hi : Pi = (Scheme.Modules.pullback f).obj Ai)
      (hj : Pj = (Scheme.Modules.pullback f).obj Aj)
      (hk : (Scheme.Modules.pullback f).obj Ak = Pk)
      (hk' : Pk = (Scheme.Modules.pullback f).obj Ak)
      (hij : Pi ⊗ Pj = (Scheme.Modules.pullback f).obj Ai ⊗ (Scheme.Modules.pullback f).obj Aj)
      (ιi : Ai ⟶ M) (ιj : Aj ⟶ M) (ιk : Ak ⟶ M) (m : Ai ⊗ Aj ⟶ Ak) (n : M ⊗ M ⟶ M)
      (h : (ιi ⊗ₘ ιj) ≫ n = m ≫ ιk) :
      (eqToHom hij ≫ (inv (δ (Scheme.Modules.pullback f) Ai Aj) ≫
          (Scheme.Modules.pullback f).map m) ≫ eqToHom hk) ≫
          eqToHom hk' ≫ (Scheme.Modules.pullback f).map ιk =
        ((eqToHom hi ≫ (Scheme.Modules.pullback f).map ιi) ⊗ₘ
          (eqToHom hj ≫ (Scheme.Modules.pullback f).map ιj)) ≫
          inv (δ (Scheme.Modules.pullback f) M M) ≫
            (Scheme.Modules.pullback f).map n := by
    subst hi hj hk
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [← Functor.map_comp, ← h, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [IsIso.inv_comp_eq, Functor.OplaxMonoidal.δ_natural_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [ιTotal_tensorHom_ιTotal_mul_assoc, tensorHom_comp_tensorHom_assoc,
    ιTotal_directSumPullbackIso_hom, ιTotal_directSumPullbackIso_hom f A i,
    ιTotal_directSumPullbackIso_hom f A j, reassoc_of% hmul, pullback_obj_mul_eq]
  exact key _ _ _ _ _ _ _ _ _ _ (mul_ιTotal A i j).symm

/-- The direct-sum algebra `⨁ₙ f^* Aₙ` of the pullback is the pullback `f^* (⨁ₙ Aₙ)` of the
direct-sum algebra. -/
private def toQuasicoherentAlgebraPullbackIsoApp :
    toQuasicoherentAlgebra.obj ((pullback f).obj A) ≅
      (QuasicoherentAlgebra.pullback f).obj (toQuasicoherentAlgebra.obj A) :=
  ObjectProperty.isoMk _ (CommMon.mkIso
    (directSumPullbackIso f A ≪≫ eqToIso (QuasicoherentAlgebra.pullback_obj_X f _).symm)
    (by
      rw [QuasicoherentAlgebra.pullback_obj_one]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (one_directSumPullbackIso_hom f A)).trans (Category.assoc _ _ _)))
    (by
      rw [QuasicoherentAlgebra.pullback_obj_mul]
      -- As in `mul_directSumPullbackIso_hom`, cancel the carrier transports for abstract modules.
      have key {S P T Q : Y.Modules} (g : S ⟶ P) (h : P = T) (h' : T = P) (r : P ⊗ P ⟶ Q) :
          ((g ≫ eqToHom h) ⊗ₘ (g ≫ eqToHom h)) ≫ (eqToHom h' ⊗ₘ eqToHom h') ≫ r =
            (g ⊗ₘ g) ≫ r := by
        subst h
        simp
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (mul_directSumPullbackIso_hom f A)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
            (key _ (QuasicoherentAlgebra.pullback_obj_X f _).symm _ _).symm)))))

private lemma ιTotal_toQuasicoherentAlgebraPullbackIsoApp_hom (n : ℕ) :
    ιTotal ((pullback f).obj A) n ≫ (toQuasicoherentAlgebraPullbackIsoApp f A).hom.hom.hom.hom =
      eqToHom (pullback_obj_obj_X f A n) ≫
        (Scheme.Modules.pullback f).map (ιTotal A n) ≫
          eqToHom (QuasicoherentAlgebra.pullback_obj_X f _).symm :=
  (reassoc_of% ιTotal_directSumPullbackIso_hom f A n) _

/-- The pullback of the direct-sum algebra of a graded quasicoherent algebra is the direct-sum
algebra of its pullback: `f^* (⨁ₙ Aₙ) ≅ ⨁ₙ f^* Aₙ` as quasicoherent algebras, naturally in `A`.
Its inverse is, on the summand `f^* Aₙ`, the pullback of the inclusion of `Aₙ`
(`ιTotal_pullbackToQuasicoherentAlgebraIso_inv_app`). -/
def pullbackToQuasicoherentAlgebraIso :
    toQuasicoherentAlgebra ⋙ QuasicoherentAlgebra.pullback f ≅
      pullback f ⋙ toQuasicoherentAlgebra :=
  Iso.symm <| NatIso.ofComponents (toQuasicoherentAlgebraPullbackIsoApp f) fun {A B} φ ↦ by
    apply ObjectProperty.hom_ext
    apply CommMon.hom_ext
    refine toQuasicoherentAlgebra_hom_ext fun n ↦ ?_
    simp only [Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ιTotal_toQuasicoherentAlgebra_map ((pullback f).map φ) n)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (ιTotal_toQuasicoherentAlgebraPullbackIsoApp_hom f B n))))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (ιTotal_toQuasicoherentAlgebraPullbackIsoApp_hom f A n))).symm)
    rw [pullback_map_hom_hom_hom, QuasicoherentAlgebra.pullback_map_hom_hom_hom]
    -- Cancel the carrier transports for abstract modules, as in `mul_directSumPullbackIso_hom`.
    have key {a b MA MB : X.Modules} {Sa Sb TA TB : Y.Modules} (φn : a ⟶ b) (ιA : a ⟶ MA)
        (ιB : b ⟶ MB) (ψ : MA ⟶ MB) (hψ : ιA ≫ ψ = φn ≫ ιB)
        (h₁ : Sa = (Scheme.Modules.pullback f).obj a)
        (h₂ : (Scheme.Modules.pullback f).obj b = Sb)
        (h₃ : Sb = (Scheme.Modules.pullback f).obj b)
        (h₄ : (Scheme.Modules.pullback f).obj MB = TB)
        (h₅ : Sa = (Scheme.Modules.pullback f).obj a)
        (h₆ : (Scheme.Modules.pullback f).obj MA = TA)
        (h₇ : TA = (Scheme.Modules.pullback f).obj MA)
        (h₈ : (Scheme.Modules.pullback f).obj MB = TB) :
        (eqToHom h₁ ≫ (Scheme.Modules.pullback f).map φn ≫ eqToHom h₂) ≫
            eqToHom h₃ ≫ (Scheme.Modules.pullback f).map ιB ≫ eqToHom h₄ =
          (eqToHom h₅ ≫ (Scheme.Modules.pullback f).map ιA ≫ eqToHom h₆) ≫
            eqToHom h₇ ≫ (Scheme.Modules.pullback f).map ψ ≫ eqToHom h₈ := by
      subst h₁ h₃ h₄ h₆
      simp [← Functor.map_comp, hψ]
    exact key _ _ _ _ (ιTotal_toQuasicoherentAlgebra_map φ n) _ _ _ _ _ _ _ _

/-- On the summand `f^* Aₙ`, the comparison `⨁ₙ f^* Aₙ ≅ f^* (⨁ₙ Aₙ)` is the pullback of the
inclusion of `Aₙ`. -/
@[simp, reassoc]
theorem ιTotal_pullbackToQuasicoherentAlgebraIso_inv_app (n : ℕ) :
    ιTotal ((pullback f).obj A) n ≫
        ((pullbackToQuasicoherentAlgebraIso f).inv.app A).hom.hom.hom =
      eqToHom (pullback_obj_obj_X f A n) ≫
        (Scheme.Modules.pullback f).map (ιTotal A n) ≫
          eqToHom (QuasicoherentAlgebra.pullback_obj_X f _).symm :=
  ιTotal_toQuasicoherentAlgebraPullbackIsoApp_hom f A n

/-- The comparison `f^* (⨁ₙ Aₙ) ≅ ⨁ₙ f^* Aₙ` sends the pullback of the summand `Aₙ` to the
summand `f^* Aₙ`. -/
@[reassoc]
theorem pullback_map_ιTotal_pullbackToQuasicoherentAlgebraIso_hom_app (n : ℕ) :
    (Scheme.Modules.pullback f).map (ιTotal A n) ≫
        eqToHom (QuasicoherentAlgebra.pullback_obj_X f _).symm ≫
          ((pullbackToQuasicoherentAlgebraIso f).hom.app A).hom.hom.hom =
      eqToHom (pullback_obj_obj_X f A n).symm ≫ ιTotal ((pullback f).obj A) n := by
  have h : ((pullbackToQuasicoherentAlgebraIso f).hom.app A).hom.hom.hom =
      eqToHom (QuasicoherentAlgebra.pullback_obj_X f _) ≫ (directSumPullbackIso f A).inv :=
    -- The inverse of the component built from `directSumPullbackIso` and a transport.
    (rfl)
  rw [h]
  -- The carrier of the pulled-back algebra defeats `rw` here; cancel the transports directly.
  exact (congrArg (_ ≫ ·) ((eqToHom_trans_assoc _ _ _).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)))).trans
      ((eqToIso (pullback_obj_obj_X f A n)).eq_inv_comp.mpr
        ((Category.assoc _ _ _).symm.trans (pullbackιTotal_directSumPullbackIso_inv f A n)))

/-- On the summand `Aₙ`, the transpose along `f` of an algebra map out of `⨁ₙ f^* Aₙ` is the
transpose of its restriction to the summand `f^* Aₙ`. -/
lemma ιTotal_comp_pullbackHomEquiv {B : CommMon Y.Modules}
    (φ : (toQuasicoherentAlgebra.obj ((pullback f).obj A)).obj ⟶ B) (n : ℕ) :
    ιTotal A n ≫ (QuasicoherentAlgebra.pullbackHomEquiv f _ _
        (((pullbackToQuasicoherentAlgebraIso f).hom.app A).hom ≫ φ)).hom.hom =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (eqToHom (pullback_obj_obj_X f A n).symm ≫
          ιTotal ((pullback f).obj A) n ≫ φ.hom.hom) := by
  let e := eqToHom (QuasicoherentAlgebra.pullback_obj_X f (toQuasicoherentAlgebra.obj A)).symm
  let p := ((pullbackToQuasicoherentAlgebraIso f).hom.app A).hom.hom.hom
  rw [QuasicoherentAlgebra.pullbackHomEquiv_apply_hom_hom]
  -- By naturality of the adjunction, the claim is about the restriction of `φ` to `f^* Aₙ`. The
  -- composites mix the `Y.Modules` and underlying sheaf category instances, which `simp` and `rw`
  -- do not identify, so the reassociations are applied as terms.
  refine (Adjunction.homEquiv_naturality_left _ _ _).symm.trans (congrArg _ ?_)
  calc (Scheme.Modules.pullback f).map (ιTotal A n) ≫ e ≫ p ≫ φ.hom.hom
    _ = ((Scheme.Modules.pullback f).map (ιTotal A n) ≫ e ≫ p) ≫ φ.hom.hom :=
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    _ = (eqToHom (pullback_obj_obj_X f A n).symm ≫
          ιTotal ((pullback f).obj A) n) ≫ φ.hom.hom :=
      congrArg (· ≫ φ.hom.hom)
        (pullback_map_ιTotal_pullbackToQuasicoherentAlgebraIso_hom_app f A n)
    _ = _ := Category.assoc _ _ _

end DirectSum

end GradedQuasicoherentAlgebra

end

end AlgebraicGeometry

end TauCeti
