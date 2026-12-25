/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Quotient
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
public import TauCeti.CategoryTheory.Aut.Representable
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Descent

/-!
# Quotients of finite étale moduli problems by finite groups

Let a finite group `G` act on a moduli problem `𝒫` over `Ell/B` through `ρ : G →* Aut 𝒫`, and
let `ψ : 𝒫 ⟶ 𝒬` be a morphism of moduli problems. We say that `ψ` exhibits `𝒬` as the **fppf
quotient** of `𝒫` by `G` (`ModuliProblem.IsFppfQuotient`) if `ψ` is invariant under `G`, two
`𝒫`-structures with the same image in `𝒬` are fppf-locally on the base translates of each other,
every `𝒬`-structure comes fppf-locally from a `𝒫`-structure, and `𝒬` satisfies enough of the sheaf
condition.

If `𝒫` is relatively representable and finite étale over `Ell/B`, then so is `𝒬`: over an
object `(E/S)` it is represented by the quotient `𝒫_{E/S} / G` of a finite étale `S`-scheme by a
finite group (`ModuliProblem.RelRepData.fppfQuotient`). The action of `G` need not be free. As
`𝒫_{E/S} ⟶ 𝒫_{E/S} / G` is itself finite étale and surjective, every `𝒬`-structure comes from a
`𝒫`-structure after a finite étale covering of the base
(`ModuliProblem.IsFppfQuotient.exists_isFinite_etale_surjective_app_eq`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.IsFppfQuotient ρ ψ`: `ψ` exhibits its target as the fppf
  quotient of its source by the action `ρ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.autRep`: the action of the automorphisms of a
  relatively representable moduli problem on the representing schemes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.finiteEtaleAction`: the action of a group on
  the finite étale schemes representing a moduli problem.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.fppfQuotient`: the fppf quotient is
  represented by the quotients of the representing schemes.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé V, §§1 and 2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapters 4 and 7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P Q : ModuliProblem B} {G : Type v} [Group G]

/-- Let `ρ` be an action of a group `G` on a moduli problem `𝒫` over `Ell/B`. A morphism
`ψ : 𝒫 ⟶ 𝒬` **exhibits `𝒬` as the fppf quotient of `𝒫` by `G`** if it is `G`-invariant, its
fibres are fppf-locally orbits, it is fppf-locally surjective, and `𝒬` is separated for the fppf
topology and satisfies the sheaf condition for finite étale coverings. Local conditions refer to the
base scheme `S` of an object `(E/S)` of `Ell/B`, and coverings of `S` are given by sieves. -/
structure IsFppfQuotient (ρ : G →* Aut P) (ψ : P ⟶ Q) : Prop where
  /-- The morphism to the quotient is invariant. -/
  comp_eq (g : G) : (ρ g).asIso.hom ≫ ψ = ψ
  /-- Two structures with the same image are fppf-locally translates of each other. -/
  exists_map_eq ⦃X : EllObj B⦄ (p p' : P.obj (op X)) (h : ψ.app _ p = ψ.app _ p') :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ g : G, P.map f.op ((ρ g).asIso.hom.app _ p) = P.map f.op p'
  /-- Every structure of the quotient lifts fppf-locally. -/
  exists_app_eq ⦃X : EllObj B⦄ (q : Q.obj (op X)) :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ p : P.obj (op Y), ψ.app _ p = Q.map f.op q
  /-- The quotient is separated for the fppf topology. -/
  isSeparated (X : EllObj B) : Presieve.IsSeparated (Scheme.fppfTopology.over X.base) (Q.fibre X)
  /-- The quotient satisfies the sheaf condition for finite étale coverings of the base. -/
  isSheafFor ⦃X Y : EllObj B⦄ (f : X ⟶ Y) [IsFinite f.base] [Etale f.base] [Surjective f.base] :
    Presieve.IsSheafFor Q (.singleton f)

namespace RelRepData

variable (D : P.RelRepData)

/-- **Automorphisms of a moduli problem act on the representing schemes.** An automorphism `σ` of a
relatively representable problem `𝒫` induces the automorphism of the `S`-scheme `𝒫_{E/S}` which
sends the point of a structure `α` to the point of `σ α` (`homEquiv_comp_autRep_hom`). -/
noncomputable def autRep (X : EllObj B) : Aut P →* Aut (D.rep X) :=
  (D.representableBy X).autMulEquiv.toMonoidHom.comp
    (((Functor.whiskeringLeft _ _ _).obj X.baseChangeFunctor.op).mapAut P)

/-- The automorphism of `𝒫_{E/S}` attached to `σ` acts on points as `σ` acts on structures. -/
@[simp]
theorem homEquiv_comp_autRep_hom (X : EllObj B) (σ : Aut P) {T : Over X.base} (y : T ⟶ D.rep X) :
    (D.representableBy X).homEquiv (y ≫ (D.autRep X σ).asIso.hom) =
      σ.asIso.hom.app _ ((D.representableBy X).homEquiv y) :=
  (D.representableBy X).homEquiv_comp_autMulEquiv_hom _ y

variable [∀ X, IsFinite (D.rep X).hom] [∀ X, Etale (D.rep X).hom] (ρ : G →* Aut P)

/-- **The action of `G` on the representing scheme.** If `𝒫` is finite étale over `Ell/B`, an
action of `G` on `𝒫` induces an action on the finite étale `S`-scheme `𝒫_{E/S}`, where `g` acts by
`autRep`. -/
-- exposed because the statement of `finiteEtaleAction_map_hom` identifies the object with `D.rep X`
@[expose]
noncomputable def finiteEtaleAction (X : EllObj B) : SingleObj G ⥤ FiniteEtaleScheme X.base :=
  SingleObj.functor (X := FiniteEtaleScheme.ofOver (D.rep X))
    { toFun g := .of (ObjectProperty.homMk (D.autRep X (ρ g)).asIso.hom)
      map_one' := by
        ext1
        exact ObjectProperty.hom_ext _ (by simp)
      map_mul' g h := by
        ext1
        exact ObjectProperty.hom_ext _ (by simp) }

/-- The scheme on which `finiteEtaleAction` acts is the representing scheme. -/
@[simp]
theorem finiteEtaleAction_obj_obj (X : EllObj B) :
    ((D.finiteEtaleAction ρ X).obj (SingleObj.star G)).obj = D.rep X :=
  (rfl)

/-- An element `g` acts on the representing scheme by `autRep`. -/
@[simp]
theorem finiteEtaleAction_map_hom (X : EllObj B) (g : G) :
    ((D.finiteEtaleAction ρ X).map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom =
      (D.autRep X (ρ g)).asIso.hom :=
  (rfl)

variable {ρ} {ψ : P ⟶ Q} [Finite G]

/-- Over an object `X = (E/S)`, the fppf quotient of `𝒫` by `G` is represented by `𝒫_{E/S} / G`. -/
private theorem exists_representableBy_quotient (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    ∃ r : (Q.fibre X).RepresentableBy (FiniteEtaleScheme.quotient (D.finiteEtaleAction ρ X)).obj,
      r.homEquiv (FiniteEtaleScheme.quotientπ (D.finiteEtaleAction ρ X)).hom =
        ψ.app _ (D.universal X) := by
  let F := D.finiteEtaleAction ρ X
  let R := D.representableBy X
  -- `(P.fibre X).obj (op T)` is `P.obj` of the base change of `X` to `T` by definition, and in the
  -- same way for `Q` and for restriction maps; `hψ`, `hR` and `hρ` record the formulas for `P` and
  -- `Q` which are used below for the points `y` of the scheme representing `P`
  have hψ {T : Over X.base} (y : T ⟶ D.rep X) :
      (Q.fibre X).map y.op (ψ.app _ (D.universal X)) = ψ.app _ (R.homEquiv y) := by
    rw [R.homEquiv_eq y, D.representableBy_homEquiv_id]
    exact (NatTrans.naturality_apply ψ (X.baseChangeFunctor.map y).op (D.universal X)).symm
  have hR {T T' : Over X.base} (f : T' ⟶ T) (y : T ⟶ D.rep X) :
      R.homEquiv (f ≫ y) = P.map (X.baseChangeFunctor.map f).op (R.homEquiv y) :=
    R.homEquiv_comp f y
  have hρ {T : Over X.base} (y : T ⟶ D.rep X) (g : G) :
      R.homEquiv (y ≫ (F.map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom) =
        (ρ g).asIso.hom.app _ (R.homEquiv y) := D.homEquiv_comp_autRep_hom X (ρ g) y
  refine FiniteEtaleScheme.exists_representableBy_quotient F (h.isSeparated X)
    (isSheafFor_fibre_singleton _ ?_) _ (fun g ↦ ?_) (fun T y₁ y₂ e ↦ ?_) fun T q ↦ ?_
  · have hb : (X.baseChangeFunctor.map (FiniteEtaleScheme.quotientπ F).hom).base =
        (FiniteEtaleScheme.quotientπ F).hom.left := EllObj.baseChangeFunctor_map_base _ _
    have : IsFinite (X.baseChangeFunctor.map (FiniteEtaleScheme.quotientπ F).hom).base :=
      hb ▸ FiniteEtaleScheme.isFinite_hom_left _
    have : Etale (X.baseChangeFunctor.map (FiniteEtaleScheme.quotientπ F).hom).base :=
      hb ▸ FiniteEtaleScheme.etale_hom_left _
    have : Surjective (X.baseChangeFunctor.map (FiniteEtaleScheme.quotientπ F).hom).base :=
      hb ▸ FiniteEtaleScheme.surjective_quotientπ_hom_left F
    exact h.isSheafFor _
  · have hg : R.homEquiv (F.map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom =
        (ρ g).asIso.hom.app _ (D.universal X) :=
      (congrArg R.homEquiv (Category.id_comp _).symm).trans ((hρ (𝟙 (D.rep X)) g).trans
        (congrArg _ (D.representableBy_homEquiv_id X)))
    refine (hψ _).trans ((congrArg _ hg).trans ?_)
    exact ConcreteCategory.congr_hom (congrArg (NatTrans.app · _) (h.comp_eq g)) (D.universal X)
  · obtain ⟨R', hR', hy⟩ := h.exists_map_eq (X := X.baseChangeFunctor.obj T) _ _
      ((hψ y₁).symm.trans (e.trans (hψ y₂)))
    refine ⟨_, Scheme.fppfTopology.overEquiv_symm_mem_over T R' hR', fun U f hf ↦ ?_⟩
    obtain ⟨g, hg⟩ := hy (X.baseChangeFunctor.map f) hf
    refine ⟨g, R.homEquiv.injective ?_⟩
    exact (hR f _).trans ((congrArg _ (hρ y₁ g)).trans (hg.trans (hR f y₂).symm))
  · obtain ⟨R', hR', hq⟩ := h.exists_app_eq (X := X.baseChangeFunctor.obj T) q
    refine ⟨_, Scheme.fppfTopology.overEquiv_symm_mem_over T R' hR', fun U f hf ↦ ?_⟩
    obtain ⟨p, hp⟩ := hq (X.baseChangeFunctor.map f) hf
    exact ⟨R.homEquiv.symm p, (hψ _).trans ((congrArg _ (R.homEquiv.apply_symm_apply p)).trans hp)⟩

/-- **The fppf quotient of a finite étale moduli problem by a finite group is relatively
representable.** Over an object `(E/S)` of `Ell/B` it is represented by the quotient
`𝒫_{E/S} / G` of the scheme representing `𝒫`. The quotient map corresponds to the image of the
universal `𝒫`-structure (`fppfQuotient_homEquiv_comp_fppfQuotientπ`). -/
noncomputable def fppfQuotient (h : IsFppfQuotient ρ ψ) : Q.RelRepData where
  rep X := (FiniteEtaleScheme.quotient (D.finiteEtaleAction ρ X)).obj
  representableBy X := (D.exists_representableBy_quotient h X).choose

/-- The fppf quotient is represented by the quotient of the representing scheme. -/
@[simp]
theorem fppfQuotient_rep (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    (D.fppfQuotient h).rep X = (FiniteEtaleScheme.quotient (D.finiteEtaleAction ρ X)).obj :=
  (rfl)

/-- The projection `𝒫_{E/S} ⟶ 𝒫_{E/S} / G`, as a morphism to the scheme representing the fppf
quotient. -/
noncomputable def fppfQuotientπ (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    D.rep X ⟶ (D.fppfQuotient h).rep X :=
  (FiniteEtaleScheme.quotientπ (D.finiteEtaleAction ρ X)).hom

/-- **The projection to the quotient induces `ψ` on points**: if a point `y` of `𝒫_{E/S}`
corresponds to a `𝒫`-structure `α`, its image in `𝒫_{E/S} / G` corresponds to `ψ α`. -/
@[simp]
theorem fppfQuotient_homEquiv_comp_fppfQuotientπ (h : IsFppfQuotient ρ ψ) (X : EllObj B)
    {T : Over X.base} (y : T ⟶ D.rep X) :
    ((D.fppfQuotient h).representableBy X).homEquiv (y ≫ D.fppfQuotientπ h X) =
      ψ.app _ ((D.representableBy X).homEquiv y) := by
  have hc : ((D.fppfQuotient h).representableBy X).homEquiv (D.fppfQuotientπ h X) =
      ψ.app _ (D.universal X) := (D.exists_representableBy_quotient h X).choose_spec
  rw [Functor.RepresentableBy.homEquiv_comp, hc, (D.representableBy X).homEquiv_eq y,
    D.representableBy_homEquiv_id]
  exact (NatTrans.naturality_apply ψ (X.baseChangeFunctor.map y).op (D.universal X)).symm

instance isFinite_fppfQuotientπ_left (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    IsFinite (D.fppfQuotientπ h X).left :=
  FiniteEtaleScheme.isFinite_hom_left _

instance etale_fppfQuotientπ_left (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    Etale (D.fppfQuotientπ h X).left :=
  FiniteEtaleScheme.etale_hom_left _

instance surjective_fppfQuotientπ_left (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    Surjective (D.fppfQuotientπ h X).left :=
  FiniteEtaleScheme.surjective_quotientπ_hom_left _

/-- The fppf quotient of a finite étale moduli problem by a finite group is finite over `Ell/B`. -/
theorem hasProperty_isFinite_fppfQuotient (h : IsFppfQuotient ρ ψ) :
    (D.fppfQuotient h).HasProperty @IsFinite :=
  (RelRepData.hasProperty_iff _).2 fun X ↦
    ((finiteEtaleSchemeProperty_iff _).1
      (FiniteEtaleScheme.quotient (D.finiteEtaleAction ρ X)).property).1

/-- The fppf quotient of a finite étale moduli problem by a finite group is étale over `Ell/B`. -/
theorem hasProperty_etale_fppfQuotient (h : IsFppfQuotient ρ ψ) :
    (D.fppfQuotient h).HasProperty @Etale :=
  (RelRepData.hasProperty_iff _).2 fun X ↦
    ((finiteEtaleSchemeProperty_iff _).1
      (FiniteEtaleScheme.quotient (D.finiteEtaleAction ρ X)).property).2

end RelRepData

/-- **Structures of the quotient lift after a finite étale covering.** If `𝒬` is the fppf quotient
of a finite étale moduli problem `𝒫` by a finite group, every `𝒬`-structure on `(E/S)` is the image
of a `𝒫`-structure after base change along a finite étale surjective morphism to `S`. -/
theorem IsFppfQuotient.exists_isFinite_etale_surjective_app_eq [Finite G] {ρ : G →* Aut P}
    {ψ : P ⟶ Q} (h : IsFppfQuotient ρ ψ) (D : P.RelRepData) [∀ X, IsFinite (D.rep X).hom]
    [∀ X, Etale (D.rep X).hom] {X : EllObj B} (q : Q.obj (op X)) :
    ∃ (Y : EllObj B) (f : Y ⟶ X), IsFinite f.base ∧ Etale f.base ∧ Surjective f.base ∧
      ∃ p : P.obj (op Y), ψ.app _ p = Q.map f.op q := by
  let R := (D.fppfQuotient h).representableBy X
  let π := D.fppfQuotientπ h X
  -- `z` is the section of `𝒫_{E/S} / G` classifying `q`, and `T` is its preimage in `𝒫_{E/S}`
  let z : Over.mk (𝟙 X.base) ⟶ (D.fppfQuotient h).rep X :=
    R.homEquiv.symm (Q.map (X.baseChangeFunctorHom (Over.mk (𝟙 X.base))).op q)
  let T : Over X.base := Over.mk (pullback.fst z.left π.left)
  let a : T ⟶ Over.mk (𝟙 X.base) := Over.homMk (pullback.fst z.left π.left) (Category.comp_id _)
  have hz : z.left ≫ ((D.fppfQuotient h).rep X).hom = 𝟙 X.base := Over.w z
  let b : T ⟶ D.rep X := Over.homMk (pullback.snd z.left π.left) (by
    rw [← Over.w π, ← pullback.condition_assoc, hz]
    exact Category.comp_id _)
  have hab : b ≫ π = a ≫ z := Over.OverMorphism.ext pullback.condition.symm
  have hb : (X.baseChangeFunctorHom T).base = pullback.fst z.left π.left :=
    X.baseChangeFunctorHom_base T
  refine ⟨X.baseChangeFunctor.obj T, X.baseChangeFunctorHom T, ?_, ?_, ?_,
    (D.representableBy X).homEquiv b, ?_⟩
  · exact hb ▸ (inferInstance : IsFinite (pullback.fst z.left π.left))
  · exact hb ▸ (inferInstance : Etale (pullback.fst z.left π.left))
  · exact hb ▸ (inferInstance : Surjective (pullback.fst z.left π.left))
  · refine (D.fppfQuotient_homEquiv_comp_fppfQuotientπ h X b).symm.trans ?_
    rw [hab, R.homEquiv_comp, ← X.baseChangeFunctor_map_baseChangeFunctorHom a, op_comp,
      Functor.map_comp_apply]
    exact congrArg (Q.map (X.baseChangeFunctor.map a).op) (R.homEquiv.apply_symm_apply _)

end TauCeti.AlgebraicGeometry.ModuliProblem
