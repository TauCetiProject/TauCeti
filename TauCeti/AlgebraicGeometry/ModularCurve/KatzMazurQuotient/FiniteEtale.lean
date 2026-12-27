/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Quotient
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Basic
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Descent
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Lifts
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sheaf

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

On every representing scheme `ψ` is the categorical quotient by `G`. So `𝒬` is a Katz–Mazur quotient
of `𝒫` (`ModuliProblem.IsFppfQuotient.katzMazurQuotientData`), and every `G`-invariant morphism from
`𝒫` to a relatively representable moduli problem factors uniquely through `ψ`
(`ModuliProblem.IsFppfQuotient.existsUnique_comp_eq`).

If `𝒬` is already known to be relatively representable, the sheaf conditions hold automatically
(`ModuliProblem.IsFppfQuotient.of_relRepData`). Quotients can be taken in stages: the quotient of
`𝒫` by a subgroup followed by a further quotient is a quotient of `𝒫`
(`ModuliProblem.IsFppfQuotient.trans`).

Here the moduli problem `𝒬` is given, and the conditions on `ψ` show that it is represented by
quotients. For a free action on a moduli problem which is affine over `Ell/B`, the file
`TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free` constructs a quotient from the
action alone.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.IsFppfQuotient ρ ψ`: `ψ` exhibits its target as the fppf
  quotient of its source by the action `ρ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.finiteEtaleAction`: the action of a group on
  the finite étale schemes representing a moduli problem.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.fppfQuotient`: the fppf quotient is
  represented by the quotients of the representing schemes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsFppfQuotient.katzMazurQuotientData`: the fppf quotient
  is a Katz–Mazur quotient.

The projection from `𝒫_{E/S}` to its quotient is the morphism `RelRepData.mapRep` induced by `ψ`. It
is the quotient map `FiniteEtaleScheme.quotientπ`
(`ModuliProblem.RelRepData.mapRep_fppfQuotient_comp_eqToHom`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé V, §§1 and 2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapters 4 and 7.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry

/-- **Coverings can be refined locally.** Let `p` be a condition on the arrows of `Ell/B` to
`X = (E/S)`. If, for every arrow `f : Y ⟶ X` over a member of an fppf covering of `S`, the arrows
`g ≫ f` satisfy `p` for all `g` over the members of an fppf covering of the base of `Y`, then `p`
holds for all arrows over the members of a single fppf covering of `S`. -/
theorem EllObj.exists_mem_fppfTopology_of_forall_exists {B : Scheme.{u}} {X : EllObj B}
    {p : ∀ ⦃Y : EllObj B⦄, (Y ⟶ X) → Prop} {R : Sieve X.base} (hR : R ∈ Scheme.fppfTopology X.base)
    (h : ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base → ∃ R' ∈ Scheme.fppfTopology Y.base,
      ∀ ⦃Z : EllObj B⦄ (g : Z ⟶ Y), R' g.base → p (g ≫ f)) :
    ∃ R' ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R' f.base → p f := by
  choose R' hR' hp using fun T (k : T ⟶ X.base) (hk : R k) ↦
    h (X.baseChangeFunctorHom (Over.mk k)) (by rwa [EllObj.baseChangeFunctorHom_base])
  refine ⟨Sieve.bind R fun T k hk ↦ R' T k hk, GrothendieckTopology.bind_covering _ hR
    fun T k hk ↦ hR' T k hk, fun Y f hf ↦ ?_⟩
  obtain ⟨T, g, k, hk, hg, hgk⟩ := hf
  -- the base of the base change of `X` along `k` is `T` by definition
  let g' : Y.base ⟶ (X.baseChangeFunctor.obj (Over.mk k)).base := g
  have hg' : g' ≫ (X.baseChangeFunctorHom (Over.mk k)).base = f.base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact hgk
  rw [← EllObj.Hom.lift_comp (X.baseChangeFunctorHom (Over.mk k)) f g' hg']
  exact hp T k hk _ (by rw [EllObj.Hom.lift_base]; exact hg)

namespace ModuliProblem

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

namespace IsFppfQuotient

variable {ρ : G →* Aut P} {ψ : P ⟶ Q}

/-- **Quotients which are already representable.** If `𝒬` is relatively representable, it satisfies
the sheaf conditions, so `ψ : 𝒫 ⟶ 𝒬` exhibits `𝒬` as the fppf quotient of `𝒫` by `G` as soon as it
is invariant, its fibres are fppf-locally orbits, and it is fppf-locally surjective. -/
theorem of_relRepData (D : Q.RelRepData) (comp_eq : ∀ g : G, (ρ g).asIso.hom ≫ ψ = ψ)
    (exists_map_eq : ∀ ⦃X : EllObj B⦄ (p p' : P.obj (op X)), ψ.app _ p = ψ.app _ p' →
      ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
        ∃ g : G, P.map f.op ((ρ g).asIso.hom.app _ p) = P.map f.op p')
    (exists_app_eq : ∀ ⦃X : EllObj B⦄ (q : Q.obj (op X)),
      ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
        ∃ p : P.obj (op Y), ψ.app _ p = Q.map f.op q) : IsFppfQuotient ρ ψ where
  comp_eq := comp_eq
  exists_map_eq := exists_map_eq
  exists_app_eq := exists_app_eq
  isSeparated X := by
    have := (D.representableBy X).isRepresentable
    exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fppfTopology.over X.base) (Q.fibre X)).isSeparated
  isSheafFor _ _ f _ _ _ := D.satisfiesFpqcDescent.isSheafFor f

/-- If `𝒫` and `𝒬` have exactly one structure on every object, then `𝒬` is the fppf quotient of `𝒫`
by every group. This is what happens over the empty base. -/
theorem of_unique [∀ X, Unique (P.obj X)] [∀ X, Unique (Q.obj X)] : IsFppfQuotient ρ ψ :=
  .of_relRepData ((RelRepData.tensorUnit B).ofIso Q.isoTensorUnitOfUnique.symm)
    (fun _ ↦ by ext; exact Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩)
    fun _ _ ↦ ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ _ _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩

variable {R : ModuliProblem B}

/-- Following the quotient morphism by an isomorphism gives another quotient morphism. -/
theorem comp_of_isIso (h : IsFppfQuotient ρ ψ) (e : Q ⟶ R) [IsIso e] :
    IsFppfQuotient ρ (ψ ≫ e) where
  comp_eq g := by rw [← Category.assoc, h.comp_eq]
  exists_map_eq X p p' hp := h.exists_map_eq p p' <|
    injective_of_mono (e.app (op X)) (by simpa using hp)
  exists_app_eq X q := by
    obtain ⟨S, hS, H⟩ := h.exists_app_eq ((inv e).app _ q)
    refine ⟨S, hS, fun Y f hf ↦ ?_⟩
    obtain ⟨p, hp⟩ := H f hf
    have he : e.app _ ((inv e).app _ q) = q := by
      rw [← comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app, id_apply]
    exact ⟨p, by rw [NatTrans.comp_app, comp_apply, hp, NatTrans.naturality_apply, he]⟩
  isSeparated X := Presieve.isSeparated_iso _ (Functor.isoWhiskerLeft _ (asIso e)) (h.isSeparated X)
  isSheafFor _ _ f _ _ _ := Presieve.isSheafFor_iso (asIso e) (h.isSheafFor f)

/-- **Quotients in stages.** Let `ψ : 𝒫 ⟶ 𝒬` be the fppf quotient by a group `K` acting through
`i : K →* G`, and `ψ' : 𝒬 ⟶ ℛ` the fppf quotient by a group `G'`. If the automorphisms of `𝒬` given
by `G'` are those induced by `G`, then `ψ ≫ ψ'` is the fppf quotient of `𝒫` by `G`. -/
theorem trans {K : Type*} [Group K] {i : K →* G} (h : IsFppfQuotient (ρ.comp i) ψ)
    {G' : Type*} [Group G'] {ρ' : G' →* Aut Q} {ψ' : Q ⟶ R} (h' : IsFppfQuotient ρ' ψ')
    (hG : ∀ g, ∃ g', (ρ g).asIso.hom ≫ ψ = ψ ≫ (ρ' g').asIso.hom)
    (hG' : ∀ g', ∃ g, (ρ g).asIso.hom ≫ ψ = ψ ≫ (ρ' g').asIso.hom) :
    IsFppfQuotient ρ (ψ ≫ ψ') where
  comp_eq g := by
    obtain ⟨g', hg⟩ := hG g
    rw [← Category.assoc, hg, Category.assoc, h'.comp_eq]
  exists_map_eq X p p' e := by
    obtain ⟨S, hS, H⟩ := h'.exists_map_eq (ψ.app _ p) (ψ.app _ p') (by simpa using e)
    refine EllObj.exists_mem_fppfTopology_of_forall_exists hS fun Y f hf ↦ ?_
    obtain ⟨g', hg'⟩ := H f hf
    obtain ⟨g, hg⟩ := hG' g'
    -- a lift `g` of `g'` moves `p` into the fibre of `p'`, and then `K` moves it to `p'`
    have e' : ψ.app _ (P.map f.op ((ρ g).asIso.hom.app _ p)) = ψ.app _ (P.map f.op p') := by
      have hgp : ψ.app _ ((ρ g).asIso.hom.app _ p) = (ρ' g').asIso.hom.app _ (ψ.app _ p) := by
        rw [← comp_apply, ← NatTrans.comp_app, hg, NatTrans.comp_app, comp_apply]
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ← hg', hgp]
    obtain ⟨S', hS', H'⟩ := h.exists_map_eq _ _ e'
    refine ⟨S', hS', fun Z k hk ↦ ?_⟩
    obtain ⟨c, hc⟩ := H' k hk
    refine ⟨i c * g, ?_⟩
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hc, map_mul, Aut.mul_asIso,
      Iso.trans_hom, NatTrans.comp_app, comp_apply, MonoidHom.comp_apply,
      NatTrans.naturality_apply]
  exists_app_eq X r := by
    obtain ⟨S, hS, H⟩ := h'.exists_app_eq r
    refine EllObj.exists_mem_fppfTopology_of_forall_exists hS fun Y f hf ↦ ?_
    obtain ⟨q, hq⟩ := H f hf
    obtain ⟨S', hS', H'⟩ := h.exists_app_eq q
    refine ⟨S', hS', fun Z k hk ↦ ?_⟩
    obtain ⟨p, hp⟩ := H' k hk
    exact ⟨p, by rw [NatTrans.comp_app, comp_apply, hp, NatTrans.naturality_apply, hq, op_comp,
      Functor.map_comp_apply]⟩
  isSeparated := h'.isSeparated
  isSheafFor := h'.isSheafFor

end IsFppfQuotient

namespace RelRepData

variable (D : P.RelRepData)

variable [∀ X, IsFinite (D.rep X).hom] [∀ X, Etale (D.rep X).hom] (ρ : G →* Aut P)

/-- **The action of `G` on the representing scheme.** If `𝒫` is finite étale over `Ell/B`, an
action of `G` on `𝒫` induces an action on the finite étale `S`-scheme `𝒫_{E/S}`: the action
`repAction`, in the category of finite étale `S`-schemes. -/
-- exposed because the statement of `finiteEtaleAction_map_hom` identifies the object with `D.rep X`
@[expose]
noncomputable def finiteEtaleAction (X : EllObj B) : SingleObj G ⥤ FiniteEtaleScheme X.base :=
  SingleObj.functor (((ObjectProperty.fullyFaithfulι _).mulEquivEnd
    (FiniteEtaleScheme.ofOver (D.rep X))).symm.toMonoidHom.comp
      ((Aut.toEnd (X := D.rep X)).comp (D.repAction ρ X)))

/-- The scheme on which `finiteEtaleAction` acts is the representing scheme. -/
@[simp]
theorem finiteEtaleAction_obj_obj (X : EllObj B) :
    ((D.finiteEtaleAction ρ X).obj (SingleObj.star G)).obj = D.rep X :=
  (rfl)

/-- An element `g` acts on the representing scheme by the morphism induced by its action on `𝒫`. -/
@[simp]
theorem finiteEtaleAction_map_hom (X : EllObj B) (g : G) :
    ((D.finiteEtaleAction ρ X).map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom =
      D.mapRep D (ρ g).asIso.hom X :=
  -- The left side is `(D.repAction ρ X g).asIso.hom` by definition of `SingleObj.functor`, of
  -- `Aut.toEnd`, and of the inverse of `mulEquivEnd`, which bundles a morphism of `Over X.base` as
  -- one of the full subcategory. Its type depends on `finiteEtaleAction`, which blocks rewriting.
  D.repAction_asIso_hom ρ X g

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
    rw [← D.map_baseChangeFunctor_map_universal y]
    exact (NatTrans.naturality_apply ψ (X.baseChangeFunctor.map y).op (D.universal X)).symm
  have hR {T T' : Over X.base} (f : T' ⟶ T) (y : T ⟶ D.rep X) :
      R.homEquiv (f ≫ y) = P.map (X.baseChangeFunctor.map f).op (R.homEquiv y) :=
    R.homEquiv_comp f y
  have hρ {T : Over X.base} (y : T ⟶ D.rep X) (g : G) :
      R.homEquiv (y ≫ (F.map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom) =
        (ρ g).asIso.hom.app _ (R.homEquiv y) := by
    rw [finiteEtaleAction_map_hom]
    exact homEquiv_comp_mapRep _ X y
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
`𝒫_{E/S} / G` of the scheme representing `𝒫`. The quotient map is the morphism of representing
schemes induced by `ψ` (`mapRep_fppfQuotient_comp_eqToHom`). -/
noncomputable def fppfQuotient (h : IsFppfQuotient ρ ψ) : Q.RelRepData where
  rep X := (FiniteEtaleScheme.quotient (D.finiteEtaleAction ρ X)).obj
  representableBy X := (D.exists_representableBy_quotient h X).choose

/-- The fppf quotient is represented by the quotient of the representing scheme. -/
@[simp]
theorem fppfQuotient_rep (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    (D.fppfQuotient h).rep X = (FiniteEtaleScheme.quotient (D.finiteEtaleAction ρ X)).obj :=
  (rfl)

/-- The form of `mapRep_fppfQuotient_comp_eqToHom` used in this file, without the identity morphism
`eqToHom`. The two sides have the same target only by definition of `fppfQuotient`
(`fppfQuotient_rep`), so that this is not a public statement. -/
private theorem mapRep_fppfQuotient (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    D.mapRep (D.fppfQuotient h) ψ X = (FiniteEtaleScheme.quotientπ (D.finiteEtaleAction ρ X)).hom :=
  ((D.fppfQuotient h).representableBy X).homEquiv.injective <|
    (homEquiv_mapRep ψ X).trans (D.exists_representableBy_quotient h X).choose_spec.symm

/-- **The morphism `𝒫_{E/S} ⟶ 𝒬_{E/S}` induced by `ψ` is the projection to the quotient**
`𝒫_{E/S} / G`, that is, the quotient map `FiniteEtaleScheme.quotientπ` of finite étale `S`-schemes,
under the identification `fppfQuotient_rep` of the targets. -/
theorem mapRep_fppfQuotient_comp_eqToHom (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    D.mapRep (D.fppfQuotient h) ψ X ≫ eqToHom (D.fppfQuotient_rep h X) =
      (FiniteEtaleScheme.quotientπ (D.finiteEtaleAction ρ X)).hom :=
  -- `fppfQuotient_rep` holds by definition, so `eqToHom` is the identity
  (Category.comp_id _).trans (D.mapRep_fppfQuotient h X)

instance isFinite_mapRep_fppfQuotient_left (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    IsFinite (D.mapRep (D.fppfQuotient h) ψ X).left := by
  rw [mapRep_fppfQuotient]
  exact FiniteEtaleScheme.isFinite_hom_left _

instance etale_mapRep_fppfQuotient_left (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    Etale (D.mapRep (D.fppfQuotient h) ψ X).left := by
  rw [mapRep_fppfQuotient]
  exact FiniteEtaleScheme.etale_hom_left _

instance surjective_mapRep_fppfQuotient_left (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    Surjective (D.mapRep (D.fppfQuotient h) ψ X).left := by
  rw [mapRep_fppfQuotient]
  exact FiniteEtaleScheme.surjective_quotientπ_hom_left _

/-- **The fppf quotient is computed on every representing scheme**: for every object `X = (E/S)` of
`Ell/B`, the morphism `𝒫_{E/S} ⟶ 𝒬_{E/S}` is the categorical quotient by `G` in schemes. -/
theorem isCategoricalQuotient_mapRep_fppfQuotient (h : IsFppfQuotient ρ ψ) (X : EllObj B) :
    CategoryTheory.IsCategoricalQuotient (D.schemeAction ρ X)
      (D.mapRep (D.fppfQuotient h) ψ X).left :=
  .of_existsUnique_comp_eq
    (fun g ↦ schemeAction_asIso_hom_comp_mapRep_left (h.comp_eq g) X) fun Z f hf ↦ by
      rw [mapRep_fppfQuotient]
      refine FiniteEtaleScheme.existsUnique_quotientπ_hom_left_comp_eq (D.finiteEtaleAction ρ X) f
        fun g ↦ ?_
      rw [finiteEtaleAction_map_hom, ← schemeAction_asIso_hom]
      exact hf g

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

namespace IsFppfQuotient

variable [Finite G] {ρ : G →* Aut P} {ψ : P ⟶ Q} (h : IsFppfQuotient ρ ψ) (D : P.RelRepData)
  [∀ X, IsFinite (D.rep X).hom] [∀ X, Etale (D.rep X).hom]

/-- **The fppf quotient of a finite étale moduli problem by a finite group is a Katz–Mazur
quotient**: `𝒬` is the quotient of `𝒫` by `G` in the sense of `KatzMazurQuotientData`. -/
noncomputable def katzMazurQuotientData : KatzMazurQuotientData P Q G where
  q := ψ
  act := ρ
  relRep := D
  relRep' := D.fppfQuotient h
  act_asIso_hom_comp_q := h.comp_eq
  isCategoricalQuotient_of_representableBy _ U _ _ _ _ :=
    D.isCategoricalQuotient_mapRep_fppfQuotient h U

-- The next four lemmas are not generated by `simps`, which needs an exposed definition.
/-- The quotient morphism of `katzMazurQuotientData` is `ψ`. -/
@[simp]
theorem katzMazurQuotientData_q : (h.katzMazurQuotientData D).q = ψ :=
  (rfl)

/-- The action of `katzMazurQuotientData` is the given one. -/
@[simp]
theorem katzMazurQuotientData_act : (h.katzMazurQuotientData D).act = ρ :=
  (rfl)

/-- The representing schemes of `𝒫` in `katzMazurQuotientData` are the given ones. -/
@[simp]
theorem katzMazurQuotientData_relRep : (h.katzMazurQuotientData D).relRep = D :=
  (rfl)

/-- The representing schemes of `𝒬` in `katzMazurQuotientData` are the quotients. -/
@[simp]
theorem katzMazurQuotientData_relRep' : (h.katzMazurQuotientData D).relRep' = D.fppfQuotient h :=
  (rfl)

include h D in
/-- **The universal property of the fppf quotient**: every `G`-invariant morphism from `𝒫` to a
relatively representable moduli problem factors uniquely through `ψ : 𝒫 ⟶ 𝒬`. -/
theorem existsUnique_comp_eq {P'' : ModuliProblem B} (D'' : P''.RelRepData) (φ : P ⟶ P'')
    (hφ : ∀ g : G, (ρ g).asIso.hom ≫ φ = φ) : ∃! χ : Q ⟶ P'', ψ ≫ χ = φ :=
  existsUnique_comp_eq_of_isCategoricalQuotient_mapRep
    (D.isCategoricalQuotient_mapRep_fppfQuotient h) D'' φ hφ

include h D in
/-- **Structures of the quotient lift after a finite étale covering.** If `𝒬` is the fppf quotient
of a finite étale moduli problem `𝒫` by a finite group, every `𝒬`-structure on `(E/S)` is the image
of a `𝒫`-structure after base change along a finite étale surjective morphism to `S`. -/
theorem exists_isFinite_etale_surjective_app_eq {X : EllObj B} (q : Q.obj (op X)) :
    ∃ (Y : EllObj B) (f : Y ⟶ X), IsFinite f.base ∧ Etale f.base ∧ Surjective f.base ∧
      ∃ p : P.obj (op Y), ψ.app _ p = Q.map f.op q := by
  -- the covering is the scheme of lifts of `q`, a base change of `𝒫_{E/S} ⟶ 𝒬_{E/S}`
  let D' := D.fppfQuotient h
  refine ⟨_, X.baseChangeFunctorHom (D.lifts D' ψ q), ?_, ?_, ?_, D.universalLift D' ψ q,
    D.app_universalLift D' ψ q⟩ <;> rw [EllObj.baseChangeFunctorHom_base]
  · exact D.lifts_hom_mem_of_mapRep_left (W := @IsFinite) D' ψ q
      (D.isFinite_mapRep_fppfQuotient_left h X)
  · exact D.lifts_hom_mem_of_mapRep_left (W := @Etale) D' ψ q
      (D.etale_mapRep_fppfQuotient_left h X)
  · exact D.lifts_hom_mem_of_mapRep_left (W := @Surjective) D' ψ q
      (D.surjective_mapRep_fppfQuotient_left h X)

end IsFppfQuotient

end ModuliProblem

end TauCeti.AlgebraicGeometry
