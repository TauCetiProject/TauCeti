/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
public import TauCeti.AlgebraicGeometry.Sites.Etale.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
import TauCeti.AlgebraicGeometry.Limits.Coproduct.KernelPair
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization

/-!
# Étale torsors under a constant group from schemes with a simply transitive action

Let `S` be a scheme, `A` a group and `P` a scheme étale over `S` with an action `ρ` of `A` by
automorphisms over `S`. Suppose that the action is simply transitive on the fibres of `P ⟶ S`,
that is, the square

```
∐_A P --(a, t) ↦ ρ a t--> P
  |                        |
  ∇                        p
  v                        v
  P ---------- p --------> S
```

is cartesian (`P ×_S P ≅ A × P`), and that `p` is surjective. Then the sheaf of sections of `P` on
the small étale site of `S`, `U ↦ Hom_S(U, P)`, is a torsor under the constant étale sheaf of
groups `A`, whose sections over `U` are the locally constant functions `U → A`
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf S A`). A locally constant function `f`
acts on a section `s` by `s` followed by `ρ a` on the fibre of `f` over `a`, that is, by
`f.toSigma s ≫ Sigma.desc ρ`
(`AlgebraicGeometry.Scheme.Etale.sectionsTorsorSectionEquiv_smul_left`).

This is how a finite étale Galois cover with group `A`, such as the Lang torsor of a commutative
algebraic group over a finite field, becomes a torsor of sheaves, to which the contracted products
with representations of `A` (`CategoryTheory.Sheaf.Torsor.associatedSheaf`) apply.

## Main declarations

* `AlgebraicGeometry.Scheme.Etale.sectionsTorsor P ρ h`: the sheaf of sections of `P`, as a torsor
  under the constant étale sheaf of groups `A`.
* `AlgebraicGeometry.Scheme.Etale.sectionsTorsorSectionEquiv`: the sections of `sectionsTorsor`
  over `U` are the morphisms `U ⟶ P` over `S`; restriction is precomposition
  (`AlgebraicGeometry.Scheme.Etale.sectionsTorsorSectionEquiv_map`).
* `AlgebraicGeometry.Scheme.Etale.sectionsTorsorSectionEquiv_smul_left`: the action of a locally
  constant function on a section.
* `AlgebraicGeometry.Scheme.Etale.comp_sectionsTorsorSectionEquiv_smul_left`: on a fibre of the
  locally constant function `f` over `a`, the section `f • s` is `s` followed by `ρ a`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §2 (Galois covers).
* P. Deligne, *SGA 4½*, Sommes trigonométriques, §1.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}} {A : Type u} [Group A] (P : S.Etale) (ρ : A →* End P)

/-- The structure morphism of `P` is invariant under the action: folding the copies of `P` by the
action or by the identity gives the same morphism to `S`. -/
private lemma sigmaDesc_comp_hom :
    Sigma.desc (fun a ↦ (ρ a).asHom.left) ≫ P.hom = Sigma.desc (fun _ : A ↦ 𝟙 P.left) ≫ P.hom :=
  Sigma.hom_ext _ _ fun a ↦ by simp

/-- The action of a locally constant function `f : U → A` on a morphism `s : U ⟶ P` over `S`:
on the fibre of `f` over `a`, it is `s` followed by `ρ a`. -/
private noncomputable def smulSection {U : S.Etale} (f : LocallyConstant U.left A) (s : U ⟶ P) :
    U ⟶ P :=
  MorphismProperty.Over.homMk (f.toSigma s.left ≫ Sigma.desc fun a ↦ (ρ a).asHom.left) (by
    rw [Category.assoc, sigmaDesc_comp_hom, LocallyConstant.toSigma_sigmaDesc_assoc]
    simp)

private lemma smulSection_left {U : S.Etale} (f : LocallyConstant U.left A) (s : U ⟶ P) :
    (smulSection P ρ f s).left = f.toSigma s.left ≫ Sigma.desc fun a ↦ (ρ a).asHom.left :=
  (rfl)

private lemma comp_smulSection_left {U : S.Etale} (f : LocallyConstant U.left A) (s : U ⟶ P)
    {V : Scheme.{u}} (j : V ⟶ U.left) {a : A} (h : ∀ v, f (j v) = a) :
    j ≫ (smulSection P ρ f s).left = j ≫ s.left ≫ (ρ a).asHom.left := by
  rw [smulSection_left, f.comp_toSigma_of_forall_eq_assoc _ j h, Sigma.ι_comp_desc]

/-- The constant function `1` acts trivially. -/
private lemma smulSection_one {U : S.Etale} (s : U ⟶ P) : smulSection P ρ 1 s = s := by
  apply MorphismProperty.Over.Hom.ext
  simpa using comp_smulSection_left P ρ 1 s (𝟙 _) (a := 1) fun _ ↦ rfl

/-- The action of a product of locally constant functions is the composite of the actions. -/
private lemma smulSection_mul {U : S.Etale} (f g : LocallyConstant U.left A) (s : U ⟶ P) :
    smulSection P ρ (f * g) s = smulSection P ρ f (smulSection P ρ g s) := by
  apply MorphismProperty.Over.Hom.ext
  -- Compare the two sides on the fibres of the pair `(f, g)`, where both are constant.
  let q : LocallyConstant U.left (A × A) :=
    ⟨fun x ↦ (f x, g x), f.isLocallyConstant.prodMk g.isLocallyConstant⟩
  refine q.hom_ext_fiberClopens fun b ↦ ?_
  have hq (x) : q (Scheme.Opens.ι (q.fiberClopens b).toOpens x) = b :=
    q.apply_ι_fiberClopens b x
  have hf (x) : f (Scheme.Opens.ι (q.fiberClopens b).toOpens x) = b.1 := congrArg Prod.fst (hq x)
  have hg (x) : g (Scheme.Opens.ι (q.fiberClopens b).toOpens x) = b.2 := congrArg Prod.snd (hq x)
  rw [comp_smulSection_left P ρ _ s _ (a := b.1 * b.2) fun x ↦ by simp [hf, hg],
    comp_smulSection_left P ρ _ _ _ hf, reassoc_of% comp_smulSection_left P ρ _ s _ hg,
    map_mul, End.mul_asHom]
  simp

/-- The action commutes with restriction along `t : V ⟶ U`, which pulls back locally constant
functions and precomposes morphisms. -/
private lemma comp_smulSection {U V : S.Etale} (t : V ⟶ U) (g : LocallyConstant U.left A)
    (s : U ⟶ P) : t ≫ smulSection P ρ g s = smulSection P ρ (g.comap t.left.base.hom) (t ≫ s) := by
  apply MorphismProperty.Over.Hom.ext
  refine (MorphismProperty.Comma.comp_left t _).trans ?_
  let f := g.comap t.left.base.hom
  refine f.hom_ext_fiberClopens fun a ↦ ?_
  have hfa (x) : f (Scheme.Opens.ι (f.fiberClopens a).toOpens x) = a :=
    f.apply_ι_fiberClopens a x
  rw [← Category.assoc, comp_smulSection_left P ρ g s _ (a := a) hfa,
    comp_smulSection_left P ρ f _ _ hfa]
  simp

/-- The action of locally constant functions `U → A` on the morphisms `U ⟶ P` over `S`. -/
@[instance_reducible]
private noncomputable def sectionsMulAction (U : S.Etale) :
    MulAction (LocallyConstant U.left A) (U ⟶ P) where
  smul := smulSection P ρ
  -- The scalar multiplication is `smulSection P ρ` by the definition just given.
  one_smul := smulSection_one P ρ
  mul_smul := smulSection_mul P ρ

/-- **The étale torsor of sections of a scheme with a simply transitive action.** Let `P` be étale
and surjective over `S`, with an action `ρ` of the group `A` over `S` which is simply transitive on
fibres: `∐_A P ≅ P ×_S P` through `(a, t) ↦ (ρ a t, t)`. Then the sheaf of sections of `P` on the
small étale site of `S` is a torsor under the constant étale sheaf of groups `A`.

Use `sectionsTorsorSectionEquiv` to identify its sections with morphisms into `P`, and
`sectionsTorsorSectionEquiv_map` and `sectionsTorsorSectionEquiv_smul_left` for restriction and the
action. -/
noncomputable def sectionsTorsor [Surjective P.hom]
    (h : IsPullback (Sigma.desc fun a ↦ (ρ a).asHom.left) (Sigma.desc fun _ : A ↦ 𝟙 P.left) P.hom
      P.hom) :
    Sheaf.Torsor (etaleLocallyConstantGrpSheaf S A) where
  sheaf := (smallEtaleTopology S).yoneda.obj P
  mulAction U := sectionsMulAction P ρ U.unop
  -- By definition, the restriction maps of the sheaf represented by `P` and of the constant sheaf
  -- are precomposition with `t.unop` and `LocallyConstant.comap`, and the action is `smulSection`.
  map_smul U V t g s := comp_smulSection P ρ t.unop g s
  coversTop := (coversTop_smallEtaleTopology_iff _).2 fun x ↦
    ⟨⟨P, ⟨𝟙 P⟩⟩, P.hom.surjective x⟩
  bijective U := by
    have H := (isPullback_sigmaDesc_iff P.hom (fun a ↦ (ρ a).asHom.left) fun a ↦ by simp).1 h
    -- Below, `f • s` is `smulSection P ρ f s` by definition of the action.
    refine ⟨fun ⟨f, s⟩ ⟨g, s'⟩ hfg ↦ ?_, fun ⟨s', s⟩ ↦ ?_⟩
    · obtain ⟨hfg, rfl : s = s'⟩ := Prod.ext_iff.1 hfg
      have hfg' : smulSection P ρ f s = smulSection P ρ g s := hfg
      have w : (smulSection P ρ f s).left ≫ P.hom = s.left ≫ P.hom := by simp
      obtain ⟨_, -, hu⟩ := H _ s.left w
      refine Prod.ext ((hu f (smulSection_left P ρ f s).symm).trans (hu g ?_).symm) rfl
      exact (smulSection_left P ρ g s).symm.trans (congrArg (·.left) hfg'.symm)
    · obtain ⟨f, hf, -⟩ := H s'.left s.left (by simp)
      have hs : smulSection P ρ f s = s' :=
        MorphismProperty.Over.Hom.ext ((smulSection_left P ρ f s).trans hf)
      exact ⟨(f, s), Prod.ext hs rfl⟩

variable [Surjective P.hom]
  (h : IsPullback (Sigma.desc fun a ↦ (ρ a).asHom.left) (Sigma.desc fun _ : A ↦ 𝟙 P.left) P.hom
    P.hom)

/-- The underlying sheaf of `sectionsTorsor P ρ h` is the sheaf represented by `P`. -/
lemma sectionsTorsor_sheaf : (sectionsTorsor P ρ h).sheaf = (smallEtaleTopology S).yoneda.obj P :=
  (rfl)

/-- The sections over `U` of the torsor `sectionsTorsor P ρ h` are the morphisms `U ⟶ P` over
`S`. -/
noncomputable def sectionsTorsorSectionEquiv (U : S.Etaleᵒᵖ) :
    (sectionsTorsor P ρ h).sheaf.obj.obj U ≃ (U.unop ⟶ P) :=
  Equiv.refl _

/-- Restriction of sections of `sectionsTorsor P ρ h` is precomposition. -/
@[simp]
lemma sectionsTorsorSectionEquiv_map {U V : S.Etaleᵒᵖ} (t : U ⟶ V)
    (s : (sectionsTorsor P ρ h).sheaf.obj.obj U) :
    sectionsTorsorSectionEquiv P ρ h V ((sectionsTorsor P ρ h).sheaf.obj.map t s) =
      t.unop ≫ sectionsTorsorSectionEquiv P ρ h U s :=
  (rfl)

/-- **The action on sections.** A locally constant function `f : U → A` acts on a section `s` of
`P` over `U` by `s` followed by `ρ a` on the fibre of `f` over `a`. -/
@[simp]
lemma sectionsTorsorSectionEquiv_smul_left {U : S.Etaleᵒᵖ} (f : LocallyConstant U.unop.left A)
    (s : (sectionsTorsor P ρ h).sheaf.obj.obj U) :
    (sectionsTorsorSectionEquiv P ρ h U
        ((show (etaleLocallyConstantGrpSheaf S A).obj.obj U from f) • s)).left =
      f.toSigma (sectionsTorsorSectionEquiv P ρ h U s).left ≫
        Sigma.desc fun a ↦ (ρ a).asHom.left :=
  (rfl)

/-- On a morphism `j` into `U` along which the locally constant function `f` takes the value `a`,
the section `f • s` is `s` followed by `ρ a`. -/
lemma comp_sectionsTorsorSectionEquiv_smul_left {U : S.Etaleᵒᵖ}
    (f : LocallyConstant U.unop.left A) (s : (sectionsTorsor P ρ h).sheaf.obj.obj U)
    {V : Scheme.{u}} (j : V ⟶ U.unop.left) {a : A} (hj : ∀ v, f (j v) = a) :
    j ≫ (sectionsTorsorSectionEquiv P ρ h U
        ((show (etaleLocallyConstantGrpSheaf S A).obj.obj U from f) • s)).left =
      j ≫ (sectionsTorsorSectionEquiv P ρ h U s).left ≫ (ρ a).asHom.left :=
  comp_smulSection_left P ρ f _ j hj

end AlgebraicGeometry.Scheme.Etale
