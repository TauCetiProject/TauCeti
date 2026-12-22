/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Monodromy
public import TauCeti.AlgebraicGeometry.FiniteEtale.Sheaf.Equivalence

/-!
# Monodromy of finite locally constant sheaves of sets

Let `S` be a scheme with a geometric point `x`. The étale fundamental group
`TauCeti.FiniteEtaleScheme.EtaleFundamentalGroup x` acts on the stalk at `x` of every étale sheaf
of sets on `S` that is locally constant with finite values, through transport of stalks along loops
(`TauCeti.FiniteEtaleScheme.stalkPathIso`). When `S` is connected, the stalk with this action
determines the sheaf: a morphism of finite locally constant sheaves is determined by its map of
stalks at `x` (`TauCeti.FiniteEtaleScheme.faithful_finiteLocallyConstantStalk`), every equivariant
map of stalks comes from a morphism
(`TauCeti.FiniteEtaleScheme.exists_finiteLocallyConstantStalk_map_eq`), and every finite set with an
action of the fundamental group with open stabilizers is the stalk of a finite locally constant
sheaf (`TauCeti.FiniteEtaleScheme.exists_equiv_finiteLocallyConstantStalk`).

These are the facts about `TauCeti.FiniteEtaleScheme.monodromyEquivalence`, transported along the
equivalence `TauCeti.FiniteEtaleScheme.finiteLocallyConstantSheafEquivalence` between finite étale
covers and finite locally constant sheaves, in the form in which they are applied to sheaves of
modules.

## Main definitions

* `TauCeti.FiniteEtaleScheme.instMulActionFiniteLocallyConstantStalk`: the monodromy action of the
  étale fundamental group on the stalk of a finite locally constant sheaf of sets. The same action
  is also an instance on the stalk written as `(Scheme.pointSmallEtale x).sheafFiber.obj F.obj`
  (`TauCeti.FiniteEtaleScheme.instMulActionSheafFiber`), the form `simp` puts the stalk in and the
  codomain of `TauCeti.FiniteEtaleScheme.germ`.

## Main results

* `TauCeti.FiniteEtaleScheme.smul_germ`: `σ` sends the germ at `p` of a section over a finite étale
  scheme to its germ at `σ • p`.
* `TauCeti.FiniteEtaleScheme.isOpen_stabilizer_finiteLocallyConstantStalk`: the action is
  continuous.
* `TauCeti.FiniteEtaleScheme.faithful_finiteLocallyConstantStalk`,
  `TauCeti.FiniteEtaleScheme.exists_finiteLocallyConstantStalk_map_eq`,
  `TauCeti.FiniteEtaleScheme.exists_equiv_finiteLocallyConstantStalk`: over a connected scheme,
  finite locally constant sheaves are finite sets with a continuous action of the fundamental group.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–7.
* The Stacks Project, Section 58.6 (tag 0BND), *Fundamental groups of schemes*.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory FintypeCatDiscrete

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)

/-- **The monodromy action.** The étale fundamental group at `x` acts on the stalk at `x` of a
finite locally constant étale sheaf of sets by transport along loops. -/
noncomputable instance instMulActionFiniteLocallyConstantStalk (F : FiniteLocallyConstantSheaf S) :
    MulAction (EtaleFundamentalGroup x) ((finiteLocallyConstantStalk x).obj F) where
  smul σ a := (stalkPathIso σ.asIso).hom.app F a
  one_smul a := by
    -- Unfold the action being defined.
    change (stalkPathIso (1 : EtaleFundamentalGroup x).asIso).hom.app F a = a
    simp [Aut.one_asIso]
  mul_smul σ τ a := by
    -- Unfold the action being defined.
    change (stalkPathIso (σ * τ).asIso).hom.app F a =
      (stalkPathIso σ.asIso).hom.app F ((stalkPathIso τ.asIso).hom.app F a)
    simp [Aut.mul_asIso]

/-- The monodromy action on the stalk of a finite locally constant sheaf of sets, with the stalk
written as the fibre of the underlying sheaf. This is the form `simp` puts the stalk in, by
`CategoryTheory.Functor.comp_obj`, and the codomain of `TauCeti.FiniteEtaleScheme.germ`; it is
`instMulActionFiniteLocallyConstantStalk`. -/
noncomputable instance instMulActionSheafFiber (F : FiniteLocallyConstantSheaf S) :
    MulAction (EtaleFundamentalGroup x) ((Scheme.pointSmallEtale x).sheafFiber.obj F.obj) :=
  instMulActionFiniteLocallyConstantStalk x F

variable {x}

/-- The monodromy action is transport of stalks along loops. -/
theorem finiteLocallyConstantStalk_smul_def (σ : EtaleFundamentalGroup x)
    (F : FiniteLocallyConstantSheaf S) (a : (finiteLocallyConstantStalk x).obj F) :
    σ • a = (stalkPathIso σ.asIso).hom.app F a :=
  (rfl)

/-- **Monodromy moves germs.** An element `σ` of the étale fundamental group sends the germ at `p`
of a section over a finite étale `S`-scheme `X` to its germ at `σ • p`. -/
@[simp]
theorem smul_germ (σ : EtaleFundamentalGroup x) (F : FiniteLocallyConstantSheaf S)
    {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    σ • germ x p F.obj s = germ x (σ • p) F.obj s :=
  stalkPathIso_hom_app_germ σ.asIso F p s

/-- Morphisms of finite locally constant sheaves induce equivariant maps of stalks. -/
theorem finiteLocallyConstantStalk_map_smul {F G : FiniteLocallyConstantSheaf S} (φ : F ⟶ G)
    (σ : EtaleFundamentalGroup x) (a : (finiteLocallyConstantStalk x).obj F) :
    (finiteLocallyConstantStalk x).map φ (σ • a) = σ • (finiteLocallyConstantStalk x).map φ a :=
  (ConcreteCategory.congr_hom ((stalkPathIso σ.asIso).hom.naturality φ) a).symm

/-- The geometric fibre of a finite étale scheme is, equivariantly, the stalk of its sheaf of
sections. -/
theorem toFiniteLocallyConstantSheafCompStalkIso_inv_app_smul (X : FiniteEtaleScheme S)
    (σ : EtaleFundamentalGroup x) (p : (fiber x).obj X) :
    (toFiniteLocallyConstantSheafCompStalkIso x).inv.app X (σ • p) =
      HSMul.hSMul
        (β := (finiteLocallyConstantStalk x).obj ((toFiniteLocallyConstantSheaf S).obj X)) σ
        ((toFiniteLocallyConstantSheafCompStalkIso x).inv.app X p) :=
  (stalkPathIso_hom_app_toFiniteLocallyConstantSheaf σ.asIso X p).symm

/-- The stalk of a finite locally constant sheaf is, equivariantly, the geometric fibre of the
finite étale scheme representing it. -/
private theorem exists_equiv_fiber (F : FiniteLocallyConstantSheaf S) :
    ∃ (X : FiniteEtaleScheme S) (e : (toFiniteLocallyConstantSheaf S).obj X ≅ F)
      (ε : (fiber x).obj X ≃ (finiteLocallyConstantStalk x).obj F),
      (∀ p, ε p = (finiteLocallyConstantStalk x).map e.hom
        ((toFiniteLocallyConstantSheafCompStalkIso x).inv.app X p)) ∧
      ∀ (σ : EtaleFundamentalGroup x) p, ε (σ • p) = σ • ε p := by
  let e := (toFiniteLocallyConstantSheaf S).objObjPreimageIso F
  refine ⟨_, e, (((toFiniteLocallyConstantSheafCompStalkIso x).symm.app _) ≪≫
    (finiteLocallyConstantStalk x).mapIso e).toEquiv, fun _ ↦ rfl, fun σ p ↦ ?_⟩
  exact (congrArg ((finiteLocallyConstantStalk x).map e.hom)
    (toFiniteLocallyConstantSheafCompStalkIso_inv_app_smul _ σ p)).trans
      (finiteLocallyConstantStalk_map_smul e.hom σ _)

/-- The stabilizers of the monodromy action on the stalk of a finite locally constant sheaf are
open. -/
theorem isOpen_stabilizer_finiteLocallyConstantStalk (F : FiniteLocallyConstantSheaf S)
    (a : (finiteLocallyConstantStalk x).obj F) :
    IsOpen (MulAction.stabilizer (EtaleFundamentalGroup x) a :
      Set (EtaleFundamentalGroup x)) := by
  obtain ⟨X, p, s, rfl⟩ := exists_germ_eq x F a
  have h : IsOpen (MulAction.stabilizer (EtaleFundamentalGroup x) p :
      Set (EtaleFundamentalGroup x)) := stabilizer_isOpen _ _
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_) h
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  exact (smul_germ σ F p s).trans (by rw [hσ])

/-- The stalks of a finite locally constant sheaf of sets are finite. -/
instance finite_finiteLocallyConstantStalk (F : FiniteLocallyConstantSheaf S) :
    Finite ((finiteLocallyConstantStalk x).obj F) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := F.property.exists_sheafFiber_iso (Scheme.pointSmallEtale x)
  have : Finite M := hM
  exact Finite.of_equiv _ e.toEquiv.symm

section Connected

variable [ConnectedSpace S]

variable (x) in
/-- **The stalk at one point is faithful.** Over a connected scheme, a morphism of finite locally
constant sheaves of sets is determined by its map of stalks at one geometric point. -/
instance faithful_finiteLocallyConstantStalk :
    (finiteLocallyConstantStalk (S := S) x).Faithful := by
  have : (toFiniteLocallyConstantSheaf S ⋙ finiteLocallyConstantStalk x).Faithful :=
    Functor.Faithful.of_iso (toFiniteLocallyConstantSheafCompStalkIso x).symm
  exact Functor.Faithful.of_iso (F := (finiteLocallyConstantSheafEquivalence S).inverse ⋙
      toFiniteLocallyConstantSheaf S ⋙ finiteLocallyConstantStalk x)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (finiteLocallyConstantSheafEquivalence S).counitIso
      (finiteLocallyConstantStalk x) ≪≫ Functor.leftUnitor _)

/-- **Equivariant maps of stalks come from morphisms of sheaves.** Over a connected scheme, a map
of stalks at `x` of finite locally constant sheaves of sets which commutes with the monodromy
actions is induced by a morphism of sheaves. -/
theorem exists_finiteLocallyConstantStalk_map_eq {F G : FiniteLocallyConstantSheaf S}
    (f : (finiteLocallyConstantStalk x).obj F → (finiteLocallyConstantStalk x).obj G)
    (hf : ∀ (σ : EtaleFundamentalGroup x) a, f (σ • a) = σ • f a) :
    ∃ φ : F ⟶ G, ∀ a, (finiteLocallyConstantStalk x).map φ a = f a := by
  obtain ⟨X, e, ε, hε, hεσ⟩ := exists_equiv_fiber (x := x) F
  obtain ⟨Y, e', ε', hε', hεσ'⟩ := exists_equiv_fiber (x := x) G
  have key (σ : EtaleFundamentalGroup x) (p : (fiber x).obj X) :
      ε'.symm (f (ε (σ • p))) = σ • ε'.symm (f (ε p)) := by
    rw [hεσ, hf, Equiv.symm_apply_eq, hεσ', Equiv.apply_symm_apply]
  -- The equivariant map of geometric fibres, as a morphism of finite continuous `π₁`-sets.
  let g : (monodromyEquivalence x).functor.obj X ⟶ (monodromyEquivalence x).functor.obj Y :=
    ObjectProperty.homMk ⟨FintypeCat.homMk fun p ↦ ε'.symm (f (ε p)), fun σ ↦ by
      ext p
      exact key σ p⟩
  let h : X ⟶ Y := (monodromyEquivalence x).functor.preimage g
  have hg (p : (fiber x).obj X) : (fiber x).map h p = ε'.symm (f (ε p)) := by
    rw [← monodromyEquivalence_functor_map_hom_hom, (monodromyEquivalence x).functor.map_preimage g]
    exact FintypeCat.homMk_apply _ p
  refine ⟨e.inv ≫ (toFiniteLocallyConstantSheaf S).map h ≫ e'.hom, fun a ↦ ?_⟩
  obtain ⟨p, rfl⟩ := ε.surjective a
  have h₁ : (finiteLocallyConstantStalk x).map e.inv (ε p) =
      (toFiniteLocallyConstantSheafCompStalkIso x).inv.app X p := by
    rw [hε]
    exact ConcreteCategory.congr_hom ((finiteLocallyConstantStalk x).mapIso e).hom_inv_id _
  have h₂ := ConcreteCategory.congr_hom
    ((toFiniteLocallyConstantSheafCompStalkIso x).inv.naturality h) p
  rw [Functor.map_comp, Functor.map_comp]
  refine (congrArg (fun q ↦ (finiteLocallyConstantStalk x).map e'.hom
    ((finiteLocallyConstantStalk x).map ((toFiniteLocallyConstantSheaf S).map h) q)) h₁).trans ?_
  refine (congrArg ((finiteLocallyConstantStalk x).map e'.hom) h₂.symm).trans ?_
  refine (hε' ((fiber x).map h p)).symm.trans ?_
  rw [hg, Equiv.apply_symm_apply]

/-- **Every finite continuous `π₁`-set is a stalk.** Over a connected scheme, a finite set with an
action of the étale fundamental group with open stabilizers is, equivariantly, the stalk at `x` of
a finite locally constant sheaf of sets. -/
theorem exists_equiv_finiteLocallyConstantStalk (M : Type u) [Finite M]
    [MulAction (EtaleFundamentalGroup x) M]
    (hM : ∀ m : M, IsOpen (MulAction.stabilizer (EtaleFundamentalGroup x) m :
      Set (EtaleFundamentalGroup x))) :
    ∃ (F : FiniteLocallyConstantSheaf S) (e : (finiteLocallyConstantStalk x).obj F ≃ M),
      ∀ (σ : EtaleFundamentalGroup x) a, e (σ • a) = σ • e a := by
  have : Fintype M := Fintype.ofFinite M
  -- `M` as a finite continuous `π₁`-set, and the finite étale scheme corresponding to it.
  let V₀ : Action FintypeCat.{u} (EtaleFundamentalGroup x) :=
    Action.FintypeCat.ofMulAction _ (FintypeCat.of M)
  have hV₀ : Action.isContinuous FintypeCat (EtaleFundamentalGroup x) V₀ :=
    -- `FintypeCatDiscrete` gives the underlying space of a finite set the discrete topology.
    have : DiscreteTopology ((forget₂ (Action FintypeCat.{u} (EtaleFundamentalGroup x))
      TopCat).obj V₀) := inferInstanceAs (DiscreteTopology V₀.V)
    (continuousSMul_iff_stabilizer_isOpen).2 hM
  let V : ContAction FintypeCat.{u} (EtaleFundamentalGroup x) := ⟨V₀, hV₀⟩
  let X := (monodromyEquivalence x).inverse.obj V
  let c : (monodromyEquivalence x).functor.obj X ≅ V := (monodromyEquivalence x).counitIso.app V
  -- The counit identifies the geometric fibre of `X` with `M`, equivariantly.
  let ε : (fiber x).obj X ≃ M :=
    FintypeCat.equivEquivIso.symm (((Action.isContinuous _ _).ι ⋙ Action.forget _ _).mapIso c)
  have hε (σ : EtaleFundamentalGroup x) (p : (fiber x).obj X) : ε (σ • p) = σ • ε p :=
    ConcreteCategory.congr_hom (c.hom.hom.comm σ) p
  let δ : (fiber x).obj X ≃
      (finiteLocallyConstantStalk x).obj ((toFiniteLocallyConstantSheaf S).obj X) :=
    ((toFiniteLocallyConstantSheafCompStalkIso x).app X).toEquiv.symm
  have hδ (σ : EtaleFundamentalGroup x) (p : (fiber x).obj X) : δ (σ • p) = σ • δ p :=
    toFiniteLocallyConstantSheafCompStalkIso_inv_app_smul X σ p
  refine ⟨(toFiniteLocallyConstantSheaf S).obj X, δ.symm.trans ε, fun σ a ↦ ?_⟩
  obtain ⟨p, rfl⟩ := δ.surjective a
  simp only [Equiv.trans_apply, ← hδ, Equiv.symm_apply_apply, hε]

end Connected

end TauCeti.FiniteEtaleScheme
