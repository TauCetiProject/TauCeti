/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Basic
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Base change of global shtukas

Let `φ : S' ⟶ S` be a morphism of schemes over the finite field `k`. Pulling back along `φ × id_X`
takes a global shtuka over `S` with legs `x_i` to one over `S'` with legs `φ ≫ x_i`
(`TauCeti.AlgebraicGeometry.GlobalShtuka.baseChange`), because the `q`-power Frobenius commutes with
`φ`. For separated `X` the modifications of the pullback are defined away from the graphs of the
legs `φ ≫ x_i` by `TauCeti.AlgebraicGeometry.legsCompl_eq_preimage_of_comp_eq`. We allow any legs
over `S'` away from which the pulled-back modifications are defined, so that base change can be
composed with a change of legs.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.baseChange`: base change of global shtukas, as a functor;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.baseChangeId`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.baseChangeComp`: base change along the identity and along
  a composite;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.baseChangeRestrict`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.restrictBaseChange`: base change commutes with changing
  the legs, in particular with repeating them.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1.
-/

public section

open CategoryTheory Limits

universe w w' u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (frobeniusBaseChangeIso frobeniusBaseChangeIso_id_hom_app_comp_map
  frobeniusBaseChangeIso_comp_hom_app_comp_map pullbackCompIsoOfEq pullbackIsoIdOfEq)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' S'' : Over (Spec (.of k))}
  {I I' I'' : Type*} [Fintype I] [Fintype I'] [Fintype I''] {m : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {c' : I' → Fin m} {x' : I' → (S' ⟶ Over.mk f)}
  {c'' : I'' → Fin m} {x'' : I'' → (S'' ⟶ Over.mk f)}

/-- **Base change of global shtukas** along `φ : S' ⟶ S`: pull the bundles, the modifications and
the Frobenius isomorphism back along `φ × id_X`. The legs `x'` of the result are any legs such that
`φ × id_X` maps `legsCompl c' x' j` into `legsCompl c x j`. If `X` is separated, the legs
`x'_i = φ ≫ x_i` with the same partition have this property, by `legsCompl_eq_preimage_of_comp_eq`.
-/
@[expose]
def baseChange (φ : S' ⟶ S)
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j) :
    GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x' :=
  lift (forget ha c n x ⋙ ModificationChain.pullback (baseChangeMap f φ) h)
    (NatIso.ofComponents (fun E ↦ (frobeniusBaseChangeIso f ha φ).app (E.chain.bundle 0).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso E.frobeniusIso)
      fun g ↦ (FiniteLocallyFreeSheaf.frobeniusBaseChangeIso_hom_app_comp_map_naturality φ
        (frobeniusIso_hom_app_last g)).symm)

section

variable (φ : S' ⟶ S) (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)

@[simp] theorem baseChange_obj_chain (E : GlobalShtuka ha c n x) :
    ((baseChange φ h).obj E).chain =
      (ModificationChain.pullback (baseChangeMap f φ) h).obj E.chain := (rfl)

@[simp] theorem baseChange_obj_frobeniusIso (E : GlobalShtuka ha c n x) :
    ((baseChange φ h).obj E).frobeniusIso =
      (frobeniusBaseChangeIso f ha φ).app (E.chain.bundle 0).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso E.frobeniusIso :=
  lift_obj_frobeniusIso _ _ E

/-- The transported Frobenius isomorphism of a base change is the base change of the transported
Frobenius isomorphism. This is `baseChange_obj_frobeniusIso` for indices equal to `0` and `m`. -/
@[simp] theorem baseChange_obj_frobeniusIsoOfEq {i₀ i₁ : Fin (m + 1)} (h₀ : i₀ = 0)
    (h₁ : i₁ = Fin.last m) (E : GlobalShtuka ha c n x) :
    ((baseChange φ h).obj E).frobeniusIsoOfEq h₀ h₁ =
      (frobeniusBaseChangeIso f ha φ).app (E.chain.bundle i₀).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso
          (E.frobeniusIsoOfEq h₀ h₁) := by
  subst h₀ h₁
  rw [frobeniusIsoOfEq_rfl, frobeniusIsoOfEq_rfl, baseChange_obj_frobeniusIso]

@[simp] theorem baseChange_map_hom_hom {E F : GlobalShtuka ha c n x} (g : E ⟶ F) :
    ((baseChange φ h).map g).hom.hom =
      (ModificationChain.pullback (baseChangeMap f φ) h).map g.hom.hom := (rfl)

end

/-- Base change along the identity of `S` is a change of legs. -/
def baseChangeId {y : I' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) :
    baseChange (ha := ha) (n := n) (𝟙 S) (fun j ↦ (h j).trans (by rw [baseChangeMap_id]; rfl)) ≅
      restrict h :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.pullbackIsoRestrictOfEq (baseChangeMap_id f S) h)) fun E ↦ by
    simp only [baseChange_obj_frobeniusIso, restrict_obj_frobeniusIso, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, ModificationChain.pullbackIsoRestrictOfEq_hom_app_app]
    exact frobeniusBaseChangeIso_id_hom_app_comp_map E.frobeniusIso.hom

/-! The components of `baseChangeId` are those of `pullbackIsoIdOfEq` for `id_S × id_X = id`. -/

@[simp] theorem baseChangeId_hom_app_hom_hom {y : I' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) (E : GlobalShtuka ha c n x) :
    ((baseChangeId h).hom.app E).hom.hom =
      (ModificationChain.pullbackIsoRestrictOfEq (baseChangeMap_id f S) h).hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem baseChangeId_inv_app_hom_hom {y : I' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) (E : GlobalShtuka ha c n x) :
    ((baseChangeId h).inv.app E).hom.hom =
      (ModificationChain.pullbackIsoRestrictOfEq (baseChangeMap_id f S) h).inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

/-- Base change along `φ` and then along `ψ` is base change along `ψ ≫ φ`. -/
def baseChangeComp (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (h' : ∀ j, legsCompl c'' x'' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c' x' j) :
    baseChange (ha := ha) (n := n) φ h ⋙ baseChange ψ h' ≅ baseChange (ψ ≫ φ) fun j ↦
      ((h' j).trans ((baseChangeMap f ψ).preimage_mono (h j))).trans
        (by rw [baseChangeMap_comp]; rfl) :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm h h')) fun E ↦ by
    simp only [Functor.comp_obj, baseChange_obj_frobeniusIso, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, ModificationChain.pullbackCompIsoOfEq_hom_app_app]
    exact frobeniusBaseChangeIso_comp_hom_app_comp_map ψ φ E.frobeniusIso.hom

section

/-! The components of `baseChangeComp` are those of `pullbackCompIsoOfEq` for the triangle
`(ψ × id_X) ≫ (φ × id_X) = (ψ ≫ φ) × id_X`. -/

variable (ψ : S'' ⟶ S') (φ : S' ⟶ S)
  (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (h' : ∀ j, legsCompl c'' x'' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c' x' j)

@[simp] theorem baseChangeComp_hom_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((baseChangeComp ψ φ h h').hom.app E).hom.hom =
      (ModificationChain.pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm h h').hom.app
        E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem baseChangeComp_inv_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((baseChangeComp ψ φ h h').inv.app E).hom.hom =
      (ModificationChain.pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm h h').inv.app
        E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

end

section Restrict

variable (φ : S' ⟶ S)

/-- Changing the legs of a base-changed shtuka is base change to the new legs. -/
def baseChangeRestrict {y' : I'' → (S' ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (h' : ∀ j, legsCompl c'' y' j ≤ legsCompl c' x' j) :
    baseChange (ha := ha) (n := n) φ h ⋙ restrict h' ≅
      baseChange φ fun j ↦ (h' j).trans (h j) :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.pullbackRestrict (baseChangeMap f φ) h h')) fun E ↦ by
    simp only [Functor.comp_obj, restrict_obj_frobeniusIso, baseChange_obj_frobeniusIso]
    exact Functor.comp_eq_map_comp_of_eq_id _ _
      (ModificationChain.pullbackRestrict_hom_app_app _ h h' _ _)
      (ModificationChain.pullbackRestrict_hom_app_app _ h h' _ _)

@[simp] theorem baseChangeRestrict_hom_app_hom_hom {y' : I'' → (S' ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (h' : ∀ j, legsCompl c'' y' j ≤ legsCompl c' x' j) (E : GlobalShtuka ha c n x) :
    ((baseChangeRestrict φ h h').hom.app E).hom.hom =
      (ModificationChain.pullbackRestrict (baseChangeMap f φ) h h').hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem baseChangeRestrict_inv_app_hom_hom {y' : I'' → (S' ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (h' : ∀ j, legsCompl c'' y' j ≤ legsCompl c' x' j) (E : GlobalShtuka ha c n x) :
    ((baseChangeRestrict φ h h').inv.app E).hom.hom =
      (ModificationChain.pullbackRestrict (baseChangeMap f φ) h h').inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

/-- Base change of a shtuka after a change of its legs is base change of the original shtuka. -/
def restrictBaseChange {y : I'' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c'' y j ≤ legsCompl c x j)
    (h' : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c'' y j) :
    restrict (ha := ha) (n := n) h ⋙ baseChange φ h' ≅
      baseChange φ fun j ↦ (h' j).trans ((baseChangeMap f φ).preimage_mono (h j)) :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.restrictPullback (baseChangeMap f φ) h h')) fun E ↦ by
    simp only [Functor.comp_obj, restrict_obj_frobeniusIso, baseChange_obj_frobeniusIso]
    exact Functor.comp_eq_map_comp_of_eq_id _ _
      (ModificationChain.restrictPullback_hom_app_app _ h h' _ _)
      (ModificationChain.restrictPullback_hom_app_app _ h h' _ _)

@[simp] theorem restrictBaseChange_hom_app_hom_hom {y : I'' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c'' y j ≤ legsCompl c x j)
    (h' : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c'' y j)
    (E : GlobalShtuka ha c n x) :
    ((restrictBaseChange φ h h').hom.app E).hom.hom =
      (ModificationChain.restrictPullback (baseChangeMap f φ) h h').hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem restrictBaseChange_inv_app_hom_hom {y : I'' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c'' y j ≤ legsCompl c x j)
    (h' : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c'' y j)
    (E : GlobalShtuka ha c n x) :
    ((restrictBaseChange φ h h').inv.app E).hom.hom =
      (ModificationChain.restrictPullback (baseChangeMap f φ) h h').inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

end Restrict

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
