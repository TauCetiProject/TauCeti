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

Base change is a case of pullback along a morphism `Φ : S' × X' ⟶ S × X` that commutes with the
partial Frobenius maps (`TauCeti.AlgebraicGeometry.GlobalShtuka.pullback`). The other case of
interest is `Φ = id_S × i` for a morphism `i : X' ⟶ X`, for instance the inclusion of a finite
subscheme of `X` which the legs avoid; see `TauCeti/AlgebraicGeometry/Shtuka/Global/Level.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.pullback`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.pullbackIsoRestrictOfEq`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.pullbackCompIsoOfEq`: pullback of global shtukas along a
  morphism that commutes with the partial Frobenius maps, along the identity and along a composite;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.ofBundlePullback`: the pullback of the constant shtuka of
  a bundle is the constant shtuka of the pulled-back bundle;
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
open FiniteLocallyFreeSheaf (frobeniusBaseChangeIso frobeniusBaseChangeIso_def
  frobeniusBaseChangeIso_id_hom_app_comp_map FixedRank pullbackCompIsoOfCommSq pullbackIsoIdOfEq)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X X' X'' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of k)}
  {f'' : X'' ⟶ Spec (.of k)} {S S' S'' : Over (Spec (.of k))}
  {I I' I'' : Type*} [Fintype I] [Fintype I'] [Fintype I''] {m : ℕ}
  {ha : Nat.card k = p ^ a} {n : ℕ}
  {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {c' : I' → Fin m} {c'' : I'' → Fin m}

section Pullback

variable {x' : I' → (S' ⟶ Over.mk f')} {x'' : I'' → (S'' ⟶ Over.mk f'')}

/-- **Pullback of global shtukas.** Let `Φ : S' × X' ⟶ S × X` be a morphism that commutes with the
partial Frobenius maps `Frob_{S'} × id_{X'}` and `Frob_S × id_X`, for instance the product of a
morphism of the bases and a morphism of the curves. Pulling back the bundles, the modifications and
the Frobenius isomorphism along `Φ` takes global shtukas on `X` over `S` to global shtukas on `X'`
over `S'`. The legs `x'` of the result are any legs such that `Φ` maps `legsCompl c' x' j` into
`legsCompl c x j`. -/
@[expose]
protected def pullback (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
    (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
      Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
    (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j) :
    GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x' :=
  lift (forget ha c n x ⋙ ModificationChain.pullback Φ h)
    (NatIso.ofComponents (fun E ↦ (pullbackCompIsoOfCommSq ⟨hΦ⟩).app (E.chain.bundle 0).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback Φ).mapIso E.frobeniusIso)
      fun g ↦ (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_comp_map_naturality ⟨hΦ⟩
        (frobeniusIso_hom_app_last g)).symm)

variable (Φ : Limits.pullback S'.hom f' ⟶ Limits.pullback S.hom f)
  (hΦ : partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha ≫ Φ =
    Φ ≫ partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)
  (h : ∀ j, legsCompl c' x' j ≤ Φ ⁻¹ᵁ legsCompl c x j)

@[simp] theorem pullback_obj_chain (E : GlobalShtuka ha c n x) :
    ((GlobalShtuka.pullback Φ hΦ h).obj E).chain =
      (ModificationChain.pullback Φ h).obj E.chain := (rfl)

@[simp] theorem pullback_obj_frobeniusIso (E : GlobalShtuka ha c n x) :
    ((GlobalShtuka.pullback Φ hΦ h).obj E).frobeniusIso =
      (pullbackCompIsoOfCommSq ⟨hΦ⟩).app (E.chain.bundle 0).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback Φ).mapIso E.frobeniusIso :=
  lift_obj_frobeniusIso _ _ E

@[simp] theorem pullback_map_hom_hom {E F : GlobalShtuka ha c n x} (g : E ⟶ F) :
    ((GlobalShtuka.pullback Φ hΦ h).map g).hom.hom =
      (ModificationChain.pullback Φ h).map g.hom.hom := (rfl)

/-! ### Constant shtukas -/

/-- **The pullback of a constant shtuka is the constant shtuka of the pulled-back bundle**, for
`Φ : S' × X' ⟶ S × X` lying over `g : X' ⟶ X`. -/
def ofBundlePullback {g : X' ⟶ X}
    (sq : CommSq Φ (pullback.snd S'.hom f') (pullback.snd S.hom f) g) :
    ofBundle ha c n x ⋙ GlobalShtuka.pullback Φ hΦ h ≅
      FixedRank.pullback g ⋙ ofBundle ha c' n x' :=
  natIsoMk (ModificationChain.constPullbackOfCommSq Φ h sq) fun V ↦ by
    have hc := ModificationChain.constPullbackOfCommSq_hom_app_app Φ h sq V
    have hF := congrArg Iso.hom (pullback_obj_frobeniusIso Φ hΦ h ((ofBundle ha c n x).obj V))
    rw [ofBundle_obj_frobeniusIso] at hF
    have hF' := congrArg Iso.hom (ofBundle_obj_frobeniusIso (ha := ha) (c := c') (x := x')
      ((FixedRank.pullback g).obj V))
    have e := FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_of_comp_eq
      (partialFrobenius_fst (IsPullback.of_hasPullback S'.hom f').flip ha)
      (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha) ⟨hΦ.symm⟩ sq sq V.obj
    have h₀ := FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_inv_app_eq_flip ⟨hΦ.symm⟩
      ((FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj V.obj)
    -- The bundles of a constant shtuka and of its pullback are the pullbacks of `V`, by definition.
    refine (congrArg₂ (· ≫ ·) hF (hc _)).trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) (congrArg _ (hc 0)) hF').symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
      ((congrArg (· ≫ _) h₀.symm).trans (Iso.inv_hom_id_app_assoc _ _ _)))

/-! On bundles, `ofBundlePullback` is the comparison of pullbacks around the square. -/

@[simp] theorem ofBundlePullback_hom_app_hom_hom_app {g : X' ⟶ X}
    (sq : CommSq Φ (pullback.snd S'.hom f') (pullback.snd S.hom f) g) (V : FixedRank X n)
    (j : Fin (m + 1)) :
    ((ofBundlePullback (ha := ha) Φ hΦ h sq).hom.app V).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).hom.app V.obj :=
  (congrArg (ModificationChain.Hom.app · j) (natIsoMk_hom_app_hom_hom _ _ V)).trans
    (ModificationChain.constPullbackOfCommSq_hom_app_app Φ h sq V j)

@[simp] theorem ofBundlePullback_inv_app_hom_hom_app {g : X' ⟶ X}
    (sq : CommSq Φ (pullback.snd S'.hom f') (pullback.snd S.hom f) g) (V : FixedRank X n)
    (j : Fin (m + 1)) :
    ((ofBundlePullback (ha := ha) Φ hΦ h sq).inv.app V).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).inv.app V.obj :=
  (congrArg (ModificationChain.Hom.app · j) (natIsoMk_inv_app_hom_hom _ _ V)).trans
    (ModificationChain.constPullbackOfCommSq_inv_app_app Φ h sq V j)

/-! ### Identities and composites -/

/-- Pullback along a morphism equal to the identity is a change of legs. -/
def pullbackIsoRestrictOfEq {y : I' → (S ⟶ Over.mk f)}
    {Φ : Limits.pullback S.hom f ⟶ Limits.pullback S.hom f} (hΦ : Φ = 𝟙 _)
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) :
    GlobalShtuka.pullback (ha := ha) (n := n) Φ (by rw [hΦ, Category.comp_id, Category.id_comp])
        (fun j ↦ (h j).trans_eq (by rw [hΦ, Scheme.Hom.id_preimage])) ≅ restrict h :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.pullbackIsoRestrictOfEq hΦ h)) fun E ↦ by
    simp only [pullback_obj_frobeniusIso, restrict_obj_frobeniusIso, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, ModificationChain.pullbackIsoRestrictOfEq_hom_app_app]
    obtain rfl := hΦ.trans (baseChangeMap_id f S).symm
    have h₀ := frobeniusBaseChangeIso_id_hom_app_comp_map (f := f) E.frobeniusIso.hom
    rw [frobeniusBaseChangeIso_def] at h₀
    -- The bundles of a pulled-back chain are the pulled-back bundles, by definition.
    exact h₀

/-! The components of `pullbackIsoRestrictOfEq` are those of
`ModificationChain.pullbackIsoRestrictOfEq`. -/

@[simp] theorem pullbackIsoRestrictOfEq_hom_app_hom_hom {y : I' → (S ⟶ Over.mk f)}
    {Φ : Limits.pullback S.hom f ⟶ Limits.pullback S.hom f} (hΦ : Φ = 𝟙 _)
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) (E : GlobalShtuka ha c n x) :
    ((pullbackIsoRestrictOfEq hΦ h).hom.app E).hom.hom =
      (ModificationChain.pullbackIsoRestrictOfEq hΦ h).hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem pullbackIsoRestrictOfEq_inv_app_hom_hom {y : I' → (S ⟶ Over.mk f)}
    {Φ : Limits.pullback S.hom f ⟶ Limits.pullback S.hom f} (hΦ : Φ = 𝟙 _)
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) (E : GlobalShtuka ha c n x) :
    ((pullbackIsoRestrictOfEq hΦ h).inv.app E).hom.hom =
      (ModificationChain.pullbackIsoRestrictOfEq hΦ h).inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

variable {Φ hΦ} {Ψ : Limits.pullback S''.hom f'' ⟶ Limits.pullback S'.hom f'}
  {hΨ : partialFrobenius (IsPullback.of_hasPullback S''.hom f'').flip ha ≫ Ψ =
    Ψ ≫ partialFrobenius (IsPullback.of_hasPullback S'.hom f').flip ha}
  {Θ : Limits.pullback S''.hom f'' ⟶ Limits.pullback S.hom f}

/-- Pullback along `Φ` and then along `Ψ` is pullback along a morphism equal to `Ψ ≫ Φ`. -/
def pullbackCompIsoOfEq (hΘ : Ψ ≫ Φ = Θ) (h' : ∀ j, legsCompl c'' x'' j ≤ Ψ ⁻¹ᵁ legsCompl c' x' j) :
    GlobalShtuka.pullback (n := n) Φ hΦ h ⋙ GlobalShtuka.pullback Ψ hΨ h' ≅
      GlobalShtuka.pullback Θ (by rw [← hΘ, reassoc_of% hΨ, hΦ, Category.assoc])
        fun j ↦ ((h' j).trans (Ψ.preimage_mono (h j))).trans_eq
          (by rw [← hΘ, Scheme.Hom.comp_preimage]) :=
  natIsoMk (Functor.isoWhiskerLeft (forget ha c n x)
    (ModificationChain.pullbackCompIsoOfEq hΘ h h')) fun E ↦ by
    simp only [Functor.comp_obj, pullback_obj_frobeniusIso, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, ModificationChain.pullbackCompIsoOfEq_hom_app_app]
    -- The bundles of a pulled-back chain are the pulled-back bundles, by definition.
    exact FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_hom_app_comp_map_of_comp_eq hΘ hΘ
      ⟨hΨ⟩ ⟨hΦ⟩ _ E.frobeniusIso.hom

/-! The components of `pullbackCompIsoOfEq` are those of
`ModificationChain.pullbackCompIsoOfEq`. -/

@[simp] theorem pullbackCompIsoOfEq_hom_app_hom_hom (hΘ : Ψ ≫ Φ = Θ)
    (h' : ∀ j, legsCompl c'' x'' j ≤ Ψ ⁻¹ᵁ legsCompl c' x' j) (E : GlobalShtuka ha c n x) :
    ((pullbackCompIsoOfEq (hΦ := hΦ) (hΨ := hΨ) h hΘ h').hom.app E).hom.hom =
      (ModificationChain.pullbackCompIsoOfEq hΘ h h').hom.app E.chain :=
  natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem pullbackCompIsoOfEq_inv_app_hom_hom (hΘ : Ψ ≫ Φ = Θ)
    (h' : ∀ j, legsCompl c'' x'' j ≤ Ψ ⁻¹ᵁ legsCompl c' x' j) (E : GlobalShtuka ha c n x) :
    ((pullbackCompIsoOfEq (hΦ := hΦ) (hΨ := hΨ) h hΘ h').inv.app E).hom.hom =
      (ModificationChain.pullbackCompIsoOfEq hΘ h h').inv.app E.chain :=
  natIsoMk_inv_app_hom_hom _ _ E

-- The next two lemmas are not tagged `simp`, since `simp` proves them from the two lemmas above.
/-- On the `j`-th bundle `pullbackCompIsoOfEq` is the comparison of the pullbacks of vector
bundles. -/
theorem pullbackCompIsoOfEq_hom_app_hom_hom_app (hΘ : Ψ ≫ Φ = Θ)
    (h' : ∀ j, legsCompl c'' x'' j ≤ Ψ ⁻¹ᵁ legsCompl c' x' j) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((pullbackCompIsoOfEq (hΦ := hΦ) (hΨ := hΨ) h hΘ h').hom.app E).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hΘ).hom.app (E.chain.bundle j).obj := by
  rw [pullbackCompIsoOfEq_hom_app_hom_hom, ModificationChain.pullbackCompIsoOfEq_hom_app_app]

/-- On the `j`-th bundle the inverse of `pullbackCompIsoOfEq` is the inverse of the comparison of
the pullbacks of vector bundles. -/
theorem pullbackCompIsoOfEq_inv_app_hom_hom_app (hΘ : Ψ ≫ Φ = Θ)
    (h' : ∀ j, legsCompl c'' x'' j ≤ Ψ ⁻¹ᵁ legsCompl c' x' j) (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((pullbackCompIsoOfEq (hΦ := hΦ) (hΨ := hΨ) h hΘ h').inv.app E).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hΘ).inv.app (E.chain.bundle j).obj := by
  rw [pullbackCompIsoOfEq_inv_app_hom_hom, ModificationChain.pullbackCompIsoOfEq_inv_app_app]

end Pullback

variable {x' : I' → (S' ⟶ Over.mk f)} {x'' : I'' → (S'' ⟶ Over.mk f)}

/-- **Base change of global shtukas** along `φ : S' ⟶ S`: pull the bundles, the modifications and
the Frobenius isomorphism back along `φ × id_X`. The legs `x'` of the result are any legs such that
`φ × id_X` maps `legsCompl c' x' j` into `legsCompl c x j`. If `X` is separated, the legs
`x'_i = φ ≫ x_i` with the same partition have this property, by `legsCompl_eq_preimage_of_comp_eq`.
-/
@[expose]
def baseChange (φ : S' ⟶ S)
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j) :
    GlobalShtuka ha c n x ⥤ GlobalShtuka ha c' n x' :=
  GlobalShtuka.pullback (baseChangeMap f φ) (partialFrobenius_comp_baseChangeMap ha φ) h

section

variable (φ : S' ⟶ S) (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)

@[simp] theorem baseChange_obj_chain (E : GlobalShtuka ha c n x) :
    ((baseChange φ h).obj E).chain =
      (ModificationChain.pullback (baseChangeMap f φ) h).obj E.chain := (rfl)

@[simp] theorem baseChange_obj_frobeniusIso (E : GlobalShtuka ha c n x) :
    ((baseChange φ h).obj E).frobeniusIso =
      (frobeniusBaseChangeIso f ha φ).app (E.chain.bundle 0).obj ≪≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso E.frobeniusIso := by
  rw [frobeniusBaseChangeIso_def]
  exact pullback_obj_frobeniusIso _ _ h E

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
  pullbackIsoRestrictOfEq (baseChangeMap_id f S) h

/-- The comparison `baseChangeId` is `pullbackIsoRestrictOfEq` for `id_S × id_X = id`. -/
theorem baseChangeId_def {y : I' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) :
    baseChangeId (ha := ha) (n := n) h = pullbackIsoRestrictOfEq (baseChangeMap_id f S) h :=
  (rfl)

/-! The components of `baseChangeId` are those of `pullbackIsoIdOfEq` for `id_S × id_X = id`. -/

@[simp] theorem baseChangeId_hom_app_hom_hom {y : I' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) (E : GlobalShtuka ha c n x) :
    ((baseChangeId h).hom.app E).hom.hom =
      (ModificationChain.pullbackIsoRestrictOfEq (baseChangeMap_id f S) h).hom.app E.chain :=
  pullbackIsoRestrictOfEq_hom_app_hom_hom (baseChangeMap_id f S) h E

@[simp] theorem baseChangeId_inv_app_hom_hom {y : I' → (S ⟶ Over.mk f)}
    (h : ∀ j, legsCompl c' y j ≤ legsCompl c x j) (E : GlobalShtuka ha c n x) :
    ((baseChangeId h).inv.app E).hom.hom =
      (ModificationChain.pullbackIsoRestrictOfEq (baseChangeMap_id f S) h).inv.app E.chain :=
  pullbackIsoRestrictOfEq_inv_app_hom_hom (baseChangeMap_id f S) h E

/-- Base change along `φ` and then along `ψ` is base change along `ψ ≫ φ`. -/
def baseChangeComp (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
    (h' : ∀ j, legsCompl c'' x'' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c' x' j) :
    baseChange (ha := ha) (n := n) φ h ⋙ baseChange ψ h' ≅ baseChange (ψ ≫ φ) fun j ↦
      ((h' j).trans ((baseChangeMap f ψ).preimage_mono (h j))).trans
        (by rw [baseChangeMap_comp]; rfl) :=
  pullbackCompIsoOfEq h (baseChangeMap_comp f ψ φ).symm h'

section

/-! The components of `baseChangeComp` are those of `pullbackCompIsoOfEq` for the triangle
`(ψ × id_X) ≫ (φ × id_X) = (ψ ≫ φ) × id_X`. -/

variable (ψ : S'' ⟶ S') (φ : S' ⟶ S)
  (h : ∀ j, legsCompl c' x' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (h' : ∀ j, legsCompl c'' x'' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c' x' j)

/-- The comparison `baseChangeComp` is `pullbackCompIsoOfEq` for this triangle. -/
theorem baseChangeComp_def :
    baseChangeComp (ha := ha) (n := n) ψ φ h h' =
      pullbackCompIsoOfEq h (baseChangeMap_comp f ψ φ).symm h' :=
  (rfl)

@[simp] theorem baseChangeComp_hom_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((baseChangeComp ψ φ h h').hom.app E).hom.hom =
      (ModificationChain.pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm h h').hom.app
        E.chain :=
  pullbackCompIsoOfEq_hom_app_hom_hom h (baseChangeMap_comp f ψ φ).symm h' E

@[simp] theorem baseChangeComp_inv_app_hom_hom (E : GlobalShtuka ha c n x) :
    ((baseChangeComp ψ φ h h').inv.app E).hom.hom =
      (ModificationChain.pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm h h').inv.app
        E.chain :=
  pullbackCompIsoOfEq_inv_app_hom_hom h (baseChangeMap_comp f ψ φ).symm h' E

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
