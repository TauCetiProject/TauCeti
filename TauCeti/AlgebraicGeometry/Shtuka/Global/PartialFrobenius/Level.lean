/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Level
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Iterate

/-!
# The partial Frobenius of global shtukas with level structure

Let `i : N ⟶ X` be a morphism over the finite field `k`, in the applications the inclusion of a
finite subscheme of a curve, and let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ` be a global shtuka over `S`
whose legs avoid `N`. A level structure along `N` is a family of trivializations `φ_j` of the
restrictions `E_j|_{S × N}`, compatible with the modifications and with the Frobenius. The partial
Frobenius of the shtuka is `E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ`, and `φ₁, …, φ_{m + 1}, φ₁^τ` is a level
structure on it. This file constructs it
(`TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.partialFrobenius`) and proves that it is a
bijection from the level structures of a shtuka to those of its partial Frobenius, which commutes
with the action of the automorphisms of the trivial shtuka on `N`. Over `Spec Ω` with connected
spectrum these form the group `GL_n(Γ(N, 𝒪_N))`, by
`TauCeti.AlgebraicGeometry.GlobalShtuka.levelGroupMulEquiv`. So the partial Frobenius is defined on
shtukas with level structure and is compatible with changing the level structure.

The reason is that the restriction to `N` has no legs. The partial Frobenius of a shtuka without
legs is isomorphic to the shtuka itself, by its modifications
(`TauCeti.AlgebraicGeometry.GlobalShtuka.isoPartialFrobeniusOfEqTop`). Therefore a shtuka and its
partial Frobenius have isomorphic restrictions to `N`
(`TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusRestrictLevel`).

Rotating each of the `m + 1` blocks of legs once is the total Frobenius, that is, base change along
`Frob_S`. We show that this identification carries the level structure obtained by `m + 1` partial
Frobenius maps to the base change of the given one
(`TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.iteratePartialFrobenius_eq_baseChange`).

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.legsAvoid_rotateLegs_iff`: the legs after the partial
  Frobenius avoid `N` if and only if the given legs do, and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.legsAvoid_iterate_rotateLegs_iff` for several steps;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusRestrictLevel`: the restriction to `N` of
  the partial Frobenius of a shtuka is the restriction of the shtuka;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.partialFrobenius`: the partial Frobenius of
  a level structure, with its trivializations `trivialization_partialFrobenius_castSucc_hom` and
  `trivialization_partialFrobenius_last_hom`, and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.partialFrobeniusEquiv`: it is a bijection;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.partialFrobenius_mapIso_trans`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.restrict_partialFrobenius`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.baseChange_partialFrobenius`: it is natural
  in the shtuka and commutes with restriction to a smaller level and with base change;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.partialFrobenius_smul`: it is equivariant;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.iteratePartialFrobenius`: the iterated
  partial Frobenius of a level structure, with the same compatibilities
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.iteratePartialFrobenius_mapIso_trans`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.iteratePartialFrobenius_smul` and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.restrict_iteratePartialFrobenius`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.iteratePartialFrobenius_eq_baseChange`:
  its comparison with the total Frobenius after `m + 1` steps, and
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.partialFrobenius_eq_baseChange_of_oneBlock`
  for a single block of legs.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1 and Section 3.
-/

public section

open CategoryTheory Limits

universe w u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank frobeniusTwist pullbackCompIsoOfCommSq pullbackFreeIso)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' : Over (Spec (.of k))}
  {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] {m n : ℕ}
  {ha : Nat.card k = p ^ a} {N N' : Over (Spec (.of k))} {i : N ⟶ Over.mk f}
  {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin (m + 1)} {x' : I' → (S ⟶ Over.mk f)}

section LegsAvoid

/-- If the legs of the partial Frobenius of a shtuka avoid `N`, so do the legs of the shtuka. -/
theorem IsPartialFrobeniusAdmissible.legsAvoid (h : IsPartialFrobeniusAdmissible ha c x c' x')
    (h' : LegsAvoid c' x' i) : LegsAvoid c x i := by
  rw [legsAvoid_iff] at h' ⊢
  refine Fin.cases ?_ fun j ↦ ?_
  · rw [← levelMap_preimage_partialFrobenius_preimage_eq_top_iff ha i]
    exact top_le_iff.mp ((h' (Fin.last m)).ge.trans ((levelMap S i).preimage_mono h.last_le))
  · exact top_le_iff.mp ((h' j.castSucc).ge.trans ((levelMap S i).preimage_mono (h.castSucc_le j)))

/-- The legs `rotateLegs` of the partial Frobenius avoid `N` if and only if the given legs do. -/
@[simp]
theorem legsAvoid_rotateLegs_iff (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f))) :
    LegsAvoid (rotateLegs ha l).1 (rotateLegs ha l).2 i ↔ LegsAvoid l.1 l.2 i := by
  rw [legsAvoid_iff, legsAvoid_iff, Fin.forall_fin_succ', Fin.forall_fin_succ, and_comm]
  simp only [legsCompl_rotateLegs_castSucc, legsCompl_rotateLegs_last,
    levelMap_preimage_partialFrobenius_preimage_eq_top_iff]

/-- The legs obtained by applying `rotateLegs` any number of times avoid `N` if and only if the
given legs do. -/
@[simp]
theorem legsAvoid_iterate_rotateLegs_iff (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f))) (r : ℕ) :
    LegsAvoid ((rotateLegs ha)^[r] l).1 ((rotateLegs ha)^[r] l).2 i ↔ LegsAvoid l.1 l.2 i := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', legsAvoid_rotateLegs_iff, ih]

end LegsAvoid

section RestrictLevel

variable (h : IsPartialFrobeniusAdmissible ha c x c' x') (hN' : LegsAvoid c' x' i)

/-- The restriction to `N` commutes with the partial Frobenius. This is `partialFrobeniusPullback`
for `Φ = id_S × i`, since `restrictLevel` is the pullback along `id_S × i` by definition. -/
private def partialFrobeniusCompRestrictLevel :
    partialFrobenius (n := n) h ⋙ restrictLevel i hN' ≅
      restrictLevel i (h.legsAvoid hN') ⋙ partialFrobenius
        (.of_eq_top (fun _ ↦ legsCompl_eq_top _ isEmptyElim) PEmpty.elim PEmpty.elim) :=
  partialFrobeniusPullback (levelMap S i) (partialFrobenius_comp_levelMap ha i) _ _ h _

/-- **The restriction to `N` of the partial Frobenius of a shtuka is the restriction of the
shtuka.** The restriction to `N` commutes with the partial Frobenius, and the partial Frobenius of
the restriction, which has no legs, is identified with the restriction by its modifications. -/
def partialFrobeniusRestrictLevel :
    partialFrobenius (n := n) h ⋙ restrictLevel i hN' ≅ restrictLevel i (h.legsAvoid hN') :=
  partialFrobeniusCompRestrictLevel h hN' ≪≫
    Functor.isoWhiskerLeft (restrictLevel i (h.legsAvoid hN'))
      (isoPartialFrobeniusOfEqTop fun _ ↦ legsCompl_eq_top _ isEmptyElim).symm ≪≫
    Functor.rightUnitor _

/-- On every bundle, `partialFrobeniusRestrictLevel` is the composite of the two isomorphisms from
which it is constructed. -/
private theorem partialFrobeniusRestrictLevel_hom_app_hom_hom_app (E : GlobalShtuka ha c n x)
    (j : Fin (m + 2)) :
    ((partialFrobeniusRestrictLevel h hN').hom.app E).hom.hom.app j =
      ((partialFrobeniusCompRestrictLevel h hN').hom.app E).hom.hom.app j ≫
        ((isoPartialFrobeniusOfEqTop fun _ ↦ legsCompl_eq_top _ isEmptyElim).inv.app
          ((restrictLevel i (h.legsAvoid hN')).obj E)).hom.hom.app j := by
  simp only [partialFrobeniusRestrictLevel, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Functor.rightUnitor_hom_app,
    Functor.id_obj, comp_hom_hom_app, ObjectProperty.FullSubcategory.id_hom, Inserter.id_hom,
    ModificationChain.id_app]
  -- The source of this identity is a value of the identity functor, so `rw` does not find it.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-! Below, the bundles and morphisms of the restriction of `E` to `N` are matched with the pullbacks
of those of `E` by unfolding `restrictLevel`. Rewriting is not possible, because the types of the
morphisms contain the bundles, so the equations are composed as terms. In the inverse forms, the
component of an isomorphism of shtukas on a bundle is by definition its image under the functor that
sends a shtuka to this bundle. -/

/-- On the bundle `E_{j + 1}` of the partial Frobenius of a shtuka, `partialFrobeniusRestrictLevel`
is the inverse of the restriction to `S × N` of the modification `E_j ⤳ E_{j + 1}`. -/
@[simp]
theorem partialFrobeniusRestrictLevel_hom_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusRestrictLevel h hN').hom.app E).hom.hom.app j.castSucc =
      (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map (partialFrobeniusCastSuccIso h E j).hom ≫
        (((restrictLevel i (h.legsAvoid hN')).obj E).chain.globalModification j
          (legsCompl_eq_top _ isEmptyElim)).inv := by
  rw [partialFrobeniusRestrictLevel_hom_app_hom_hom_app,
    isoPartialFrobeniusOfEqTop_inv_app_hom_hom_app_castSucc]
  exact partialFrobeniusPullback_hom_app_hom_hom_app_castSucc_assoc _ _ _ _ h _ E j _

/-- On the last bundle `E₁^τ` of the partial Frobenius of a shtuka, `partialFrobeniusRestrictLevel`
is the inverse of the restriction to `S × N` of the Frobenius twist of `E₀ ⤳ E₁`, followed by the
Frobenius isomorphism `E₀^τ ≅ E_{m + 1}`. -/
@[simp]
theorem partialFrobeniusRestrictLevel_hom_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusRestrictLevel h hN').hom.app E).hom.hom.app (Fin.last (m + 1)) =
      (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map (partialFrobeniusLastIso h E).hom ≫
        (pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_levelMap ha i⟩).inv.app
            (E.chain.bundle 1).obj ≫
          (frobeniusTwist N.hom S ha).map
            (((restrictLevel i (h.legsAvoid hN')).obj E).chain.globalModification 0
              (legsCompl_eq_top _ isEmptyElim)).inv ≫
              ((restrictLevel i (h.legsAvoid hN')).obj E).frobeniusIso.hom := by
  rw [partialFrobeniusRestrictLevel_hom_app_hom_hom_app,
    isoPartialFrobeniusOfEqTop_inv_app_hom_hom_app_last]
  exact (partialFrobeniusPullback_hom_app_hom_hom_app_last_assoc _ _ _ _ h _ E _).trans
    (Category.assoc _ _ _)

/-- The inverse form of `partialFrobeniusRestrictLevel_hom_app_hom_hom_app_castSucc`. -/
@[simp]
theorem partialFrobeniusRestrictLevel_inv_app_hom_hom_app_castSucc (E : GlobalShtuka ha c n x)
    (j : Fin (m + 1)) :
    ((partialFrobeniusRestrictLevel h hN').inv.app E).hom.hom.app j.castSucc =
      (((restrictLevel i (h.legsAvoid hN')).obj E).chain.globalModification j (legsCompl_eq_top _
        isEmptyElim)).hom ≫ (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map
          (partialFrobeniusCastSuccIso h E j).inv :=
  congrArg Iso.inv (Iso.ext
    (α := (forget _ _ _ _ ⋙ ModificationChain.bundleFunctor n _ j.castSucc ⋙
      FixedRank.toFiniteLocallyFree _ n).mapIso ((partialFrobeniusRestrictLevel h hN').app E))
    (β := (FiniteLocallyFreeSheaf.pullback (levelMap S i)).mapIso
      (partialFrobeniusCastSuccIso h E j) ≪≫
        (((restrictLevel i (h.legsAvoid hN')).obj E).chain.globalModification j
          (legsCompl_eq_top _ isEmptyElim)).symm)
    (partialFrobeniusRestrictLevel_hom_app_hom_hom_app_castSucc h hN' E j))

/-- The inverse form of `partialFrobeniusRestrictLevel_hom_app_hom_hom_app_last`. -/
@[simp]
theorem partialFrobeniusRestrictLevel_inv_app_hom_hom_app_last (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusRestrictLevel h hN').inv.app E).hom.hom.app (Fin.last (m + 1)) =
      ((restrictLevel i (h.legsAvoid hN')).obj E).frobeniusIso.inv ≫
        (frobeniusTwist N.hom S ha).map
          (((restrictLevel i (h.legsAvoid hN')).obj E).chain.globalModification 0
            (legsCompl_eq_top _ isEmptyElim)).hom ≫
            (pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_levelMap ha i⟩).hom.app
              (E.chain.bundle 1).obj ≫
                (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map
                  (partialFrobeniusLastIso h E).inv :=
  (congrArg Iso.inv (Iso.ext
    (α := (forget _ _ _ _ ⋙ ModificationChain.bundleFunctor n _ (Fin.last (m + 1)) ⋙
      FixedRank.toFiniteLocallyFree _ n).mapIso ((partialFrobeniusRestrictLevel h hN').app E))
    (β := (FiniteLocallyFreeSheaf.pullback (levelMap S i)).mapIso (partialFrobeniusLastIso h E) ≪≫
      (pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_levelMap ha i⟩).symm.app
          (E.chain.bundle 1).obj ≪≫
        (frobeniusTwist N.hom S ha).mapIso
          (((restrictLevel i (h.legsAvoid hN')).obj E).chain.globalModification 0
            (legsCompl_eq_top _ isEmptyElim)).symm ≪≫
              ((restrictLevel i (h.legsAvoid hN')).obj E).frobeniusIso)
    (partialFrobeniusRestrictLevel_hom_app_hom_hom_app_last h hN' E))).trans
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _))

end RestrictLevel

namespace LevelStructure

variable {hN : LegsAvoid c x i} {E : GlobalShtuka ha c n x}

section PartialFrobenius

variable (h : IsPartialFrobeniusAdmissible ha c x c' x') (hN' : LegsAvoid c' x' i)

/-! In the proofs below, as above, the bundles of the restriction to `N` are matched with the
pulled-back bundles by unfolding `restrictLevel`, and equations are composed as terms. The indices
`Fin.succ 0` and `1` agree by definition. -/

/-- **The partial Frobenius of a level structure.** If `φ₀, …, φ_{m + 1}` are the trivializations of
a level structure on `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ`, then `φ₁, …, φ_{m + 1}, φ₁^τ` are those of
the level structure on `E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ`, see
`trivialization_partialFrobenius_castSucc_hom` and `trivialization_partialFrobenius_last_hom`. -/
def partialFrobenius (φ : LevelStructure hN E) :
    LevelStructure hN' ((GlobalShtuka.partialFrobenius h).obj E) :=
  (partialFrobeniusRestrictLevel h hN').app E ≪≫ φ

private theorem trivialization_partialFrobenius_hom (φ : LevelStructure hN E) (j : Fin (m + 2)) :
    (trivialization (φ.partialFrobenius h hN') j).hom =
      ((partialFrobeniusRestrictLevel h hN').hom.app E).hom.hom.app j ≫
        (trivialization φ j).hom := by
  rw [trivialization_hom, trivialization_hom, partialFrobenius, Iso.trans_hom, Iso.app_hom]
  -- The bundles of the trivial shtuka on `N` are `𝒪^n` by definition, so `rw` does not apply.
  exact comp_hom_hom_app _ φ.hom j

/-- The trivialization of the bundle `E_{j + 1}` of the partial Frobenius of a shtuka is the given
one. -/
@[simp]
theorem trivialization_partialFrobenius_castSucc_hom (φ : LevelStructure hN E) (j : Fin (m + 1)) :
    (trivialization (φ.partialFrobenius h hN') j.castSucc).hom =
      (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map
        (partialFrobeniusCastSuccIso h E j).hom ≫ (trivialization φ j.succ).hom := by
  rw [trivialization_partialFrobenius_hom,
    partialFrobeniusRestrictLevel_hom_app_hom_hom_app_castSucc]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Iso.inv_comp_eq _).2 (globalModification_hom_comp_trivialization φ j).symm))

/-- The trivialization of the last bundle `E₁^τ` of the partial Frobenius of a shtuka is the
Frobenius twist of the trivialization of `E₁`. -/
@[simp]
theorem trivialization_partialFrobenius_last_hom (φ : LevelStructure hN E) :
    (trivialization (φ.partialFrobenius h hN') (Fin.last (m + 1))).hom =
      (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map (partialFrobeniusLastIso h E).hom ≫
        (pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_levelMap ha i⟩).inv.app
            (E.chain.bundle 1).obj ≫
          (frobeniusTwist N.hom S ha).map (trivialization φ 1).hom ≫ (pullbackFreeIso _ _).hom := by
  have h₀ := (Iso.inv_comp_eq _).2 (globalModification_hom_comp_trivialization φ 0).symm
  have h₁ := ((congrArg (_ ≫ ·) (frobeniusIso_hom_comp_trivialization φ)).trans
    (Functor.map_comp_assoc _ _ _ _).symm).trans
      (congrArg ((frobeniusTwist N.hom S ha).map · ≫ (pullbackFreeIso _ _).hom) h₀)
  rw [trivialization_partialFrobenius_hom, partialFrobeniusRestrictLevel_hom_app_hom_hom_app_last]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h₁))))

/-- The inverse form of `trivialization_partialFrobenius_castSucc_hom`. -/
@[simp]
theorem trivialization_partialFrobenius_castSucc_inv (φ : LevelStructure hN E) (j : Fin (m + 1)) :
    (trivialization (φ.partialFrobenius h hN') j.castSucc).inv =
      (trivialization φ j.succ).inv ≫ (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map
        (partialFrobeniusCastSuccIso h E j).inv :=
  congrArg Iso.inv (Iso.ext (β := (FiniteLocallyFreeSheaf.pullback (levelMap S i)).mapIso
    (partialFrobeniusCastSuccIso h E j) ≪≫ trivialization φ j.succ)
      (trivialization_partialFrobenius_castSucc_hom h hN' φ j))

/-- The inverse form of `trivialization_partialFrobenius_last_hom`. -/
@[simp]
theorem trivialization_partialFrobenius_last_inv (φ : LevelStructure hN E) :
    (trivialization (φ.partialFrobenius h hN') (Fin.last (m + 1))).inv =
      (pullbackFreeIso _ _).inv ≫ (frobeniusTwist N.hom S ha).map (trivialization φ 1).inv ≫
        (pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_levelMap ha i⟩).hom.app
            (E.chain.bundle 1).obj ≫
          (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map
            (partialFrobeniusLastIso h E).inv :=
  (congrArg Iso.inv (Iso.ext (β := (FiniteLocallyFreeSheaf.pullback (levelMap S i)).mapIso
      (partialFrobeniusLastIso h E) ≪≫
        (pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_levelMap ha i⟩).symm.app
            (E.chain.bundle 1).obj ≪≫
          (frobeniusTwist N.hom S ha).mapIso (trivialization φ 1) ≪≫ pullbackFreeIso _ _)
      (trivialization_partialFrobenius_last_hom h hN' φ))).trans (by simp)

variable (E) in
/-- **The partial Frobenius is a bijection on level structures**: the level structures of a shtuka
correspond to those of its partial Frobenius. -/
def partialFrobeniusEquiv :
    LevelStructure (h.legsAvoid hN') E ≃
      LevelStructure hN' ((GlobalShtuka.partialFrobenius h).obj E) :=
  Iso.isoCongrLeft ((partialFrobeniusRestrictLevel h hN').app E).symm

@[simp]
theorem partialFrobeniusEquiv_apply (φ : LevelStructure (h.legsAvoid hN') E) :
    partialFrobeniusEquiv E h hN' φ = φ.partialFrobenius h hN' := (rfl)

/-- For the level structure of a shtuka obtained from a level structure `ψ` of its partial
Frobenius, the trivialization of the bundle `E_{j + 1}` is the one of `ψ`. -/
@[simp]
theorem trivialization_partialFrobeniusEquiv_symm_succ_hom
    (ψ : LevelStructure hN' ((GlobalShtuka.partialFrobenius h).obj E)) (j : Fin (m + 1)) :
    (trivialization ((partialFrobeniusEquiv E h hN').symm ψ) j.succ).hom =
      (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map
        (partialFrobeniusCastSuccIso h E j).inv ≫ (trivialization ψ j.castSucc).hom := by
  obtain ⟨φ, rfl⟩ := (partialFrobeniusEquiv E h hN').surjective ψ
  rw [Equiv.symm_apply_apply, partialFrobeniusEquiv_apply,
    trivialization_partialFrobenius_castSucc_hom, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

/-- The partial Frobenius of level structures commutes with transport along an isomorphism of
shtukas. -/
@[simp]
theorem partialFrobenius_mapIso_trans {F : GlobalShtuka ha c n x} (e : E ≅ F)
    (φ : LevelStructure hN F) :
    partialFrobenius (E := E) h hN' ((restrictLevel i hN).mapIso e ≪≫ φ) =
      (restrictLevel i hN').mapIso ((GlobalShtuka.partialFrobenius h).mapIso e) ≪≫
        φ.partialFrobenius h hN' :=
  Iso.ext (by
    simp only [partialFrobenius, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    exact ((partialFrobeniusRestrictLevel h hN').hom.naturality_assoc e.hom φ.hom).symm)

/-- **The partial Frobenius is equivariant for changes of the level structure**, that is, for the
automorphisms of the trivial shtuka on `N`. Over a connected affine base these are the elements of
`GL_n(Γ(N, 𝒪_N))`, by `levelGroupMulEquiv`. -/
@[simp]
theorem partialFrobenius_smul (σ : Aut (trivial ha (PEmpty.elim : PEmpty.{1} → Fin (m + 1)) n
      (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom)))) (φ : LevelStructure hN E) :
    partialFrobenius (E := E) h hN' (σ • φ) = σ • φ.partialFrobenius h hN' := by
  rw [partialFrobenius, partialFrobenius, Iso.trans_smul]

/-- The partial Frobenius of level structures commutes with restriction to a smaller level. -/
theorem restrict_partialFrobenius (φ : LevelStructure hN E) (u : N' ⟶ N) {i' : N' ⟶ Over.mk f}
    (hu : u ≫ i = i') (h₁' : LegsAvoid c' x' i') :
    (φ.partialFrobenius h hN').restrict u hu h₁' =
      (φ.restrict u hu (h.legsAvoid h₁')).partialFrobenius h h₁' := by
  have hn := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (levelMap_comp (S := S) hu)).inv.naturality
    (partialFrobeniusCastSuccIso h E 0).hom
  simp only [Functor.comp_map] at hn
  refine ext_of_trivialization (Fin.castSucc 0) (Iso.ext ?_)
  simp only [trivialization_restrict_hom, trivialization_partialFrobenius_castSucc_hom,
    Functor.map_comp, Category.assoc, reassoc_of% hn]

/-- The partial Frobenius of level structures commutes with base change along `ψ : S' ⟶ S`, up to
the isomorphism `partialFrobeniusBaseChange` of the underlying shtukas. -/
theorem baseChange_partialFrobenius {d : J → Fin (m + 1)} {d' : J' → Fin (m + 1)}
    {y : J → (S' ⟶ Over.mk f)} {y' : J' → (S' ⟶ Over.mk f)} (φ : LevelStructure hN E) (ψ : S' ⟶ S)
    (hψ : ∀ j, legsCompl d y j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c x j)
    (hψ' : ∀ j, legsCompl d' y' j ≤ baseChangeMap f ψ ⁻¹ᵁ legsCompl c' x' j)
    (h₁ : IsPartialFrobeniusAdmissible ha d y d' y') (hd' : LegsAvoid d' y' i) :
    (φ.partialFrobenius h hN').baseChange ψ hψ' hd' =
      (restrictLevel i hd').mapIso ((partialFrobeniusBaseChange ψ hψ hψ' h h₁).app E) ≪≫
        (φ.baseChange ψ hψ (h₁.legsAvoid hd')).partialFrobenius h₁ hd' := by
  have hn := (pullbackCompIsoOfCommSq ⟨levelMap_comp_baseChangeMap i ψ⟩).hom.naturality
    (partialFrobeniusCastSuccIso h E 0).hom
  have hb := congrArg (FiniteLocallyFreeSheaf.pullback (levelMap S' i)).map
    (partialFrobeniusBaseChange_hom_app_hom_hom_app_castSucc ψ hψ hψ' h h₁ E 0)
  simp only [Functor.comp_map] at hn
  rw [Functor.map_comp] at hb
  refine ext_of_trivialization (Fin.castSucc 0) (Iso.ext ?_)
  simp only [trivialization_mapIso_trans_hom, trivialization_partialFrobenius_castSucc_hom,
    trivialization_baseChange_hom, Functor.map_comp, Category.assoc, Iso.app_hom]
  -- The bundles of a base change are pulled-back bundles by definition.
  exact ((reassoc_of% hn.symm) _).trans ((reassoc_of% hb) _).symm

end PartialFrobenius

end LevelStructure

section Iterate

variable {L : ℕ → Type*} [∀ l, Fintype (L l)] {b : ∀ l, L l → Fin (m + 1)}
  {z : ∀ l, L l → (S ⟶ Over.mk f)}

/-- If the legs after `r` partial Frobenius maps avoid `N`, so do the given legs. -/
theorem legsAvoid_of_iterate {r : ℕ}
    (h : ∀ l < r, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN : LegsAvoid (b r) (z r) i) : LegsAvoid (b 0) (z 0) i := by
  induction r with
  | zero => exact hN
  | succ r ih =>
    exact ih (fun l hl ↦ h l (hl.trans r.lt_succ_self)) ((h r r.lt_succ_self).legsAvoid hN)

namespace LevelStructure

/-- The `r`-fold partial Frobenius of a level structure. Only the last legs are assumed to avoid
`N`, since then all the previous ones do, by `IsPartialFrobeniusAdmissible.legsAvoid`. -/
def iteratePartialFrobenius {L : ℕ → Type*} [∀ l, Fintype (L l)] {b : ∀ l, L l → Fin (m + 1)}
    {z : ∀ l, L l → (S ⟶ Over.mk f)} : ∀ {r : ℕ}
    (h : ∀ l < r, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN' : LegsAvoid (b r) (z r) i) {hN : LegsAvoid (b 0) (z 0) i}
    {E : GlobalShtuka ha (b 0) n (z 0)} (_ : LevelStructure hN E),
    LevelStructure hN' ((GlobalShtuka.iteratePartialFrobenius h).obj E)
  | 0, _, _, _, _, φ => φ
  | r + 1, h, hN', _, _, φ =>
    iteratePartialFrobenius (L := fun l ↦ L (l + 1)) (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl))
      hN' (φ.partialFrobenius (h 0 r.succ_pos) (legsAvoid_of_iterate (L := fun l ↦ L (l + 1))
        (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN'))

variable {hN : LegsAvoid (b 0) (z 0) i} {E : GlobalShtuka ha (b 0) n (z 0)}

theorem iteratePartialFrobenius_zero
    (h : ∀ l < 0, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (φ : LevelStructure hN E) : φ.iteratePartialFrobenius h hN = φ := (rfl)

theorem iteratePartialFrobenius_succ {r : ℕ}
    (h : ∀ l < r + 1, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN' : LegsAvoid (b (r + 1)) (z (r + 1)) i) (φ : LevelStructure hN E) :
    φ.iteratePartialFrobenius h hN' =
      (φ.partialFrobenius (h 0 r.succ_pos) (legsAvoid_of_iterate (L := fun l ↦ L (l + 1))
        (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN')).iteratePartialFrobenius
          (L := fun l ↦ L (l + 1)) (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN' := (rfl)

/-! In the proofs below, the `0`-fold partial Frobenius is matched with the identity, the
`(r + 1)`-fold one with the first partial Frobenius followed by the `r`-fold one, and the bundles of
a restriction or a base change with the pulled-back bundles, by unfolding the functors. As above,
equations are composed as terms, because rewriting would change the types of the morphisms. -/

/-- The iterated partial Frobenius of level structures commutes with transport along an isomorphism
of shtukas. -/
@[simp]
theorem iteratePartialFrobenius_mapIso_trans {r : ℕ}
    (h : ∀ l < r, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN' : LegsAvoid (b r) (z r) i) {F : GlobalShtuka ha (b 0) n (z 0)} (e : E ≅ F)
    (φ : LevelStructure hN F) :
    iteratePartialFrobenius (E := E) h hN' ((restrictLevel i hN).mapIso e ≪≫ φ) =
      (restrictLevel i hN').mapIso ((GlobalShtuka.iteratePartialFrobenius h).mapIso e) ≪≫
        φ.iteratePartialFrobenius h hN' := by
  induction r generalizing L with
  | zero => rfl
  | succ r ih =>
    rw [iteratePartialFrobenius_succ, iteratePartialFrobenius_succ, partialFrobenius_mapIso_trans]
    exact ih (L := fun l ↦ L (l + 1)) (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN' _ _

/-- The iterated partial Frobenius is equivariant for changes of the level structure. -/
@[simp]
theorem iteratePartialFrobenius_smul {r : ℕ}
    (h : ∀ l < r, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN' : LegsAvoid (b r) (z r) i)
    (σ : Aut (trivial ha (PEmpty.elim : PEmpty.{1} → Fin (m + 1)) n
      (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom)))) (φ : LevelStructure hN E) :
    iteratePartialFrobenius (E := E) h hN' (σ • φ) = σ • φ.iteratePartialFrobenius h hN' := by
  induction r generalizing L with
  | zero => rfl
  | succ r ih =>
    rw [iteratePartialFrobenius_succ, iteratePartialFrobenius_succ, partialFrobenius_smul]
    exact ih (L := fun l ↦ L (l + 1)) (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN' _

/-- The iterated partial Frobenius of level structures commutes with restriction to a smaller
level. -/
theorem restrict_iteratePartialFrobenius {r : ℕ}
    (h : ∀ l < r, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN' : LegsAvoid (b r) (z r) i) (φ : LevelStructure hN E) (u : N' ⟶ N) {i' : N' ⟶ Over.mk f}
    (hu : u ≫ i = i') (h₁' : LegsAvoid (b r) (z r) i') :
    (φ.iteratePartialFrobenius h hN').restrict u hu h₁' =
      (φ.restrict u hu (legsAvoid_of_iterate h h₁')).iteratePartialFrobenius h h₁' := by
  induction r generalizing L with
  | zero => rfl
  | succ r ih =>
    rw [iteratePartialFrobenius_succ, iteratePartialFrobenius_succ, ← restrict_partialFrobenius]
    exact ih (L := fun l ↦ L (l + 1)) (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN' _ h₁'

/-- The trivialization of the bundle `E_{j + r}` of the `r`-fold partial Frobenius of a shtuka is
the given one. -/
theorem trivialization_iteratePartialFrobenius_hom {r : ℕ}
    (h : ∀ l < r, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN' : LegsAvoid (b r) (z r) i) (φ : LevelStructure hN E) {j l : ℕ} (hr : j + r = l)
    (hl : l < m + 2) :
    (trivialization (φ.iteratePartialFrobenius h hN') ⟨j, by omega⟩).hom =
      (FiniteLocallyFreeSheaf.pullback (levelMap S i)).map (iterateBundleIso h E j l hr hl).hom ≫
        (trivialization φ ⟨l, hl⟩).hom := by
  induction r generalizing j l L with
  | zero =>
    obtain rfl : j = l := hr
    rw [iterateBundleIso_zero_hom, iteratePartialFrobenius_zero]
    exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm
  | succ r ih =>
    obtain _ | l := l
    · omega
    have h₀ := trivialization_partialFrobenius_castSucc_hom (h 0 r.succ_pos)
      (legsAvoid_of_iterate (L := fun l ↦ L (l + 1))
        (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN') φ ⟨l, by omega⟩
    rw [iterateBundleIso_succ_hom h E (by omega) (by omega), iteratePartialFrobenius_succ]
    exact (ih (L := fun l ↦ L (l + 1)) (fun l hl ↦ h (l + 1) (Nat.succ_lt_succ hl)) hN' _
      (l := l) (by omega) (by omega)).trans
        ((congrArg (_ ≫ ·) h₀).trans (Functor.map_comp_assoc _ _ _ _).symm)

/-- **The partial Frobenius maps of a level structure compose to its total Frobenius.** The level
structure obtained by applying the partial Frobenius once for each of the `m + 1` blocks of legs is
the base change along the `q`-power Frobenius of `S` of the given one, under the identification
`iteratePartialFrobeniusIso` of the underlying shtukas. -/
theorem iteratePartialFrobenius_eq_baseChange
    (h : ∀ l < m + 1, IsPartialFrobeniusAdmissible ha (b l) (z l) (b (l + 1)) (z (l + 1)))
    (hN' : LegsAvoid (b (m + 1)) (z (m + 1)) i) (φ : LevelStructure hN E) :
    φ.iteratePartialFrobenius h hN' =
      (restrictLevel i hN').mapIso ((iteratePartialFrobeniusIso h).app E) ≪≫
        φ.baseChange (qPowerFrobeniusOver k a ha S)
          (legsCompl_iterate_le_baseChangeMap_preimage h) hN' := by
  have h₀ := pullback_map_frobeniusIso_inv_comp_trivialization_baseChange φ
    (legsCompl_iterate_le_baseChangeMap_preimage h) hN'
  have h₁ := trivialization_iteratePartialFrobenius_hom h hN' φ (j := 0) (l := m + 1) (by omega)
    (by omega)
  have h₂ := iterateBundleTwistIso_zero_hom h E (j := 0) (by omega)
  refine ext_of_trivialization 0 (Iso.ext ?_)
  rw [trivialization_mapIso_trans_hom, Iso.app_hom, iteratePartialFrobeniusIso_hom_app_hom_hom_app]
  -- The indices `0` and `m + 1` are by definition the values of `0` and `Fin.last (m + 1)`, and the
  -- bundles of a base change are pulled-back bundles by definition.
  exact h₁.trans ((congrArg (_ ≫ ·) h₀.symm).trans ((Functor.map_comp_assoc _ _ _ _).symm.trans
    (congrArg ((FiniteLocallyFreeSheaf.pullback (levelMap S i)).map · ≫ _)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂.symm)))))

/-- **For a single block of legs, the partial Frobenius of a level structure is its total
Frobenius**, under the identification `partialFrobeniusIsoOfOneBlock` of the underlying shtukas. -/
theorem partialFrobenius_eq_baseChange_of_oneBlock {I I' : Type w} [Fintype I] [Fintype I']
    {c : I → Fin 1} {x : I → (S ⟶ Over.mk f)} {c' : I' → Fin 1} {x' : I' → (S ⟶ Over.mk f)}
    {hN : LegsAvoid c x i} {E : GlobalShtuka ha c n x}
    (h : IsPartialFrobeniusAdmissible ha c x c' x') (hN' : LegsAvoid c' x' i)
    (φ : LevelStructure hN E) :
    φ.partialFrobenius h hN' =
      (restrictLevel i hN').mapIso ((partialFrobeniusIsoOfOneBlock h).app E) ≪≫
        φ.baseChange (qPowerFrobeniusOver k a ha S) h.legsCompl_le_baseChangeMap_preimage hN' := by
  have h₀ := pullback_map_frobeniusIso_inv_comp_trivialization_baseChange φ
    h.legsCompl_le_baseChangeMap_preimage hN'
  refine ext_of_trivialization (Fin.castSucc 0) (Iso.ext ?_)
  rw [trivialization_mapIso_trans_hom, trivialization_partialFrobenius_castSucc_hom]
  -- As above, up to the index `Fin.castSucc 0`, which is `0` by definition.
  exact (congrArg (_ ≫ ·) h₀.symm).trans ((Functor.map_comp_assoc _ _ _ _).symm.trans
    (congrArg ((FiniteLocallyFreeSheaf.pullback (levelMap S i)).map · ≫ _)
      (partialFrobeniusIsoOfOneBlock_hom_app_hom_hom_app_zero h E).symm))

end LevelStructure

end Iterate

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
