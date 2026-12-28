/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The finite flag of a chain of subobjects

Let `P` be a property of objects of an abelian category `C` that is closed under extensions and
quotients, for instance the finitely generated modules over a ring, and let `X` satisfy `P`. A
chain `⊥ = s 0 ≤ ⋯ ≤ s n = ⊤` of subobjects of `X` in `C` whose terms satisfy `P` is a finite flag
of `X` for the exact structure that `C` induces on the full subcategory of `P`. Its successive
factors are the cokernels of the inclusions `s i ≤ s (i + 1)`.

The terms are required to satisfy `P` since `P` need not be closed under subobjects. The chain may
have repeated terms.

## Main definitions

* `TauCeti.ExactStructure.FiniteFlag.ofSubobjects`: the finite flag of a chain of subobjects.

## Main results

* `TauCeti.ExactStructure.FiniteFlag.filtration_ofSubobjects_ι_app`: its stage inclusions are the
  arrows of the subobjects.
* `TauCeti.ExactStructure.FiniteFlag.piece_ofSubobjects` and
  `TauCeti.ExactStructure.FiniteFlag.π_ofSubobjects`: its factors are the successive quotients, with
  the cokernel projections.
-/

public section

namespace TauCeti.ExactStructure.FiniteFlag

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C} [P.ContainsZero]
  [P.IsClosedUnderBinaryProducts] [P.IsClosedUnderQuotients]
  (hP : (ExactStructure.abelian C).IsExtensionClosed P) {Q : ObjectProperty P.FullSubcategory}
  {X : P.FullSubcategory} {n : ℕ} (s : Fin (n + 1) → Subobject X.obj) (hs : Monotone s)
  (hsP : ∀ i, P (s i : C)) (h₀ : s 0 = ⊥) (h₁ : s (Fin.last n) = ⊤)
  (hQ : ∀ i : Fin n, Q ⟨cokernel (Subobject.ofLE _ _ (hs i.castSucc_le_succ)),
    P.prop_of_epi (cokernel.π _) (hsP i.succ)⟩)

/-- **The finite flag of a chain of subobjects.** A chain `⊥ = s 0 ≤ ⋯ ≤ s n = ⊤` of subobjects of
`X` with terms in `P`, whose successive quotients satisfy `Q`, as a finite flag with factors in `Q`
for the exact structure induced on the full subcategory of `P`. -/
noncomputable def ofSubobjects :
    FiniteFlag ((ExactStructure.abelian C).fullSubcategory P hP) Q X n :=
  let D : Fin (n + 1) ⥤ MonoOver X :=
    { obj i := MonoOver.mk (ObjectProperty.homMk (s i).arrow : ⟨_, hsP i⟩ ⟶ X)
      map f := MonoOver.homMk (ObjectProperty.homMk (Subobject.ofLE _ _ (hs (leOfHom f))))
        (P.ι.map_injective (Subobject.ofLE_arrow _)) }
  have hD (i : Fin n) : (⟨D⟩ : Filtration X (Fin (n + 1))).flagStep i =
      ObjectProperty.homMk (Subobject.ofLE _ _ (hs i.castSucc_le_succ)) :=
    Filtration.flagStep_mk D i
  { filtration := ⟨D⟩
    bottom := IsZero.of_full_of_faithful_of_isZero P.ι _
      ((isZero_zero _).of_iso ((Subobject.isoOfEq _ _ h₀).trans Subobject.botCoeIsoZero))
    -- The last stage inclusion is by definition `homMk` of the arrow of `s (Fin.last n) = ⊤`.
    top :=
      have : IsIso (s (Fin.last n)).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 h₁
      let e : (⟨_, hsP (Fin.last n)⟩ : P.FullSubcategory) ≅ X :=
        ObjectProperty.isoMk _ (asIso (s (Fin.last n)).arrow)
      e.isIso_hom
    piece i := ⟨cokernel (Subobject.ofLE _ _ (hs i.castSucc_le_succ)),
      P.prop_of_epi (cokernel.π _) (hsP i.succ)⟩
    π i := ObjectProperty.homMk (cokernel.π _)
    zero i := by
      rw [hD]
      exact ObjectProperty.hom_ext _ (cokernel.condition _)
    conflation i := by
      let f := Subobject.ofLE _ _ (hs i.castSucc_le_succ)
      simp_rw [hD]
      -- The inclusion `P.ι` maps `homMk f` to `f` by definition, and likewise for `cokernel.π f`.
      exact (fullSubcategory_conflation_iff hP _).2 <| (abelian_conflation _).2
        { exact := ShortComplex.exact_cokernel f
          mono_f := inferInstanceAs (Mono f)
          epi_g := inferInstanceAs (Epi (cokernel.π f)) }
    factor := hQ }

/-- The stages of the flag of a chain of subobjects are the terms of the chain. This is not a simp
lemma: `CategoryTheory.Filtration.obj` is reducible, and simp unfolds the left-hand side first. -/
lemma filtration_ofSubobjects_obj (i : Fin (n + 1)) :
    (ofSubobjects hP s hs hsP h₀ h₁ hQ).filtration.obj i = ⟨(s i : C), hsP i⟩ := (rfl)

/-- The stage inclusions of the flag of a chain of subobjects are the arrows of the subobjects. -/
@[simp]
lemma filtration_ofSubobjects_ι_app (i : Fin (n + 1)) :
    (ofSubobjects hP s hs hsP h₀ h₁ hQ).filtration.ι.app i =
      eqToHom (filtration_ofSubobjects_obj hP s hs hsP h₀ h₁ hQ i) ≫
        ObjectProperty.homMk (s i).arrow :=
  -- The filtration is given by the diagram of these arrows, so the equality of sources is `rfl`.
  (Category.id_comp _).symm

/-- The factors of the flag of a chain of subobjects are the successive quotients. -/
@[simp]
lemma piece_ofSubobjects (i : Fin n) :
    (ofSubobjects hP s hs hsP h₀ h₁ hQ).piece i =
      ⟨cokernel (Subobject.ofLE _ _ (hs i.castSucc_le_succ)),
        P.prop_of_epi (cokernel.π _) (hsP i.succ)⟩ := (rfl)

/-- The projections of the flag of a chain of subobjects are the cokernel projections. -/
@[simp]
lemma π_ofSubobjects (i : Fin n) :
    (ofSubobjects hP s hs hsP h₀ h₁ hQ).π i =
      eqToHom (filtration_ofSubobjects_obj hP s hs hsP h₀ h₁ hQ i.succ) ≫
        ObjectProperty.homMk (cokernel.π _) ≫
          eqToHom (piece_ofSubobjects hP s hs hsP h₀ h₁ hQ i).symm :=
  -- Both equalities of objects are `rfl`, and the projection is this one by definition.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The stage inclusions and projections of the flag of a chain of subobjects, paired. -/
@[simp]
lemma stepFan_ofSubobjects {Y : P.FullSubcategory} (i : Fin n) (d : X ⟶ Y) :
    (ofSubobjects hP s hs hsP h₀ h₁ hQ).stepFan i d =
      ⟨⟨cokernel (Subobject.ofLE _ _ (hs i.castSucc_le_succ)),
          P.prop_of_epi (cokernel.π _) (hsP i.succ)⟩,
        BinaryFan.mk ((ObjectProperty.homMk (s i.succ).arrow : ⟨_, hsP i.succ⟩ ⟶ X) ≫ d)
          (ObjectProperty.homMk (cokernel.π _))⟩ :=
  (stepFan_eq_iff _ i d _ _).2 ⟨filtration_ofSubobjects_obj hP s hs hsP h₀ h₁ hQ i.succ,
    piece_ofSubobjects hP s hs hsP h₀ h₁ hQ i,
    by rw [filtration_ofSubobjects_ι_app, Category.assoc], π_ofSubobjects hP s hs hsP h₀ h₁ hQ i⟩

/-- The factor list of the flag of a chain of subobjects consists of the classes of the successive
quotients. -/
@[simp]
lemma factors_ofSubobjects :
    (ofSubobjects hP s hs hsP h₀ h₁ hQ).factors = List.ofFn fun i : Fin n ↦
      toSkeleton (⟨cokernel (Subobject.ofLE _ _ (hs i.castSucc_le_succ)),
        P.prop_of_epi (cokernel.π _) (hsP i.succ)⟩ : P.FullSubcategory) := by
  simp only [factors_def, piece_ofSubobjects]

/-- The subobjects recorded by the flag of a chain are the terms of the chain after the first. -/
@[simp]
lemma stages_ofSubobjects :
    (ofSubobjects hP s hs hsP h₀ h₁ hQ).stages = List.ofFn fun i : Fin n ↦
      Subobject.mk (ObjectProperty.homMk (s i.succ).arrow : ⟨_, hsP i.succ⟩ ⟶ X) := by
  rw [stages_def]
  exact congrArg List.ofFn <| funext fun i ↦ Subobject.mk_eq_mk_of_comm _ _
    (eqToIso (filtration_ofSubobjects_obj hP s hs hsP h₀ h₁ hQ i.succ))
    (filtration_ofSubobjects_ι_app hP s hs hsP h₀ h₁ hQ i.succ).symm

end TauCeti.ExactStructure.FiniteFlag
