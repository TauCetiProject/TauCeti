/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Presentable.Basic
public import TauCeti.CategoryTheory.Functor.Factorizable
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.SetTheory.Cardinal.AlephOne

import Mathlib.CategoryTheory.Presentable.Limits
import TauCeti.CategoryTheory.Countable
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits

/-!
# Bass modules of sequences

The Bass module of a sequence in a preadditive category is the sequential colimit of its
contravariant representables. It is flat, as a filtered colimit of representables, and
`ℵ₁`-presentable, as a colimit over the countable category `ℕ` of finitely presentable
representables. The colimit vanishes precisely when the composite out of each
stage eventually vanishes. If the colimit is projective, the composites out of each stage
eventually factor back through all subsequent composites, proved by splitting the canonical
epimorphism from the coproduct of the stages
(`CategoryTheory.Limits.IsColimit.epi_sigmaDesc`).

Being flat and countably presented, Bass modules test the projectivity of countably presented flat
modules, which is how they enter the chain condition of Bass's Theorem P.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), Lemmas 1.1–1.3. The proof of Lemma 1.1 (p. 469) exhibits the
  free countable basis of the relations `xₙ - aₙ xₙ₊₁` and the direct limit of free modules.
* M. Harada, *Perfect categories I*, Osaka J. Math. 10 (1973), Remark 1, p. 339.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), Definition 3.1.
-/

public section

universe w v u

open CategoryTheory Category Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (c : ℕ → C) (f : ∀ i, c i ⟶ c (i + 1))

/-- The sequence of representable modules induced by a sequence in a preadditive category. -/
abbrev bassDiagram : ℕ ⥤ ModCat.{v} C :=
  Functor.ofSequence f ⋙ yoneda C

/-- The transition from a stage of the Bass diagram to its successor is the map of representable
modules induced by the arrow of the sequence. -/
theorem bassDiagram_map_homOfLE_succ (i : ℕ) :
    (bassDiagram c f).map (homOfLE (Nat.le_succ i)) = (yoneda C).map (f i) := by
  simp [Functor.ofSequence_map_homOfLE_succ]

/-- The Bass module of a sequence is the colimit of its sequence of representable modules. -/
noncomputable abbrev bassModule : ModCat.{v} C :=
  colimit (bassDiagram c f)

/-- The Bass module is flat, as a sequential colimit of representable modules. -/
instance flat_bassModule : (bassModule c f).Flat :=
  have (i : ℕ) : ((bassDiagram c f).obj i).Flat := flat_yoneda_obj (c i)
  Flat.of_isColimit (colimit.isColimit (bassDiagram c f))

attribute [local instance] Cardinal.fact_isRegular_aleph0 TauCeti.fact_isRegular_aleph_one

/-- The Bass module is `ℵ₁`-presentable, with no smallness assumption on `C`: it is a colimit over
the countable category `ℕ` of finitely presentable representable modules. -/
instance isCardinalPresentable_aleph_one_bassModule :
    IsCardinalPresentable (bassModule c f) (Cardinal.aleph.{v} 1) :=
  have (i : ℕ) : IsCardinalPresentable ((bassDiagram c f).obj i) (Cardinal.aleph.{v} 1) :=
    have := isFinitelyPresentable_yoneda_obj (c i)
    isCardinalPresentable_of_le ((yoneda C).obj (c i)) (Cardinal.aleph0_le_aleph 1)
  isCardinalPresentable_of_isColimit' _ (colimit.isColimit (bassDiagram c f)) _
    ((hasCardinalLT_aleph_one_iff _).2 inferInstance)

private local instance : IsCardinalFiltered ℕ Cardinal.aleph0.{v} :=
  (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance

/-- A colimit leg of the Bass diagram vanishes exactly when some transition out of its stage
vanishes in the original sequence. -/
theorem bassDiagram_ι_eq_zero_iff (i : ℕ) :
    colimit.ι (bassDiagram c f) i = 0 ↔
      ∃ (j : ℕ) (hij : i ≤ j), (Functor.ofSequence f).map (homOfLE hij) = 0 := by
  let F := bassDiagram c f
  constructor
  · intro hi
    obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{v}
      (colimit.isColimit F) (i := i) (𝟙 ((yoneda C).obj (c i))) 0 (by
        simpa only [colimit.cocone_ι, id_comp, zero_comp] using hi)
    refine ⟨j, leOfHom g, (yoneda C).map_injective ?_⟩
    have hg' : F.map g = 0 := by simpa only [id_comp, zero_comp] using hg
    rw [Subsingleton.elim (homOfLE (leOfHom g)) g]
    simpa only [F, Functor.comp_map, Functor.map_zero] using hg'
  · rintro ⟨j, hij, hj⟩
    rw [← colimit.w F (homOfLE hij), Functor.comp_map, hj, Functor.map_zero, zero_comp]

/-- The Bass module vanishes if and only if, for each stage, the composite to some later
stage is zero. -/
theorem isZero_bassModule_iff :
    IsZero (bassModule c f) ↔
      ∀ i : ℕ, ∃ (j : ℕ) (hij : i ≤ j), (Functor.ofSequence f).map (homOfLE hij) = 0 := by
  refine ⟨fun h i ↦ (bassDiagram_ι_eq_zero_iff c f i).1 (h.eq_of_tgt _ _), fun h ↦ ?_⟩
  dsimp only [bassModule]
  refine (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun i ↦ ?_)
  simpa using (bassDiagram_ι_eq_zero_iff c f i).2 (h i)

private theorem bassDiagram_factors_at_stage {i : ℕ}
    (s : colimit (bassDiagram c f) ⟶ ∐ (bassDiagram c f).obj) :
    ∃ (j : ℕ) (_ : i ≤ j) (p : (∐ (bassDiagram c f).obj) ⟶ (bassDiagram c f).obj j),
      colimit.ι (bassDiagram c f) i ≫ s ≫ p ≫ colimit.ι (bassDiagram c f) j =
      colimit.ι (bassDiagram c f) i ≫ s ≫ Sigma.desc (colimit.ι (bassDiagram c f)) := by
  let F := bassDiagram c f
  let a := colimit.ι F i ≫ s
  obtain ⟨S, b, hb⟩ := exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor
    F.obj (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (c i)) a
  let j := max i (S.sup id)
  let p : (∐ F.obj) ⟶ F.obj j := Sigma.desc fun n ↦
    if hn : n ≤ j then F.map (homOfLE hn) else 0
  let q := Sigma.desc (colimit.ι F)
  let d := Sigma.map' (Subtype.val : S → ℕ) (fun n ↦ 𝟙 (F.obj n.val))
  have hp : d ≫ p ≫ colimit.ι F j = d ≫ q := by
    refine Sigma.hom_ext _ _ fun n ↦ ?_
    have hn : n.val ≤ j := (Finset.le_sup (f := id) n.property).trans (le_max_right _ _)
    simp [d, p, q, hn]
  refine ⟨j, le_max_left _ _, p, ?_⟩
  calc
    a ≫ p ≫ colimit.ι F j = b ≫ d ≫ p ≫ colimit.ι F j :=
      ((reassoc_of% hb) (p ≫ colimit.ι F j)).symm
    _ = b ≫ d ≫ q := b ≫= hp
    _ = a ≫ q := (reassoc_of% hb) q

/-- If the Bass module is projective then the original sequence is factorizable. -/
theorem isFactorizable_of_projective_bassModule [Projective (bassModule c f)] :
    (Functor.ofSequence f).IsFactorizable := by
  let F := bassDiagram c f
  have : Epi (Sigma.desc (colimit.ι F)) := (colimit.isColimit F).epi_sigmaDesc
  have : Projective (colimit F) := ‹Projective (bassModule c f)›
  let s := Projective.factorThru (𝟙 (colimit F)) (Sigma.desc (colimit.ι F))
  have hs : s ≫ Sigma.desc (colimit.ι F) = 𝟙 (colimit F) := Projective.factorThru_comp _ _
  rw [Functor.isFactorizable_iff]
  intro i
  -- Bound the finite support of the split leg and then compare the two maps at that stage.
  obtain ⟨j, hij, p, hp⟩ := bassDiagram_factors_at_stage c f (i := i) s
  rw [hs, comp_id] at hp
  have he : (colimit.ι F i ≫ s ≫ p) ≫ colimit.ι F j =
      F.map (homOfLE hij) ≫ colimit.ι F j := by
    rw [colimit.w]
    simpa only [Category.assoc] using hp
  obtain ⟨l, g, hg⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{v}
    (colimit.isColimit F) (X := (yoneda C).obj (c i)) _ _ he
  have hjl := leOfHom g
  refine ⟨l, hij.trans hjl, fun k hlk ↦ ?_⟩
  obtain ⟨t, ht⟩ := (yoneda C).map_surjective (colimit.ι F k ≫ s ≫ p ≫ F.map g)
  refine ⟨t, (yoneda C).map_injective ?_⟩
  rw [Functor.map_comp, ht]
  have hmap : F.map (homOfLE (hij.trans hjl)) = F.map (homOfLE hij) ≫ F.map g := by
    rw [← Functor.map_comp]
    congr
  calc
    F.map (homOfLE ((hij.trans hjl).trans hlk)) ≫ (colimit.ι F k ≫ s ≫ p ≫ F.map g) =
        (colimit.ι F i ≫ s ≫ p) ≫ F.map g := by rw [← Category.assoc, colimit.w, Category.assoc,
          Category.assoc]
    _ = F.map (homOfLE hij) ≫ F.map g := hg
    _ = F.map (homOfLE (hij.trans hjl)) := hmap.symm

end TauCeti.ModCat
