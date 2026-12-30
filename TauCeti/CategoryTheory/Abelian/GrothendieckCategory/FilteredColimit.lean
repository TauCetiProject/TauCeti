/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.CategoryTheory.Preadditive.Telescope

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Data.Finset.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.ProjectiveDimension
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Countable
import TauCeti.CategoryTheory.Filtered.ArrowClosure
import TauCeti.CategoryTheory.Filtered.Countable
import TauCeti.CategoryTheory.Filtered.OrdinalAssembly
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Projective dimension of filtered colimits

Let `𝒜` be a Grothendieck abelian category and let `F : J ⥤ 𝒜` be a filtered (or empty) diagram of
objects of projective dimension at most `d`. If the indexing category `J` has at most `ℵₙ` arrows,
then `colimit F` has projective dimension at most `d + n + 1`
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_colimit_of_mk_arrow_le_aleph`),
and similarly for a directed preorder with at most `ℵₙ` elements
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_colimit_of_mk_le_aleph`).

This is Osofsky's upper bound on the homological dimension of a direct limit. For `n = 0`, the
index category admits a final sequence `ℕ ⥤ J` (`TauCeti.IsFiltered.exists_final_nat`), and the
telescope short complex `0 ⟶ ∐ D ⟶ ∐ D ⟶ colimit D ⟶ 0` is short exact whenever sequential
colimits are exact (`CategoryTheory.Functor.shortExact_telescopeShortComplex_of_exact`).
For `n + 1`, the arrows of `Jᵒᵖ` are enumerated by the initial ordinal of `#(Arrow J)` and
covered by their cofiltered arrow closures (`TauCeti.Cofiltered.ordinalAssembly`), each of size
at most `ℵₙ`. The relation subobject of `∐ F.obj ⟶ colimit F` is the well-ordered union of the
relation subobjects of those stages, each isomorphic to the kernel of the corresponding stage
colimit presentation; the induction hypothesis and Auslander's lemma bound its projective
dimension by `d + n + 1`, giving `d + n + 2` for `colimit F`.

## References

* B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968), 315–322,
  §2, Proposition 2.1, Lemma 2.2, and Theorem 2.3, pp. 320–321.
* I. Berstein, *On the dimension of modules and algebras, IX*, Nagoya Math. J. 13 (1958),
  83–84, for the countable case `n = 0`.
* M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Proposition 3, p. 68.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Cardinal

namespace CategoryTheory

/-! ### Sequential telescopes under exact sequential colimits -/

section SequentialTelescope

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- The successor shift functor `n ↦ n + 1` on `ℕ`. -/
private def natSuccFunctor : ℕ ⥤ ℕ where
  obj n := n + 1
  map f := homOfLE (Nat.add_le_add_right (leOfHom f) 1)

private instance : natSuccFunctor.Final where
  out n :=
    have : Nonempty (StructuredArrow n natSuccFunctor) :=
      ⟨StructuredArrow.mk (Y := n) (homOfLE n.le_succ)⟩
    isConnected_of_zigzag fun X Y ↦ by
      have hX : n ≤ natSuccFunctor.obj X.right := leOfHom X.hom
      let Z : StructuredArrow n natSuccFunctor :=
        StructuredArrow.mk (Y := max X.right Y.right)
          (homOfLE (hX.trans (Nat.add_le_add_right (le_max_left _ _) 1)))
      have f1 : X ⟶ Z := StructuredArrow.homMk (homOfLE (le_max_left _ _))
      have f2 : Y ⟶ Z := StructuredArrow.homMk (homOfLE (le_max_right _ _))
      exact ⟨[Z, Y], .cons_cons (Or.inl ⟨f1⟩) (.cons_cons (Or.inr ⟨f2⟩) (.singleton Y)), rfl⟩

variable [HasColimitsOfShape (Discrete ℕ) 𝒜]

/-- The finite partial coproduct diagram `n ↦ ∐_{i < n} D i`. -/
private noncomputable abbrev finPartialDiagram (D : ℕ ⥤ 𝒜) : ℕ ⥤ 𝒜 where
  obj n := ∐ fun i : Fin n ↦ D.obj i.val
  map {m n} f := Sigma.map' (Fin.castLE (leOfHom f)) fun _ ↦ 𝟙 _
  map_id n := Sigma.hom_ext _ _ fun i ↦ by
    simp only [Sigma.ι_comp_map', Category.id_comp, Category.comp_id]
    rfl
  map_comp {m n k} f g := Sigma.hom_ext _ _ fun i ↦ by
    simp only [Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map', Category.id_comp]
    rfl

/-- Inclusion of the `n`-th finite partial coproduct into `∐ D.obj`. -/
private noncomputable def finPartialIncl (D : ℕ ⥤ 𝒜) (n : ℕ) :
    (finPartialDiagram D).obj n ⟶ ∐ D.obj :=
  Sigma.map' (Fin.val : Fin n → ℕ) fun _ ↦ 𝟙 _

private noncomputable abbrev finPartialCocone (D : ℕ ⥤ 𝒜) : Cocone (finPartialDiagram D) where
  pt := ∐ D.obj
  ι := NatTrans.ofSequence (finPartialIncl D) fun n ↦ Sigma.hom_ext _ _ fun i ↦ by
    simp [finPartialDiagram, finPartialIncl]

private lemma finPartialCocone_ι_app (D : ℕ ⥤ 𝒜) (n : ℕ) :
    (finPartialCocone D).ι.app n = finPartialIncl D n :=
  NatTrans.ofSequence_app (G := (Functor.const ℕ).obj (∐ D.obj)) (finPartialIncl D)
    (fun m ↦ Sigma.hom_ext _ _ fun i ↦ by simp [finPartialDiagram, finPartialIncl]) n

private noncomputable def isColimitFinPartialCocone (D : ℕ ⥤ 𝒜) :
    IsColimit (finPartialCocone D) where
  desc s := Sigma.desc fun k ↦
    Sigma.ι (fun i : Fin (k + 1) ↦ D.obj i.val) (Fin.last k) ≫ s.ι.app (k + 1)
  fac s n := Sigma.hom_ext _ _ fun i ↦ by
    change Sigma.ι (fun j : Fin n ↦ D.obj j.val) i ≫ (finPartialCocone D).ι.app n ≫
        Sigma.desc (fun k ↦
          Sigma.ι (fun j : Fin (k + 1) ↦ D.obj j.val) (Fin.last k) ≫ s.ι.app (k + 1)) = _
    rw [finPartialCocone_ι_app, finPartialIncl, Sigma.ι_comp_map'_assoc,
      Category.id_comp, Sigma.ι_comp_desc]
    have h := s.w (homOfLE (Nat.succ_le_of_lt i.isLt))
    have h' := Sigma.ι (fun j : Fin (i.val + 1) ↦ D.obj j.val) (Fin.last i.val) ≫= h
    have h'' : Sigma.ι (fun j : Fin (i.val + 1) ↦ D.obj j.val) (Fin.last i.val) ≫
        s.ι.app (i.val + 1) = Sigma.ι (fun j : Fin n ↦ D.obj j.val) i ≫ s.ι.app n := by
      have hi : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
      have hs : Sigma.ι (fun j : Fin (i.val + 1) ↦ D.obj j.val) (Fin.last i.val) ≫
          Sigma.map' (Fin.castLE (Nat.succ_le_of_lt i.isLt)) (fun _ ↦ 𝟙 _) ≫ s.ι.app n =
          Sigma.ι (fun j : Fin (i.val + 1) ↦ D.obj j.val) (Fin.last i.val) ≫
            s.ι.app (i.val + 1) := by
        simpa [finPartialDiagram] using h'
      rw [Sigma.ι_comp_map'_assoc, Category.id_comp] at hs
      have hs' := eqToHom (congrArg (fun j : Fin n ↦ D.obj j.val) hi.symm) ≫= hs
      have hι : eqToHom (congrArg (fun j : Fin n ↦ D.obj j.val) hi.symm) ≫
          Sigma.ι (fun j : Fin n ↦ D.obj j.val) (Fin.castLE (Nat.succ_le_of_lt i.isLt)
            (Fin.last i.val)) = Sigma.ι (fun j : Fin n ↦ D.obj j.val) i :=
        Sigma.eqToHom_comp_ι (fun j : Fin n ↦ D.obj j.val) hi.symm
      rw [← Category.assoc, hι] at hs'
      have hlast : eqToHom (congrArg (fun j : Fin n ↦ D.obj j.val) hi.symm) = 𝟙 _ := by simp
      rw [hlast, Category.id_comp] at hs'
      exact hs'.symm
    exact h''
  uniq s m hm := Sigma.hom_ext _ _ fun k ↦ by
    have h := Sigma.ι (fun i : Fin (k + 1) ↦ D.obj i.val) (Fin.last k) ≫= hm (k + 1)
    rw [finPartialCocone_ι_app, finPartialIncl, Sigma.ι_comp_map'_assoc, Category.id_comp] at h
    simpa using h

/-- The component of the truncated telescope map on the `i`-th summand. -/
private noncomputable def finPartialTelescopeComp (D : ℕ ⥤ 𝒜) (n : ℕ) (i : Fin n) :
    D.obj i.val ⟶ (finPartialDiagram D).obj (n + 1) :=
  Sigma.ι (fun j : Fin (n + 1) ↦ D.obj j.val) i.castSucc -
    D.map (homOfLE (show i.castSucc.val ≤ i.succ.val from Nat.le_succ i.val)) ≫
      Sigma.ι (fun j : Fin (n + 1) ↦ D.obj j.val) i.succ

/-- The truncated telescope map `∐_{i < n} D i ⟶ ∐_{i < n+1} D i`. -/
private noncomputable def finPartialTelescope (D : ℕ ⥤ 𝒜) :
    finPartialDiagram D ⟶ natSuccFunctor ⋙ finPartialDiagram D where
  app n := Sigma.desc (finPartialTelescopeComp D n)
  naturality {m n} f := Sigma.hom_ext _ _ fun i ↦ by
    simp only [Functor.comp_map, finPartialDiagram, natSuccFunctor,
      Sigma.ι_comp_map'_assoc, Category.id_comp]
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    simp only [finPartialTelescopeComp, Preadditive.sub_comp, Category.assoc, Sigma.ι_comp_map',
      Category.id_comp]
    rfl

/-- Each truncated telescope map is a split monomorphism. -/
private instance isSplitMono_finPartialTelescope_app (D : ℕ ⥤ 𝒜) (n : ℕ) :
    IsSplitMono ((finPartialTelescope D).app n) := by
  classical
  let r : (∐ fun j : Fin (n + 1) ↦ D.obj j.val) ⟶ ∐ fun j : Fin n ↦ D.obj j.val :=
    Sigma.desc fun i : Fin (n + 1) ↦
      ∑ k : Fin n,
        if h : i.val ≤ k.val then D.map (homOfLE h) ≫ Sigma.ι (fun j : Fin n ↦ D.obj j.val) k
        else 0
  refine IsSplitMono.mk' { retraction := r, id := Sigma.hom_ext _ _ fun i ↦ ?_ }
  change Sigma.ι (fun j : Fin n ↦ D.obj j.val) i ≫
      Sigma.desc (finPartialTelescopeComp D n) ≫ r =
    Sigma.ι (fun j : Fin n ↦ D.obj j.val) i ≫ 𝟙 _
  rw [Category.comp_id, Sigma.ι_comp_desc_assoc, finPartialTelescopeComp, Preadditive.sub_comp,
    Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, Preadditive.comp_sum,
    ← Finset.sum_sub_distrib]
  have hsum :
      ∑ k : Fin n,
        ((if h : i.val ≤ k.val then D.map (homOfLE h) ≫ Sigma.ι (fun j : Fin n ↦ D.obj j.val) k
          else 0) -
        D.map (homOfLE (Nat.le_succ i.val)) ≫
          if h : i.val + 1 ≤ k.val then
            D.map (homOfLE h) ≫ Sigma.ι (fun j : Fin n ↦ D.obj j.val) k
          else 0) =
      ∑ k : Fin n, if k = i then Sigma.ι (fun j : Fin n ↦ D.obj j.val) i else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hlt : k.val < i.val
    · have h1 : ¬ i.val ≤ k.val := by omega
      have h2 : ¬ i.val + 1 ≤ k.val := by omega
      have hne : k ≠ i := fun e ↦ by subst e; omega
      simp [h1, h2, hne]
    · by_cases heq : k = i
      · subst heq
        have h2 : ¬ k.val + 1 ≤ k.val := by omega
        simp [h2, homOfLE_refl]
      · have hgt : i.val + 1 ≤ k.val := by
          have : k.val ≠ i.val := fun e ↦ heq (Fin.ext e)
          omega
        have hle : i.val ≤ k.val := by omega
        simp only [dite_eq_left hle, dite_eq_left hgt, ite_eq_right heq,
          ← Category.assoc, ← D.map_comp, homOfLE_comp, sub_self]
  simpa only [Fin.val_castSucc, Fin.val_succ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using hsum

/-- The telescope map of a sequential diagram is a monomorphism when sequential colimits are
exact. -/
private theorem mono_telescopeMap [HasColimitsOfShape ℕ 𝒜] [HasExactColimitsOfShape ℕ 𝒜]
    (D : ℕ ⥤ 𝒜) : Mono D.telescopeMap := by
  have (n : ℕ) : Mono ((finPartialTelescope D).app n) := inferInstance
  have : Mono (finPartialTelescope D) := NatTrans.mono_of_mono_app _
  have : Mono (colim.map (finPartialTelescope D)) := inferInstance
  let c₁ := isColimitFinPartialCocone D
  let c₂ := (Functor.Final.isColimitWhiskerEquiv natSuccFunctor (finPartialCocone D)).symm c₁
  let e₁ : colimit (finPartialDiagram D) ≅ ∐ D.obj :=
    (colimit.isColimit _).coconePointUniqueUpToIso c₁
  let e₂ : colimit (natSuccFunctor ⋙ finPartialDiagram D) ≅ ∐ D.obj :=
    (colimit.isColimit _).coconePointUniqueUpToIso c₂
  have hcomm : colim.map (finPartialTelescope D) ≫ e₂.hom = e₁.hom ≫ D.telescopeMap := by
    refine colimit.hom_ext fun n ↦ ?_
    rw [← Category.assoc, colimit.ι_map, Category.assoc]
    have h₁ : colimit.ι (finPartialDiagram D) n ≫ e₁.hom = finPartialIncl D n :=
      ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom c₁ n).trans
        (finPartialCocone_ι_app D n)
    have h₂ : colimit.ι (natSuccFunctor ⋙ finPartialDiagram D) n ≫ e₂.hom =
        finPartialIncl D (n + 1) :=
      ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom c₂ n).trans
        (finPartialCocone_ι_app D (n + 1))
    rw [h₂, reassoc_of% h₁]
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    change Sigma.ι (fun j : Fin n ↦ D.obj j.val) i ≫
        Sigma.desc (finPartialTelescopeComp D n) ≫
        Sigma.map' (Fin.val : Fin (n + 1) → ℕ) (fun _ ↦ 𝟙 _) =
      Sigma.ι (fun j : Fin n ↦ D.obj j.val) i ≫
        Sigma.map' (Fin.val : Fin n → ℕ) (fun _ ↦ 𝟙 _) ≫ D.telescopeMap
    simp only [Sigma.ι_comp_desc_assoc, finPartialTelescopeComp, Preadditive.sub_comp,
      Category.assoc, Sigma.ι_comp_map', Category.id_comp, Sigma.ι_comp_map'_assoc,
      Functor.ι_telescopeMap, Fin.val_castSucc, Fin.val_succ]
  have heq : D.telescopeMap = e₁.inv ≫ colim.map (finPartialTelescope D) ≫ e₂.hom := by
    rw [hcomm, Iso.inv_hom_id_assoc]
  rw [heq]
  infer_instance

/-- Helper to transport a cokernel colimit proof across `eqToHom` isomorphisms on the legs. -/
private noncomputable def isColimitCokernelCoforkEqToHom {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : 𝒜}
    {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {h₁ : f₁ ≫ g₁ = 0}
    {f₂ : X₂ ⟶ Y₂} {g₂ : Y₂ ⟶ Z₂} {h₂ : f₂ ≫ g₂ = 0}
    (eX : X₁ = X₂) (eY : Y₁ = Y₂) (eZ : Z₁ = Z₂)
    (hf : f₂ = eqToHom eX.symm ≫ f₁ ≫ eqToHom eY)
    (hg : g₂ = eqToHom eY.symm ≫ g₁ ≫ eqToHom eZ)
    (hc : IsColimit (CokernelCofork.ofπ g₁ h₁)) :
    IsColimit (CokernelCofork.ofπ g₂ h₂) := by
  subst eX eY eZ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg
  subst hf hg
  exact hc

/-- The telescope short complex of a colimit cocone over a sequential diagram is short exact
whenever sequential colimits are exact. -/
theorem Functor.shortExact_telescopeShortComplex_of_exact [HasColimitsOfShape ℕ 𝒜]
    [HasExactColimitsOfShape ℕ 𝒜] (D : ℕ ⥤ 𝒜) {c : Cocone D} (hc : IsColimit c) :
    (D.telescopeShortComplex c).ShortExact := by
  have : Mono (D.telescopeShortComplex c).f := by
    rw [D.telescopeShortComplex_f c]
    have := mono_telescopeMap D
    infer_instance
  let p : ∐ D.obj ⟶ c.pt := Sigma.desc fun i ↦ c.ι.app i
  have hp : D.telescopeMap ≫ p = 0 := Sigma.hom_ext _ _ fun i ↦ by
    simp [p, Preadditive.sub_comp]
  have hcp : IsColimit (CokernelCofork.ofπ p hp) :=
    CokernelCofork.IsColimit.ofπ _ hp
      (fun {Z} q hq ↦
        hc.desc ⟨Z, NatTrans.ofSequence (fun i ↦ Sigma.ι D.obj i ≫ q) fun i ↦ by
          simpa using D.map_comp_ι_comp_of_telescopeMap_comp_eq_zero hq i.le_succ⟩)
      (fun {Z} q hq ↦ Sigma.hom_ext _ _ fun i ↦ by simp [p, hc.fac])
      (fun {Z} q hq m hm ↦ hc.hom_ext fun i ↦ by
        have hi := Sigma.ι D.obj i ≫= hm
        simpa [p] using hi)
  have hdesc_g : (D.telescopeShortComplex c).g =
      eqToHom (D.telescopeShortComplex_X₂ c) ≫ p ≫ eqToHom (D.telescopeShortComplex_X₃ c).symm :=
    D.telescopeShortComplex_g c
  have hg : IsColimit (CokernelCofork.ofπ (D.telescopeShortComplex c).g
      (D.telescopeShortComplex c).zero) :=
    isColimitCokernelCoforkEqToHom
      (D.telescopeShortComplex_X₁ c).symm (D.telescopeShortComplex_X₂ c).symm
      (D.telescopeShortComplex_X₃ c).symm
      (by simpa [Category.assoc] using D.telescopeShortComplex_f c)
      (by simpa [Category.assoc] using hdesc_g) hcp
  have : Epi (D.telescopeShortComplex c).g :=
    have : Epi p := epi_of_isColimit_cofork hcp
    by rw [hdesc_g]; infer_instance
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ hg }

omit [HasColimitsOfShape (Discrete ℕ) 𝒜] in
/-- In an abelian category with enough injectives, an `Ext` class out of a colimit cofan vanishes
whenever its restriction to every summand vanishes. -/
private lemma eq_zero_ext_of_isColimit_cofan [EnoughInjectives 𝒜] {ι : Type*}
    {X : ι → 𝒜} {c : Cofan X} (hc : IsColimit c) (k : ℕ) :
    letI := HasExt.standard 𝒜
    ∀ {Y : 𝒜} (e : Abelian.Ext c.pt Y k),
      (∀ i, (Abelian.Ext.mk₀ (c.inj i)).comp e (zero_add k) = 0) → e = 0 := by
  let := HasExt.standard 𝒜
  induction k with
  | zero =>
    intro Y e he
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply e]
    suffices Abelian.Ext.homEquiv₀ e = 0 by simp [this]
    refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
    have hi := he i
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply e, Abelian.Ext.mk₀_comp_mk₀,
      Abelian.Ext.mk₀_eq_zero_iff] at hi
    simpa using hi
  | succ k ih =>
    intro Y e he
    let S := ShortComplex.cokernelSequence (Injective.ι Y)
    let hS := TauCeti.cokernelSequence_shortExact (Injective.ι Y)
    have : Injective S.X₂ := show Injective (Injective.under Y) from inferInstance
    have hcomp_zero : e.comp (Abelian.Ext.mk₀ S.f) (add_zero (k + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_injective _
    obtain ⟨e', rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ c.pt hS e hcomp_zero rfl
    rcases k with _ | k
    · have hlift (i : ι) : ∃ f : X i ⟶ S.X₂,
          f ≫ S.g = c.inj i ≫ Abelian.Ext.homEquiv₀ e' := by
        have hi : ((Abelian.Ext.mk₀ (c.inj i)).comp e' (zero_add 0)).comp hS.extClass rfl = 0 := by
          rw [Abelian.Ext.comp_assoc _ _ _ (zero_add 0) rfl (zero_add 1)]
          exact he i
        obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ (X i) hS _ rfl hi
        refine ⟨Abelian.Ext.homEquiv₀ x, ?_⟩
        rw [← Abelian.Ext.mk₀_homEquiv₀_apply x, Abelian.Ext.mk₀_comp_mk₀,
          ← Abelian.Ext.mk₀_homEquiv₀_apply e', Abelian.Ext.mk₀_comp_mk₀] at hx
        exact (Abelian.Ext.mk₀_bijective (X i) _).1 hx
      choose f hf using hlift
      have heq : Abelian.Ext.homEquiv₀ e' = Cofan.IsColimit.desc hc f ≫ S.g :=
        Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by
          rw [← Category.assoc, Cofan.IsColimit.fac, hf i]
      rw [← Abelian.Ext.mk₀_homEquiv₀_apply e', heq, ← Abelian.Ext.mk₀_comp_mk₀,
        Abelian.Ext.comp_assoc _ _ _ (add_zero 0) rfl (add_zero 1), hS.comp_extClass,
        Abelian.Ext.comp_zero]
      rfl
    · have he'_zero (i : ι) : (Abelian.Ext.mk₀ (c.inj i)).comp e' (zero_add (k + 1)) = 0 := by
        have hi : ((Abelian.Ext.mk₀ (c.inj i)).comp e' (zero_add (k + 1))).comp
            hS.extClass rfl = 0 := by
          rw [Abelian.Ext.comp_assoc _ _ _ (zero_add (k + 1)) rfl (zero_add (k + 2))]
          exact he i
        obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ (X i) hS _ rfl hi
        rw [Abelian.Ext.eq_zero_of_injective x, Abelian.Ext.zero_comp] at hx
        exact hx.symm
      rw [ih e' he'_zero, Abelian.Ext.zero_comp]
      rfl

omit [HasColimitsOfShape (Discrete ℕ) 𝒜] in
/-- In an abelian category with enough injectives, the point of a colimit cofan of objects of
projective dimension `< n` has projective dimension `< n`. -/
private lemma hasProjectiveDimensionLT_of_isColimit_cofan_of_enoughInjectives
    [EnoughInjectives 𝒜] {ι : Type*} {X : ι → 𝒜} {c : Cofan X} (hc : IsColimit c)
    (n : ℕ) (h : ∀ i, HasProjectiveDimensionLT (X i) n) : HasProjectiveDimensionLT c.pt n := by
  let := HasExt.standard 𝒜
  refine (hasProjectiveDimensionLT_iff c.pt n).2 fun k hk Y e ↦ ?_
  refine eq_zero_ext_of_isColimit_cofan hc k e fun i ↦ ?_
  have := h i
  exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ n hk

/-- If sequential colimits are exact in an abelian category with enough injectives, then the
colimit of a sequential diagram of objects of projective dimension `< n` has projective dimension
`< n + 1`. -/
theorem hasProjectiveDimensionLT_succ_of_isColimit_nat [EnoughInjectives 𝒜]
    [HasColimitsOfShape ℕ 𝒜] [HasExactColimitsOfShape ℕ 𝒜] (D : ℕ ⥤ 𝒜) {c : Cocone D}
    (hc : IsColimit c) (n : ℕ) (h : ∀ i, HasProjectiveDimensionLT (D.obj i) n) :
    HasProjectiveDimensionLT c.pt (n + 1) := by
  have hS := D.shortExact_telescopeShortComplex_of_exact hc
  have hcop : HasProjectiveDimensionLT (∐ D.obj) n :=
    hasProjectiveDimensionLT_of_isColimit_cofan_of_enoughInjectives (coproductIsCoproduct D.obj) n h
  rw [← D.telescopeShortComplex_X₃ c]
  exact hS.hasProjectiveDimensionLT_X₃ n
    (D.telescopeShortComplex_X₁ c ▸ hcop)
    (D.telescopeShortComplex_X₂ c ▸ hasProjectiveDimensionLT_of_ge (∐ D.obj) n (n + 1) n.le_succ)

end SequentialTelescope

/-! ### Canonical colimit presentations and Osofsky's bound -/

namespace IsGrothendieckAbelian

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{w} 𝒜]

/-- Equivalence between `ULift.{w} ℕ` and `ℕ`. -/
private def uliftNatEquiv : ULift.{w} ℕ ≌ ℕ where
  functor := { obj n := n.down, map f := homOfLE f.down.down }
  inverse := { obj n := ULift.up n, map {x y} f := ULift.up (PLift.up (leOfHom (X := ℕ) f)) }
  unitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
  counitIso := NatIso.ofComponents fun _ ↦ Iso.refl _

private theorem hasColimitsOfShape_nat : HasColimitsOfShape ℕ 𝒜 :=
  let e : ULift.{w} ℕ ≌ ℕ := uliftNatEquiv
  have : IsFiltered (ULift.{w} ℕ) := IsFiltered.of_equivalence e.symm
  hasColimitsOfShape_of_equivalence e

private theorem hasColimitsOfShape_discrete_nat : HasColimitsOfShape (Discrete ℕ) 𝒜 :=
  let e : Discrete (ULift.{w} ℕ) ≌ Discrete ℕ := Discrete.equivalence Equiv.ulift
  hasColimitsOfShape_of_equivalence e

private theorem hasExactColimitsOfShape_nat :
    haveI : HasColimitsOfShape ℕ 𝒜 := hasColimitsOfShape_nat
    HasExactColimitsOfShape ℕ 𝒜 := by
  let e : ULift.{w} ℕ ≌ ℕ := uliftNatEquiv
  have : IsFiltered (ULift.{w} ℕ) := IsFiltered.of_equivalence e.symm
  exact HasExactColimitsOfShape.of_domain_equivalence (C := 𝒜) e

section SubobjectHelpers

omit [IsGrothendieckAbelian.{w} 𝒜] in
/-- Pushing an image subobject forward along a monomorphism gives the image of the composite. -/
private lemma map_imageSubobject {X Y Z : 𝒜} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    (Subobject.map g).obj (imageSubobject f) = imageSubobject (f ≫ g) := by
  have h1 : (Subobject.map g).obj (imageSubobject f) = Subobject.mk (image.ι f ≫ g) :=
    Subobject.map_mk (image.ι f) g
  have h2 : imageSubobject (f ≫ g) = Subobject.mk (image.ι (f ≫ g)) := rfl
  rw [h1, h2]
  let l : image (f ≫ g) ⟶ image f :=
    image.lift { I := image f, m := image.ι f ≫ g, e := factorThruImage f, fac := by simp }
  have hl_m : l ≫ (image.ι f ≫ g) = image.ι (f ≫ g) := image.lift_fac _
  have hl_e : factorThruImage (f ≫ g) ≫ l = factorThruImage f := by
    rw [← cancel_mono (image.ι f ≫ g), Category.assoc, hl_m, image.fac, ← Category.assoc,
      image.fac]
  have : Mono l := mono_of_mono_fac hl_m
  have : Epi l := epi_of_epi_fac hl_e
  have : IsIso l := isIso_of_mono_of_epi l
  exact Subobject.mk_eq_mk_of_comm _ _ (asIso l).symm (by simp [← hl_m])

/-- `Subobject.map` along a monomorphism preserves arbitrary suprema. -/
private lemma map_iSup {Y Z : 𝒜} (g : Y ⟶ Z) [Mono g] {ι : Type*} (S : ι → Subobject Y) :
    (Subobject.map g).obj (⨆ i, S i) = ⨆ i, (Subobject.map g).obj (S i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ (Subobject.map g).monotone (le_iSup S i))
  have hle : ⨆ i, S i ≤ (Subobject.pullback g).obj (⨆ i, (Subobject.map g).obj (S i)) :=
    iSup_le fun i ↦ leOfHom (((Subobject.mapPullbackAdj g).homEquiv _ _)
      (homOfLE (le_iSup (fun j ↦ (Subobject.map g).obj (S j)) i)))
  exact leOfHom (((Subobject.mapPullbackAdj g).homEquiv _ _).symm (homOfLE hle))

/-- Coercing an `iSup` inside `Set.Iic R` yields the ambient `iSup`. -/
private lemma coe_iSup_Iic {X : 𝒜} (R : Subobject X) {ι : Type*} (S : ι → Set.Iic R) :
    ((⨆ i, S i : Set.Iic R) : Subobject X) = ⨆ i, (S i : Subobject X) := by
  refine le_antisymm ?_ ?_
  · have hle : (⨆ i, (S i : Subobject X)) ≤ R := iSup_le fun i ↦ (S i).property
    have : ⨆ i, S i ≤ ⟨⨆ i, (S i : Subobject X), hle⟩ :=
      iSup_le fun i ↦ Subtype.mk_le_mk.2 (le_iSup (fun j ↦ (S j : Subobject X)) i)
    exact Subtype.mk_le_mk.1 this
  · exact iSup_le fun i ↦ Subtype.mk_le_mk.1 (le_iSup S i)

end SubobjectHelpers

section Presentation

variable {J : Type w} [SmallCategory J] (F : J ⥤ 𝒜)

/-- The relation morphism associated to an arrow `α` of `Jᵒᵖ` (corresponding to `α.hom.unop` in
`J`): `ι(src) - F(f) ≫ ι(tgt) : F(src) ⟶ ∐ F.obj`. -/
private noncomputable def rel (α : Arrow Jᵒᵖ) : F.obj α.right.unop ⟶ ∐ F.obj :=
  Sigma.ι F.obj α.right.unop - F.map α.hom.unop ≫ Sigma.ι F.obj α.left.unop

/-- The subobject of `∐ F.obj` generated by the relations belonging to `S : Set (Arrow Jᵒᵖ)`. -/
private noncomputable def relSubobject (S : Set (Arrow Jᵒᵖ)) : Subobject (∐ F.obj) :=
  ⨆ α : S, imageSubobject (rel F α.val)

private lemma relSubobject_mono {S T : Set (Arrow Jᵒᵖ)} (h : S ⊆ T) :
    relSubobject F S ≤ relSubobject F T :=
  iSup_le fun α ↦ le_iSup (fun β : T ↦ imageSubobject (rel F β.val)) ⟨α.val, h α.property⟩

@[simp]
private lemma relSubobject_empty : relSubobject F ∅ = ⊥ := by
  simp [relSubobject]

private lemma relSubobject_iUnion {ι : Type*} (S : ι → Set (Arrow Jᵒᵖ)) :
    relSubobject F (⋃ i, S i) = ⨆ i, relSubobject F (S i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ relSubobject_mono F (Set.subset_iUnion S i))
  refine iSup_le fun α ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 α.property
  exact (le_iSup (fun β : S i ↦ imageSubobject (rel F β.val)) ⟨α.val, hi⟩).trans
    (le_iSup (fun i ↦ relSubobject F (S i)) i)

private lemma relSubobject_biUnion {ι : Type*} (p : ι → Prop) (S : ι → Set (Arrow Jᵒᵖ)) :
    relSubobject F (⋃ (i) (_ : p i), S i) = ⨆ (i) (_ : p i), relSubobject F (S i) := by
  rw [relSubobject_iUnion]
  refine iSup_congr fun i ↦ ?_
  by_cases h : p i <;> simp [h]

/-- The canonical presentation `∐ F.obj ⧸ relSubobject F univ ≅ colimit F`. -/
private noncomputable def cokernelRelSubobjectUnivIso :
    cokernel (relSubobject F Set.univ).arrow ≅ colimit F := by
  let p : ∐ F.obj ⟶ colimit F := Sigma.desc (colimit.ι F)
  have hrel (α : Arrow Jᵒᵖ) : rel F α ≫ p = 0 := by
    simp [rel, p, Preadditive.sub_comp]
  have hp : (relSubobject F Set.univ).arrow ≫ p = 0 := by
    have hle : relSubobject F Set.univ ≤ kernelSubobject p :=
      iSup_le fun α ↦ imageSubobject_le_mk _ _
        (kernel.lift p (rel F α.val) (hrel α.val)) (by simp)
    exact (kernelSubobject_factors_iff _ _).1
      (Subobject.factors_of_le _ hle (Subobject.factors_self _))
  have hcp : IsColimit (CokernelCofork.ofπ p hp) :=
    CokernelCofork.IsColimit.ofπ _ hp
      (fun {Z} q hq ↦
        have hrelq (α : Arrow Jᵒᵖ) : rel F α ≫ q = 0 := by
          have hle : imageSubobject (rel F α) ≤ kernelSubobject q :=
            (le_iSup (fun β : (Set.univ : Set (Arrow Jᵒᵖ)) ↦ imageSubobject (rel F β.val))
              ⟨α, Set.mem_univ α⟩).trans
              (Subobject.le_of_factors ((kernelSubobject_factors_iff _ _).2 hq))
          exact (kernelSubobject_factors_iff _ _).1
            (Subobject.factors_of_le _ hle (by
              simpa using imageSubobject_factors_comp_self (rel F α) (𝟙 _)))
        colimit.desc F
          { pt := Z
            ι := { app j := Sigma.ι F.obj j ≫ q
                   naturality {j k} f := by
                     have h := hrelq (Arrow.mk f.op)
                     dsimp only [rel, Arrow.mk_right, Arrow.mk_left, Arrow.mk_hom] at h
                     simp only [Preadditive.sub_comp, Category.assoc, sub_eq_zero] at h
                     simpa using h.symm } })
      (fun {Z} q hq ↦ Sigma.hom_ext _ _ fun j ↦ by simp [p])
      (fun {Z} q hq m hm ↦ colimit.hom_ext fun j ↦ by
        have hj := Sigma.ι F.obj j ≫= hm
        simpa [p] using hj)
  exact (cokernelIsCokernel (relSubobject F Set.univ).arrow).coconePointUniqueUpToIso hcp

/-- The inclusion of the filtered subcategory `(S.CofilteredArrowClosureCat)ᵒᵖ` into `J`. -/
private abbrev stageIncl [IsFiltered J] (S : Set (Arrow Jᵒᵖ)) :
    (S.CofilteredArrowClosureCat)ᵒᵖ ⥤ J where
  obj X := X.unop.obj.obj.unop
  map f := f.unop.hom.hom.unop

/-- Mapping `relSubobject (stageIncl S ⋙ F) univ` along the coproduct inclusion recovers
`relSubobject F S` when `S` is closed under the cofiltered arrow operations. -/
private lemma map_relSubobject_univ [IsFiltered J] {S : Set (Arrow Jᵒᵖ)}
    (hS : S.cofilteredArrowClosure = S)
    (inc : (∐ fun X : (S.CofilteredArrowClosureCat)ᵒᵖ ↦ F.obj ((stageIncl S).obj X)) ⟶
        ∐ F.obj)
    (hinc : inc = Sigma.map' (fun X ↦ (stageIncl S).obj X) fun _ ↦ 𝟙 _) [Mono inc] :
    (Subobject.map inc).obj (relSubobject (stageIncl S ⋙ F) Set.univ) = relSubobject F S := by
  subst hinc
  rw [relSubobject, map_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun β ↦ ?_
    rw [map_imageSubobject]
    have hβ : Arrow.mk (S.cofilteredArrowClosureι.map β.val.hom.unop.unop) ∈ S :=
      Set.mem_of_mem_of_subset (Set.arrow_mk_map_cofilteredArrowClosureι_mem _) hS.subset
    have hrel : rel (stageIncl S ⋙ F) β.val ≫
        Sigma.map' (fun X : (S.CofilteredArrowClosureCat)ᵒᵖ ↦ (stageIncl S).obj X)
          (fun X ↦ 𝟙 (F.obj ((stageIncl S).obj X))) =
        rel F (Arrow.mk (S.cofilteredArrowClosureι.map β.val.hom.unop.unop)) := by
      simp [rel, stageIncl, Preadditive.sub_comp]
    rw [hrel]
    exact le_iSup (fun α : S ↦ imageSubobject (rel F α.val)) ⟨_, hβ⟩
  · refine iSup_le fun α ↦ ?_
    have hα : α.val ∈ S.cofilteredArrowClosure := hS.symm ▸ α.property
    let X : S.CofilteredArrowClosureCat :=
      Set.CofilteredArrowClosureCat.mk α.val.left (Set.id_left_mem_cofilteredArrowClosure hα)
    let Y : S.CofilteredArrowClosureCat :=
      Set.CofilteredArrowClosureCat.mk α.val.right (Set.id_right_mem_cofilteredArrowClosure hα)
    let fα : X ⟶ Y := Set.CofilteredArrowClosureCat.homMk α.val.hom
      ((Arrow.mk_eq α.val).symm ▸ hα)
    let β : Arrow ((S.CofilteredArrowClosureCat)ᵒᵖ)ᵒᵖ :=
      Arrow.mk (X := op (op X)) (Y := op (op Y)) fα.op.op
    have hrel : rel (stageIncl S ⋙ F) β ≫
        Sigma.map' (fun X : (S.CofilteredArrowClosureCat)ᵒᵖ ↦ (stageIncl S).obj X)
          (fun X ↦ 𝟙 (F.obj ((stageIncl S).obj X))) =
        rel F α.val := by
      simp [rel, stageIncl, β, fα, X, Y, Preadditive.sub_comp]
    have hle := le_iSup (fun γ : (Set.univ : Set (Arrow ((S.CofilteredArrowClosureCat)ᵒᵖ)ᵒᵖ)) ↦
      (Subobject.map (Sigma.map' (fun X : (S.CofilteredArrowClosureCat)ᵒᵖ ↦ (stageIncl S).obj X)
        (fun X ↦ 𝟙 (F.obj ((stageIncl S).obj X))))).obj
        (imageSubobject (rel (stageIncl S ⋙ F) γ.val))) ⟨β, Set.mem_univ β⟩
    rw [map_imageSubobject, hrel] at hle
    exact hle

/-- A short exact sequence realizing `relSubobject F S` as the kernel of the presentation of the
colimit of `F` over the filtered subcategory spanned by a closed `S : Set (Arrow Jᵒᵖ)`. -/
private theorem shortExact_relSubobject_closed [IsFiltered J] {S : Set (Arrow Jᵒᵖ)}
    (hS : S.cofilteredArrowClosure = S) :
    ∃ (f : (relSubobject F S : 𝒜) ⟶ ∐ fun X : (S.CofilteredArrowClosureCat)ᵒᵖ ↦
          F.obj ((stageIncl S).obj X))
      (g : (∐ fun X : (S.CofilteredArrowClosureCat)ᵒᵖ ↦ F.obj ((stageIncl S).obj X)) ⟶
          colimit (stageIncl S ⋙ F))
      (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact := by
  let K := (S.CofilteredArrowClosureCat)ᵒᵖ
  let ιK := stageIncl S
  let inc : (∐ fun X : K ↦ F.obj (ιK.obj X)) ⟶ ∐ F.obj := Sigma.map' (fun X ↦ ιK.obj X) fun _ ↦ 𝟙 _
  have : IsSplitMono inc := TauCeti.isSplitMono_sigmaMap' F.obj _ fun X Y h ↦
    Opposite.unop_injective (WideSubcategory.ext
      (ObjectProperty.FullSubcategory.ext (Opposite.unop_injective h)))
  have hmap_eq : (Subobject.map inc).obj (relSubobject (ιK ⋙ F) Set.univ) = relSubobject F S :=
    map_relSubobject_univ F hS inc rfl
  let eR : (relSubobject F S : 𝒜) ≅ (relSubobject (ιK ⋙ F) Set.univ : 𝒜) :=
    Subobject.isoOfEq _ _ (hmap_eq.symm.trans (by
        conv_lhs => rw [← Subobject.mk_arrow (relSubobject (ιK ⋙ F) Set.univ)]
        exact Subobject.map_mk (relSubobject (ιK ⋙ F) Set.univ).arrow inc)) ≪≫
      Subobject.underlyingIso ((relSubobject (ιK ⋙ F) Set.univ).arrow ≫ inc)
  let eC := cokernelRelSubobjectUnivIso (ιK ⋙ F)
  let hS₀ := TauCeti.cokernelSequence_shortExact (relSubobject (ιK ⋙ F) Set.univ).arrow
  refine ⟨eR.hom ≫ (relSubobject (ιK ⋙ F) Set.univ).arrow,
    cokernel.π (relSubobject (ιK ⋙ F) Set.univ).arrow ≫ eC.hom,
    by simp, ShortComplex.shortExact_of_iso ?_ hS₀⟩
  exact ShortComplex.isoMk eR.symm (Iso.refl _) eC
    (by simp [ShortComplex.cokernelSequence]) (by simp [ShortComplex.cokernelSequence])

end Presentation

section OsofskyBound

/-- Helper for the induction step of Osofsky's bound: bound the projective dimension of the
relation subobject attached to a closed set of arrows of cardinality at most `ℵₙ`. -/
private theorem hasProjectiveDimensionLE_relSubobject_of_closed
    {J : Type w} [SmallCategory J] [IsFiltered J] (F : J ⥤ 𝒜)
    {n d : ℕ} (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d)
    (ih : ∀ {J' : Type w} [SmallCategory J'] [IsFiltered J']
      (_ : #(Arrow J') ≤ Cardinal.aleph.{w} n) (F' : J' ⥤ 𝒜)
      (_ : ∀ j, HasProjectiveDimensionLE (F'.obj j) d),
      HasProjectiveDimensionLE (colimit F') (d + n + 1))
    {S : Set (Arrow Jᵒᵖ)} (hS : S.cofilteredArrowClosure = S)
    (hcard : #S ≤ Cardinal.aleph.{w} n) :
    HasProjectiveDimensionLE (relSubobject F S : 𝒜) (d + n) := by
  by_cases hne : S.Nonempty
  · have : IsCofiltered S.CofilteredArrowClosureCat :=
      Set.isCofiltered_cofilteredArrowClosureCat hne
    have : IsFiltered (S.CofilteredArrowClosureCat)ᵒᵖ := inferInstance
    have hArrow : #(Arrow (S.CofilteredArrowClosureCat)ᵒᵖ) ≤ Cardinal.aleph.{w} n := by
      rw [Cardinal.mk_congr (Arrow.opEquiv S.CofilteredArrowClosureCat)]
      exact (Set.mk_arrow_cofilteredArrowClosureCat_le S).trans
        (max_le (aleph0_le_aleph _) hcard)
    have hcol := ih hArrow (stageIncl S ⋙ F) fun X ↦ hF _
    have hcop : HasProjectiveDimensionLT
        (∐ fun X : (S.CofilteredArrowClosureCat)ᵒᵖ ↦ F.obj ((stageIncl S).obj X)) (d + n + 1) :=
      hasProjectiveDimensionLT_of_isColimit_cofan_of_enoughInjectives (coproductIsCoproduct _)
        (d + n + 1) fun X ↦
          hasProjectiveDimensionLT_of_ge (F.obj ((stageIncl S).obj X)) (d + 1) (d + n + 1)
            (by omega)
    obtain ⟨f, g, h, hS⟩ := shortExact_relSubobject_closed F hS
    exact hS.hasProjectiveDimensionLT_X₁ (d + n + 1) hcop hcol
  · have hbot : relSubobject F S = ⊥ := by
      rw [Set.not_nonempty_iff_eq_empty.1 hne, relSubobject_empty]
    have hzero : IsZero (relSubobject F S : 𝒜) :=
      (isZero_zero 𝒜).of_iso (Subobject.isoOfEq _ _ hbot ≪≫ Subobject.botCoeIsoZero)
    have := hzero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 (d + n + 1) (Nat.zero_le _)

/-- Stage quotient bound for the well-ordered filtration of `relSubobject F Set.univ`. -/
private theorem hasProjectiveDimensionLE_stageQuotient
    {J : Type w} [SmallCategory J] [IsFiltered J] (F : J ⥤ 𝒜)
    {ι : Type w} [LinearOrder ι] {n d : ℕ}
    (E : ι → Set (Arrow Jᵒᵖ)) (hE_mono : Monotone E)
    (hE_closed : ∀ a, (E a).cofilteredArrowClosure = E a)
    (hE_card : ∀ a, #(E a) ≤ Cardinal.aleph.{w} n)
    (hU_closed : ∀ a, (⋃ (b) (_ : b < a), E b).cofilteredArrowClosure = ⋃ (b) (_ : b < a), E b)
    (hU_card : ∀ a, #(⋃ (b) (_ : b < a), E b) ≤ Cardinal.aleph.{w} n)
    (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d)
    (ih : ∀ {J' : Type w} [SmallCategory J'] [IsFiltered J']
      (_ : #(Arrow J') ≤ Cardinal.aleph.{w} n) (F' : J' ⥤ 𝒜)
      (_ : ∀ j, HasProjectiveDimensionLE (F'.obj j) d),
      HasProjectiveDimensionLE (colimit F') (d + n + 1))
    (a : ι) :
    let R := relSubobject F Set.univ
    let A (x : ι) : Subobject (R : 𝒜) :=
      (Subobject.subobjectOrderIso R).symm
        ⟨relSubobject F (E x), relSubobject_mono F (Set.subset_univ _)⟩
    have hA_mono : Monotone A := fun _ _ h ↦
      (Subobject.subobjectOrderIso R).symm.monotone
        (Subtype.mk_le_mk.2 (relSubobject_mono F (hE_mono h)))
    HasProjectiveDimensionLE
      (cokernel (Subobject.ofLE (⨆ (b) (_ : b < a), A b) (A a)
        (iSup₂_le fun _ hb ↦ hA_mono hb.le))) (d + n + 1) := by
  intro R A hA_mono
  let Ua := ⋃ (b) (_ : b < a), E b
  have hEa_pd : HasProjectiveDimensionLE (relSubobject F (E a) : 𝒜) (d + n) :=
    hasProjectiveDimensionLE_relSubobject_of_closed F hF ih (hE_closed a) (hE_card a)
  have hUa_pd : HasProjectiveDimensionLE (relSubobject F Ua : 𝒜) (d + n) :=
    hasProjectiveDimensionLE_relSubobject_of_closed F hF ih (hU_closed a) (hU_card a)
  have eAa : ((A a) : 𝒜) ≅ (relSubobject F (E a) : 𝒜) :=
    Subobject.underlyingIso (Subobject.ofLE (relSubobject F (E a)) R _)
  let B := ⨆ (b) (_ : b < a), A b
  have hsup_eq : (Subobject.subobjectOrderIso R B : Subobject (∐ F.obj)) = relSubobject F Ua := by
    rw [OrderIso.map_iSup, coe_iSup_Iic]
    simp only [OrderIso.map_iSup, A, OrderIso.apply_symm_apply]
    rw [show (⨆ i, ((⨆ (_ : i < a),
        (⟨relSubobject F (E i), relSubobject_mono F (Set.subset_univ _)⟩ : Set.Iic R) :
        Set.Iic R) : Subobject (∐ F.obj))) = ⨆ (i) (_ : i < a), relSubobject F (E i) by
      refine iSup_congr fun i ↦ ?_
      by_cases hi : i < a <;> simp [hi]]
    exact (relSubobject_biUnion F (· < a) E).symm
  have eUa : (B : 𝒜) ≅ (relSubobject F Ua : 𝒜) :=
    Subobject.isoOfEq B (Subobject.mk (Subobject.ofLE
        (Subobject.subobjectOrderIso R B).val R (Subobject.subobjectOrderIso R B).property))
        ((Subobject.subobjectOrderIso R).symm_apply_apply B).symm ≪≫
      Subobject.underlyingIso
        (Subobject.ofLE (Subobject.subobjectOrderIso R B).val R
          (Subobject.subobjectOrderIso R B).property) ≪≫
      Subobject.isoOfEq _ _ hsup_eq
  have h1 : HasProjectiveDimensionLT (B : 𝒜) (d + n + 1) :=
    hasProjectiveDimensionLT_of_iso eUa.symm (d + n + 1)
  have hEa_lt : HasProjectiveDimensionLT (relSubobject F (E a) : 𝒜) (d + n + 2) :=
    hasProjectiveDimensionLT_of_ge _ (d + n + 1) (d + n + 2) (by omega)
  have h2 : HasProjectiveDimensionLT ((A a) : 𝒜) (d + n + 2) :=
    hasProjectiveDimensionLT_of_iso eAa.symm (d + n + 2)
  exact (TauCeti.cokernelSequence_shortExact _).hasProjectiveDimensionLT_X₃ (d + n + 1) h1 h2

/-- Cover the arrows of `Jᵒᵖ` by a well-ordered chain of closed sets of size at most `ℵₙ`,
whose strict lower unions are again closed and of size at most `ℵₙ`. -/
private theorem exists_closed_cover_of_mk_arrow_le_aleph
    {J : Type w} [SmallCategory J] [IsFiltered J] {n : ℕ}
    (hJ : #(Arrow J) ≤ Cardinal.aleph.{w} (n + 1)) :
    ∃ (E : (#(Arrow J)).ord.ToType → Set (Arrow Jᵒᵖ)),
      Monotone E ∧
      (∀ a, (E a).cofilteredArrowClosure = E a) ∧
      (⋃ a, E a) = Set.univ ∧
      (∀ a, #(E a) ≤ Cardinal.aleph.{w} n) ∧
      (∀ a, (⋃ (b) (_ : b < a), E b).cofilteredArrowClosure = ⋃ (b) (_ : b < a), E b) ∧
      (∀ a, #(⋃ (b) (_ : b < a), E b) ≤ Cardinal.aleph.{w} n) := by
  let ι := (#(Arrow J)).ord.ToType
  have hcard_op : #(Arrow Jᵒᵖ) = #(Arrow J) := Cardinal.mk_congr (Arrow.opEquiv J)
  obtain ⟨e⟩ : Nonempty (ι ≃ Arrow Jᵒᵖ) :=
    Cardinal.eq.1 ((Cardinal.mk_ord_toType #(Arrow J)).trans hcard_op.symm)
  let E (a : ι) : Set (Arrow Jᵒᵖ) :=
    (TauCeti.Cofiltered.ordinalAssembly e a).cofilteredArrowClosure
  have hE_mono : Monotone E := fun _ _ h ↦
    Set.cofilteredArrowClosure_mono ((TauCeti.Cofiltered.ordinalAssembly e).apply_mono le_rfl h)
  have hIio (a : ι) : #(Set.Iio a) ≤ Cardinal.aleph.{w} n := by
    have hlt := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType] at hlt
    rw [← Order.lt_succ_iff, Cardinal.succ_aleph, ← Nat.cast_succ]
    exact hlt.trans_le hJ
  have hE_card (a : ι) : #(E a) ≤ Cardinal.aleph.{w} n := by
    have hgen : #(TauCeti.Cofiltered.ordinalAssembly e a) ≤ Cardinal.aleph.{w} n := by
      rw [TauCeti.Cofiltered.ordinalAssembly_apply]
      exact Cardinal.mk_image_le.trans
        ((Cardinal.mk_Iic_le_max_aleph0_mk_Iio a).trans (max_le (aleph0_le_aleph _) (hIio a)))
    exact (Set.mk_cofilteredArrowClosure_le _).trans (max_le (aleph0_le_aleph _) hgen)
  refine ⟨E, hE_mono, fun a ↦ Set.cofilteredArrowClosure_idem _,
    Set.eq_univ_of_forall fun α ↦ Set.mem_iUnion.2
      (TauCeti.Cofiltered.exists_mem_cofilteredArrowClosure_ordinalAssembly e e.surjective α),
    hE_card, fun a ↦ ?_, fun a ↦ ?_⟩
  · have hUeq : (⋃ (b) (_ : b < a), E b) = ⋃ b : Set.Iio a,
        (TauCeti.Cofiltered.ordinalAssembly e b.val).cofilteredArrowClosure := by
      ext x; simp [E]
    rw [hUeq]
    exact Set.cofilteredArrowClosure_iUnion_eq_iUnion fun i j ↦
      ⟨⟨max i.val j.val, Set.mem_Iio.2 (max_lt i.property j.property)⟩,
        hE_mono (le_max_left _ _), hE_mono (le_max_right _ _)⟩
  · have hUeq : (⋃ (b) (_ : b < a), E b) = ⋃ b : Set.Iio a, E b.val := by ext x; simp
    rw [hUeq]
    exact (Cardinal.mk_iUnion_le _).trans
      (Cardinal.mul_le_of_le (aleph0_le_aleph _) (hIio a) (ciSup_le' fun b ↦ hE_card b.val))

/-- Induction step for Osofsky's theorem when `ℵₙ < #(Arrow J) ≤ ℵₙ₊₁`. -/
private theorem hasProjectiveDimensionLE_colimit_of_succ
    {J : Type w} [SmallCategory J] [IsFiltered J]
    {n d : ℕ} (hJ : #(Arrow J) ≤ Cardinal.aleph.{w} (n + 1))
    (F : J ⥤ 𝒜) (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d)
    (ih : ∀ {J' : Type w} [SmallCategory J'] [IsFiltered J']
      (_ : #(Arrow J') ≤ Cardinal.aleph.{w} n) (F' : J' ⥤ 𝒜)
      (_ : ∀ j, HasProjectiveDimensionLE (F'.obj j) d),
      HasProjectiveDimensionLE (colimit F') (d + n + 1)) :
    HasProjectiveDimensionLE (colimit F) (d + (n + 1) + 1) := by
  obtain ⟨E, hE_mono, hE_closed, hE_union, hE_card, hU_closed, hU_card⟩ :=
    exists_closed_cover_of_mk_arrow_le_aleph hJ
  let R := relSubobject F Set.univ
  let A (a : (#(Arrow J)).ord.ToType) : Subobject (R : 𝒜) :=
    (Subobject.subobjectOrderIso R).symm
      ⟨relSubobject F (E a), relSubobject_mono F (Set.subset_univ _)⟩
  have hA_mono : Monotone A := fun _ _ h ↦
    (Subobject.subobjectOrderIso R).symm.monotone
      (Subtype.mk_le_mk.2 (relSubobject_mono F (hE_mono h)))
  have hA_top : ⨆ a, A a = ⊤ := by
    apply (Subobject.subobjectOrderIso R).injective
    rw [map_top]
    refine Subtype.ext ?_
    rw [show ((Subobject.subobjectOrderIso R) (⨆ a, A a) : Subobject (∐ F.obj)) =
        ⨆ a, relSubobject F (E a) by rw [OrderIso.map_iSup, coe_iSup_Iic]; simp [A],
      ← relSubobject_iUnion, hE_union]
    rfl
  have hR_pd : HasProjectiveDimensionLE (R : 𝒜) (d + n + 1) :=
    hasProjectiveDimensionLE_of_iSup_eq_top A hA_mono hA_top fun a ↦
      hasProjectiveDimensionLE_stageQuotient F E hE_mono hE_closed hE_card hU_closed hU_card hF ih a
  have hcop : HasProjectiveDimensionLT (∐ F.obj) (d + (n + 1) + 2) :=
    hasProjectiveDimensionLT_of_isColimit_cofan_of_enoughInjectives (coproductIsCoproduct F.obj)
      (d + (n + 1) + 2) fun j ↦
        hasProjectiveDimensionLT_of_ge (F.obj j) (d + 1) (d + (n + 1) + 2) (by omega)
  have hcok : HasProjectiveDimensionLE (cokernel R.arrow) (d + (n + 1) + 1) :=
    (TauCeti.cokernelSequence_shortExact R.arrow).hasProjectiveDimensionLT_X₃
      (d + (n + 1) + 1) hR_pd hcop
  exact hasProjectiveDimensionLT_of_iso (cokernelRelSubobjectUnivIso F) (d + (n + 1) + 2)

/-- Core filtered case of Osofsky's theorem. -/
private theorem hasProjectiveDimensionLE_colimit_of_filtered
    {J : Type w} [SmallCategory J] [IsFiltered J]
    (n d : ℕ) (hJ : #(Arrow J) ≤ Cardinal.aleph.{w} n)
    (F : J ⥤ 𝒜) (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d) :
    HasProjectiveDimensionLE (colimit F) (d + n + 1) := by
  induction n generalizing J F with
  | zero =>
    have := hasColimitsOfShape_nat (𝒜 := 𝒜)
    have := hasExactColimitsOfShape_nat (𝒜 := 𝒜)
    have : Countable (Arrow J) :=
      Cardinal.mk_le_aleph0_iff.1 (by simpa only [Nat.cast_zero, aleph_zero] using hJ)
    have : CountableCategory J := (TauCeti.countable_arrow_iff J).1 inferInstance
    obtain ⟨G, hG⟩ := TauCeti.IsFiltered.exists_final_nat J
    have hseq : HasProjectiveDimensionLE (colimit (G ⋙ F)) (d + 1) :=
      hasProjectiveDimensionLT_succ_of_isColimit_nat (G ⋙ F) (colimit.isColimit _) (d + 1)
        fun i ↦ hF (G.obj i)
    exact hasProjectiveDimensionLT_of_iso (Functor.Final.colimitIso G F) (d + 0 + 2)
  | succ n ih =>
    by_cases hle : #(Arrow J) ≤ Cardinal.aleph.{w} n
    · have := ih hle F hF
      exact hasProjectiveDimensionLT_of_ge (colimit F) (d + n + 2) (d + (n + 1) + 2) (by omega)
    · exact hasProjectiveDimensionLE_colimit_of_succ hJ F hF
        fun hJ' F' hF' ↦ ih hJ' F' hF'

/-- **Osofsky's theorem on the projective dimension of filtered colimits.** In a `w`-Grothendieck
abelian category, the colimit of a filtered (or empty) diagram of objects of projective dimension
at most `d`, indexed by a `w`-small category with at most `ℵₙ` arrows, has projective dimension at
most `d + n + 1`. -/
theorem hasProjectiveDimensionLE_colimit_of_mk_arrow_le_aleph
    {J : Type w} [SmallCategory J] [IsFilteredOrEmpty J]
    (n d : ℕ) (hJ : #(Arrow J) ≤ Cardinal.aleph.{w} n)
    (F : J ⥤ 𝒜) (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d) :
    HasProjectiveDimensionLE (colimit F) (d + n + 1) := by
  rcases isEmpty_or_nonempty J with hJ' | hJ'
  · have hzero : IsZero (colimit F) :=
      (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun j ↦ isEmptyElim j)
    have := hzero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 (d + n + 2) (Nat.zero_le _)
  · have : IsFiltered J := {}
    exact hasProjectiveDimensionLE_colimit_of_filtered n d hJ F hF

/-- **Osofsky's theorem** stated for any colimit cocone over a filtered (or empty) diagram with at
most `ℵₙ` arrows. -/
theorem hasProjectiveDimensionLE_of_isColimit_of_mk_arrow_le_aleph
    {J : Type w} [SmallCategory J] [IsFilteredOrEmpty J]
    (n d : ℕ) (hJ : #(Arrow J) ≤ Cardinal.aleph.{w} n)
    (F : J ⥤ 𝒜) {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d) :
    HasProjectiveDimensionLE c.pt (d + n + 1) := by
  have : HasProjectiveDimensionLT (colimit F) (d + n + 2) :=
    hasProjectiveDimensionLE_colimit_of_mk_arrow_le_aleph n d hJ F hF
  exact hasProjectiveDimensionLT_of_iso (colimit.isoColimitCocone ⟨c, hc⟩) (d + n + 2)

/-- **Osofsky's theorem for directed systems.** If `J` is a directed (possibly empty) preorder of
cardinality at most `ℵₙ` and `F : J ⥤ 𝒜` is a diagram of objects of projective dimension at most
`d`, then `colimit F` has projective dimension at most `d + n + 1`. -/
theorem hasProjectiveDimensionLE_colimit_of_mk_le_aleph
    {J : Type w} [Preorder J] [IsDirectedOrder J]
    (n d : ℕ) (hJ : #J ≤ Cardinal.aleph.{w} n)
    (F : J ⥤ 𝒜) (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d) :
    HasProjectiveDimensionLE (colimit F) (d + n + 1) := by
  have hinj : Function.Injective fun α : Arrow J ↦ (α.left, α.right) := by
    intro α β h
    have hl : α.left = β.left := congrArg (fun p : J × J ↦ p.1) h
    have hr : α.right = β.right := congrArg (fun p : J × J ↦ p.2) h
    exact Arrow.ext hl hr (Subsingleton.elim _ _)
  have hArrow : #(Arrow J) ≤ Cardinal.aleph.{w} n :=
    (Cardinal.mk_le_of_injective hinj).trans <|
      by simpa [Cardinal.mk_prod] using
        Cardinal.mul_le_of_le (aleph0_le_aleph _) hJ hJ
  exact hasProjectiveDimensionLE_colimit_of_mk_arrow_le_aleph n d hArrow F hF

/-- **Osofsky's theorem for directed systems**, stated for any colimit cocone. -/
theorem hasProjectiveDimensionLE_of_isColimit_of_mk_le_aleph
    {J : Type w} [Preorder J] [IsDirectedOrder J]
    (n d : ℕ) (hJ : #J ≤ Cardinal.aleph.{w} n)
    (F : J ⥤ 𝒜) {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, HasProjectiveDimensionLE (F.obj j) d) :
    HasProjectiveDimensionLE c.pt (d + n + 1) := by
  have : HasProjectiveDimensionLT (colimit F) (d + n + 2) :=
    hasProjectiveDimensionLE_colimit_of_mk_le_aleph n d hJ F hF
  exact hasProjectiveDimensionLT_of_iso (colimit.isoColimitCocone ⟨c, hc⟩) (d + n + 2)

end OsofskyBound

end IsGrothendieckAbelian

end CategoryTheory
