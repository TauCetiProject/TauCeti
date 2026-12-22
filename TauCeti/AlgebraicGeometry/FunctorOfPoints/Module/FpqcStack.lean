/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Family
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.Ring.Pushout
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FaithfullyFlatDescent
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.ProductDescent
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.Precoverage

/-!
# Fpqc descent of modules on the affine test category

The module pseudofunctor `moduleFamily R` on `(CommAlgCat R)ᵒᵖ` is a stack for the algebraic fpqc
topology (`TauCeti.CommAlgCat.moduleFamily_isStack_fpqcTopology`): for every finite family of
flat algebra maps `A ⟶ Bᵢ` with `A → ∏ Bᵢ` faithfully flat, `A`-modules are equivalent to
descent data along the family, and likewise for every fpqc covering sieve.

A finite family `fᵢ : A ⟶ Bᵢ` with `A → ∏ Bᵢ` faithfully flat factors as the single faithfully
flat map `A ⟶ ∏ Bᵢ` followed by the projections `∏ Bᵢ ⟶ Bᵢ`, which decompose `∏ Bᵢ` as a finite
product. The module pseudofunctor has effective descent along both kinds of families
(`TauCeti.CommAlgCat.moduleFamily_isEquivalence_toDescentData_of_faithfullyFlat` and
`TauCeti.CommAlgCat.moduleFamily_isStackFor_ofArrows_of_bijective`). Both kinds are stable under
base change (`RingHom.FaithfullyFlat.pi_of_isPushout`, `CommRingCat.bijective_pi_of_isPushout`),
so they generate a Grothendieck topology for which the pseudofunctor is a stack, by the
precoverage criterion `CategoryTheory.Pseudofunctor.IsStack.of_precoverage_of_small`. Every fpqc
covering sieve covers for this topology, being refined by a faithfully flat map followed by a
finite product decomposition, so the pseudofunctor is a stack for the fpqc topology too.

## Main declarations

* `TauCeti.CommAlgCat.moduleFamily_isStack_fpqcTopology`: the module pseudofunctor is a stack for
  the algebraic fpqc topology.

## References

* The Stacks Project, Proposition 35.5.2 (Tag 023T), descent of quasi-coherent modules along fpqc
  coverings.
-/

public section

universe u

open CategoryTheory Opposite Limits

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- The basic covering families: a single faithfully flat map, or a finite family `A ⟶ Bᵢ`
exhibiting `A` as the product of the `Bᵢ`. -/
private def IsBasicFamily {A : CommAlgCat.{u} R} {n : ℕ} {B : Fin n → CommAlgCat.{u} R}
    (f : ∀ i, A ⟶ B i) : Prop :=
  (n = 1 ∧ (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat) ∨
    Function.Bijective (RingHom.pi fun i ↦ (f i).hom.toRingHom)

/-- The presieves on `op A` which, up to isomorphisms over `op A`, consist of the arrows of a basic
covering family. -/
private def basicPrecoverage : Precoverage (CommAlgCat.{u} R)ᵒᵖ where
  coverings S := {P | ∃ (n : ℕ) (B : Fin n → CommAlgCat.{u} R) (f : ∀ i, S.unop ⟶ B i),
    IsBasicFamily f ∧
    (∀ i, ∃ (Y : (CommAlgCat.{u} R)ᵒᵖ) (g : Y ⟶ S), P g ∧
      ∃ e : Y ≅ op (B i), e.hom ≫ (f i).op = g) ∧
    ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (g : Y ⟶ S), P g → ∃ i, ∃ e : Y ≅ op (B i), e.hom ≫ (f i).op = g}

/-- A presieve of the basic precoverage generates the same sieve as its basic covering family. -/
private lemma generate_eq_of_mem_basicPrecoverage {S : (CommAlgCat.{u} R)ᵒᵖ} {P : Presieve S}
    {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {f : ∀ i, S.unop ⟶ B i}
    (h₁ : ∀ i, ∃ (Y : (CommAlgCat.{u} R)ᵒᵖ) (g : Y ⟶ S), P g ∧
      ∃ e : Y ≅ op (B i), e.hom ≫ (f i).op = g)
    (h₂ : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (g : Y ⟶ S), P g →
      ∃ i, ∃ e : Y ≅ op (B i), e.hom ≫ (f i).op = g) :
    Sieve.generate P = Sieve.generate (Presieve.ofArrows (fun i ↦ op (B i)) fun i ↦ (f i).op) := by
  apply le_antisymm
  · rw [Sieve.generate_le_iff]
    intro Y g hg
    obtain ⟨i, e, rfl⟩ := h₂ g hg
    exact ⟨_, e.hom, (f i).op, ⟨i⟩, rfl⟩
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    obtain ⟨Y, g, hg, e, he⟩ := h₁ i
    exact ⟨Y, e.inv, g, hg, by rw [← he, Iso.inv_hom_id_assoc]⟩

/-- A pullback square along `f' : X ⟶ S` is one along any `f : op B ⟶ S` isomorphic to it
over `S`. -/
private lemma isPullback_of_iso {S Y X P : (CommAlgCat.{u} R)ᵒᵖ} {B : CommAlgCat.{u} R}
    {g : Y ⟶ S} {f' : X ⟶ S} {p₁ : P ⟶ Y} {p₂ : P ⟶ X} (h : IsPullback p₁ p₂ g f')
    (f : op B ⟶ S) (e : X ≅ op B) (he : e.hom ≫ f = f') :
    IsPullback p₁ (p₂ ≫ e.hom) g f :=
  h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp) (by simp [he])

private instance : (basicPrecoverage (R := R)).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} S X f' hR Y g P p₁ p₂ h := by
    obtain ⟨n, B, f, hbasic, h₁, h₂⟩ := hR
    -- Each `f k` is isomorphic over `S` to a member `f' (a k)` of the family.
    have h₁' (k : Fin n) : ∃ i, ∃ e : X i ≅ op (B k), e.hom ≫ (f k).op = f' i := by
      obtain ⟨Z, g', hg', e, he⟩ := h₁ k
      obtain ⟨i⟩ := hg'
      exact ⟨i, e, he⟩
    choose a e he using h₁'
    -- The pulled back basic family consists of the pullbacks of the `f' (a k)`.
    have hsq (k : Fin n) := isPushout_of_isPullback
      (isPullback_of_iso (h (a k)) (f k).op (e k) (he k))
    refine ⟨n, fun k ↦ (P (a k)).unop, fun k ↦ (p₁ (a k)).unop, ?_,
      fun k ↦ ⟨P (a k), p₁ (a k), ⟨a k⟩, Iso.refl _, by simp⟩, ?_⟩
    · rcases hbasic with ⟨hn, hff⟩ | hbij
      · exact Or.inl ⟨hn, hff.pi_of_isPushout fun k ↦ (hsq k).flip⟩
      · exact Or.inr (CommRingCat.bijective_pi_of_isPushout hbij fun k ↦ (hsq k).flip)
    · rintro _ _ ⟨i⟩
      obtain ⟨k, e₀, he₀⟩ := h₂ (f' i) ⟨i⟩
      refine ⟨k, (isPullback_of_iso (h i) (f k).op e₀ he₀).isoIsPullback _ _
        (isPullback_of_iso (h (a k)) (f k).op (e k) (he k)), ?_⟩
      simp

/-- The module pseudofunctor has effective descent along every basic covering family. -/
private lemma moduleFamily_isStackFor_of_isBasicFamily {A : CommAlgCat.{u} R} {n : ℕ}
    {B : Fin n → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i) (hf : IsBasicFamily f) :
    (moduleFamily R).IsStackFor (Presieve.ofArrows (fun i ↦ op (B i)) fun i ↦ (f i).op) := by
  rcases hf with ⟨rfl, hff⟩ | hbij
  · have h0 : (f 0).hom.toRingHom.FaithfullyFlat := by
      have := (ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat fun i ↦ (f i).op).mpr hff
      rw [Presieve.ofArrows_of_unique] at this
      exact (singleton_mem_fpqcPrecoverage_iff _).mp this
    rw [Presieve.ofArrows_of_unique, ← Presieve.ofArrows_pUnit.{0},
      Pseudofunctor.isStackFor_ofArrows_iff]
    exact moduleFamily_isEquivalence_toDescentData_of_faithfullyFlat PUnit (f default) h0
  · exact moduleFamily_isStackFor_ofArrows_of_bijective f hbij

/-- The module pseudofunctor is a stack for the topology generated by the basic covering
families. -/
private lemma moduleFamily_isStack_basicPrecoverage :
    (moduleFamily R).IsStack (basicPrecoverage (R := R)).toGrothendieck :=
  Pseudofunctor.IsStack.of_precoverage_of_small fun _ E ↦ by
    obtain ⟨n, B, f, hf, h₁, h₂⟩ := E.mem₀
    rw [← Pseudofunctor.IsStackFor_generate_iff, generate_eq_of_mem_basicPrecoverage h₁ h₂,
      Pseudofunctor.IsStackFor_generate_iff]
    exact moduleFamily_isStackFor_of_isBasicFamily f hf

/-- A finite family of algebra maps, up to isomorphism, generates a sieve of the basic
precoverage when it is a basic covering family. -/
private lemma generate_ofArrows_mem_basicPrecoverage {A : CommAlgCat.{u} R} {n : ℕ}
    {B : Fin n → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i) (hf : IsBasicFamily f) :
    Sieve.generate (Presieve.ofArrows (fun i ↦ op (B i)) fun i ↦ (f i).op) ∈
      (basicPrecoverage (R := R)).toGrothendieck (op A) :=
  Precoverage.generate_mem_toGrothendieck ⟨n, B, f, hf,
    fun i ↦ ⟨_, _, ⟨i⟩, Iso.refl _, Category.id_comp _⟩,
    fun _ _ ⟨i⟩ ↦ ⟨i, Iso.refl _, Category.id_comp _⟩⟩

/-- Every fpqc covering sieve covers for the topology generated by the basic covering families:
a finite family `A ⟶ Bᵢ` with `A → ∏ Bᵢ` faithfully flat is the faithfully flat map
`A ⟶ ∏ Bᵢ` followed by the projections. -/
private lemma fpqcTopology_le_basicPrecoverage :
    fpqcTopology R ≤ (basicPrecoverage (R := R)).toGrothendieck := by
  intro X S hS
  obtain ⟨n, B, f, hff, hS⟩ := mem_fpqcTopology_iff.mp hS
  let C : CommAlgCat.{u} R := .of R (∀ i, B i)
  let g : X.unop ⟶ C := CommAlgCat.ofHom (AlgHom.pi fun i ↦ (f i).hom)
  let π (i : Fin n) : C ⟶ B i := CommAlgCat.ofHom (Pi.evalAlgHom R (fun i ↦ B i) i)
  have hgπ (i : Fin n) : g ≫ π i = f i := by
    ext x
    exact AlgHom.pi_apply (R := R) (fun i ↦ (f i).hom) x i
  have hg : Sieve.generate (Presieve.ofArrows (fun _ : Fin 1 ↦ op C) fun _ ↦ g.op) ∈
      (basicPrecoverage (R := R)).toGrothendieck X := by
    refine generate_ofArrows_mem_basicPrecoverage (fun _ : Fin 1 ↦ g) (Or.inl ⟨rfl, ?_⟩)
    -- `g` is the product map `A → ∏ Bᵢ`, faithfully flat by assumption: the ring map underlying
    -- `AlgHom.pi` is `RingHom.pi` by definition.
    have hg' := (singleton_mem_fpqcPrecoverage_iff g.op).mpr hff
    rw [← Presieve.ofArrows_of_unique (fun _ : Fin 1 ↦ g.op)] at hg'
    exact (ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat _).mp hg'
  refine (basicPrecoverage (R := R)).toGrothendieck.transitive hg S ?_
  rintro Y _ ⟨Z, k, _, ⟨⟩, rfl⟩
  rw [Sieve.pullback_comp]
  refine (basicPrecoverage (R := R)).toGrothendieck.pullback_stable k ?_
  -- The pullback of `S` along `g` contains the projections, a finite product decomposition.
  refine (basicPrecoverage (R := R)).toGrothendieck.superset_covering ?_
    (generate_ofArrows_mem_basicPrecoverage π (Or.inr ?_))
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    rw [Sieve.pullback_apply, ← op_comp, hgπ]
    exact hS i
  · -- The product of the evaluations `Pi.evalAlgHom` is the identity of `∀ i, Bᵢ`, by
    -- definition of `RingHom.pi`.
    exact Function.bijective_id

/-- **Fpqc descent of modules.** The module pseudofunctor on the affine test category
`(CommAlgCat R)ᵒᵖ` is a stack for the algebraic fpqc topology: along every fpqc covering, modules
are equivalent to descent data. -/
instance moduleFamily_isStack_fpqcTopology : (moduleFamily R).IsStack (fpqcTopology R) :=
  have := moduleFamily_isStack_basicPrecoverage (R := R)
  Pseudofunctor.IsStack.of_le fpqcTopology_le_basicPrecoverage

end TauCeti.CommAlgCat
