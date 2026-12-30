/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ext

/-!
# Detecting extensions on the support of a module

A module of finite length supported on a set of labels admits a finite flag
by the corresponding simples. Detection on the factors of this flag gives a
nonzero extension in the same degree from a simple in the support. The target
module need not have finite length.

Over a semiprimary ring even the source need not have finite length. Its radical
layers are coproducts of simples, and taking extensions from such a coproduct
gives the product of the extension groups from its summands. Consequently a common
projective dimension bound on the simples in the support also bounds the module.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  {s : Set I} {M : ModuleCat.{v} R}

section Semiprimary

variable [EnoughInjectives (ModuleCat.{v} R)]
  [HasExt.{t} (ModuleCat.{v} R)] {N : ModuleCat.{v} R} {n : ℕ}

/-- Vanishing on the permitted simple labels passes to arbitrary semisimple modules
supported on them, including infinite direct sums. -/
theorem ext_eq_zero_of_supportedOn_of_isSemisimpleModule [IsSemisimpleModule R M]
    (hM : D.supportedOn s M) (h : ∀ i ∈ s, ∀ y : Ext.{t} (D.L i) N n, y = 0)
    (x : Ext.{t} M N n) : x = 0 := by
  classical
  obtain ⟨S, e, -, hS⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R M
  let F : S → ModuleCat.{v} R := fun a ↦ ModuleCat.of R a.val
  refine ext_eq_zero_of_iso e.toModuleIso (fun y ↦ ?_) x
  apply (Ext.coproductAddEquiv (ModuleCat.coproductCoconeIsColimit F) N n).map_eq_zero_iff.mp
  ext1 a
  have : Simple (F a) := (simple_iff_isSimpleModule' (F a)).mpr (hS a)
  obtain ⟨i, ⟨u⟩⟩ := D.complete (F a)
  have : Mono (ModuleCat.ofHom a.val.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr a.val.injective_subtype
  have ha : D.supportedOn s (F a) :=
    (D.supportedOn s).prop_of_mono (ModuleCat.ofHom a.val.subtype) hM
  have hi := (D.supportedOn_simple_iff s i).mp ((D.supportedOn s).prop_of_iso u ha)
  exact ext_eq_zero_of_iso u (h i hi) _

/-- A nonzero extension from any module over a semiprimary ring yields a nonzero
extension in the same degree from a simple in its support. -/
theorem exists_simple_ext_ne_zero_of_supportedOn_of_isSemiprimaryRing [IsSemiprimaryRing R]
    (hM : D.supportedOn s M) {x : Ext.{t} M N n} (hx : x ≠ 0) :
    ∃ i ∈ s, ∃ y : Ext.{t} (D.L i) N n, y ≠ 0 := by
  by_contra! h
  apply hx
  suffices ∀ X : ModuleCat.{v} R, D.supportedOn s X → ∀ y : Ext.{t} X N n, y = 0 from
    this M hM x
  intro X
  refine IsSemiprimaryRing.induction ℤ R X
    (P := fun Y _ _ _ ↦ D.supportedOn s (ModuleCat.of R Y) →
      ∀ y : Ext.{t} (ModuleCat.of R Y) N n, y = 0)
    (fun Y _ _ _ _ _ _ hs ↦ D.ext_eq_zero_of_supportedOn_of_isSemisimpleModule hs h)
    (fun Y _ _ _ _ hK hQ hs y ↦ ?_)
  let K := (Ring.jacobson R • ⊤ : Submodule R Y)
  have hS := K.shortExact_quotientShortComplex
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₂ hS N y
    (hK ((D.supportedOn s).prop_of_mono K.quotientShortComplex.f hs) _)
  rw [hQ ((D.supportedOn s).prop_of_epi K.quotientShortComplex.g hs) z, Ext.comp_zero]

end Semiprimary

section

variable [IsNoetherian R M] [IsArtinian R M]

variable [HasExt.{t} (ModuleCat.{v} R)] {N : ModuleCat.{v} R} {n : ℕ}

/-- A nonzero extension from a finite-length module yields a nonzero extension
in the same degree from a simple at an allowed label. -/
theorem exists_simple_ext_ne_zero_of_supportedOn (hM : D.supportedOn s M)
    {x : Ext.{t} M N n} (hx : x ≠ 0) :
    ∃ i ∈ s, ∃ y : Ext.{t} (D.L i) N n, y ≠ 0 := by
  let P : ObjectProperty (ModuleCat.{v} R) := fun Z ↦ ∃ i ∈ s, D.L i = Z
  let E := ExactStructure.abelian (ModuleCat.{v} R)
  have hflag := D.prop_of_supportedOn hM (E.hasFiniteFlag P)
    fun i hi ↦ E.le_hasFiniteFlag P _ ⟨i, hi, rfl⟩
  obtain ⟨_, ⟨i, hi, rfl⟩, y, hy⟩ := ExactStructure.hasFiniteFlag.exists_ext_ne_zero hflag hx
  exact ⟨i, hi, y, hy⟩

end

/-- A common projective dimension bound on the allowed simples bounds every
module supported on those labels over a semiprimary ring. -/
theorem hasProjectiveDimensionLT_of_supportedOn [IsSemiprimaryRing R]
    [EnoughInjectives (ModuleCat.{v} R)] (hM : D.supportedOn s M) {d : ℕ}
    (hb : ∀ i ∈ s, HasProjectiveDimensionLT (D.L i) d) : HasProjectiveDimensionLT M d := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [hasProjectiveDimensionLT_iff]
  intro n hn N x
  by_contra hx
  obtain ⟨i, hi, y, hy⟩ :=
    D.exists_simple_ext_ne_zero_of_supportedOn_of_isSemiprimaryRing hM hx
  have := hb i hi
  exact hy (y.eq_zero_of_hasProjectiveDimensionLT d hn)

/-- A common projective dimension bound for the simples in a support bounds
the projective dimension of any module supported there. -/
theorem projectiveDimension_le_of_supportedOn [IsSemiprimaryRing R]
    [EnoughInjectives (ModuleCat.{v} R)]
    (hM : D.supportedOn s M) {c : WithBot ℕ∞}
    (h : ∀ i ∈ s, projectiveDimension (D.L i) ≤ c) :
    projectiveDimension M ≤ c := by
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  apply D.hasProjectiveDimensionLT_of_supportedOn hM
  exact fun i hi ↦ projectiveDimension_lt_iff.mp ((h i hi).trans_lt hn)

end TauCeti.LabelledCovers
