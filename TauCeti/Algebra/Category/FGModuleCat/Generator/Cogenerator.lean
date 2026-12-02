/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
public import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
public import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Projective
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.AdditiveClosure

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Finiteness.Nakayama
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Subalgebra.Center
import TauCeti.RingTheory.Artinian.Subalgebra

/-!
# Generator-cogenerators of `mod A` for an Artin algebra

Let `R` be a commutative Artinian ring and `A` an Artin `R`-algebra. A finitely generated module
`M` is a **generator-cogenerator** of `mod A = FGModuleCat A` (`TauCeti.IsGeneratorCogenerator`: a
separator and a coseparator) exactly when both the regular module `A` and its dual `D A` lie in the
additive closure `add M`, and exactly when every indecomposable projective and every
indecomposable injective object of `mod A` is a direct summand of `M`
(`TauCeti.isGeneratorCogenerator_iff_forall_indecomposable`). The base ring `R` may live in any
universe; the statements about `D A` ask that it be small in the universe of `A` and its modules,
which can always be arranged by replacing `R` with the centre of `A`, a commutative Artinian ring
over which `A` is again an Artin algebra. The descriptions through indecomposable objects hold for
modules in any universe in which `A` is small.

The generator half holds over any ring (`FGModuleCat.isSeparator_iff_additiveClosure`). For the
cogenerator half, the Matlis duality `(mod A)ᵒᵖ ≌ mod Aᵐᵒᵖ`
(`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality`) turns the regular right module, a
separator of `mod Aᵐᵒᵖ`, into a coseparator `D A` of `mod A`
(`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDualRegular`, with its API in
`TauCeti/Algebra/Category/FGModuleCat/MatlisDuality/Basic.lean`). Conversely `D A` is injective and
finitely generated, hence Artinian, and an Artinian injective object embeds into a finite sum of
copies of any coseparator `M`, as a direct summand
(`CategoryTheory.IsCoseparator.additiveClosure_of_injective`). So `M` is a coseparator exactly when
`D A ∈ add M` (`TauCeti.IsInjectiveEnvelope.isCoseparator_iff_additiveClosure`). The descriptions
through indecomposable objects then follow from the Krull-Schmidt property of `mod A`, with
`FGModuleCat.indecomposable_obj_iff` and `FGModuleCat.additiveClosure_of_isGenerator_of_projective`:
a projective object lies in `add M` for every separator `M`, and dually an Artinian injective object
lies in `add M` for every coseparator `M`.

The two halves are not symmetric outside the categorical statements. Over every ring the regular
module is a finitely generated projective generator, so separators of `mod R` have the elementwise
description `Module.IsGenerator` (`FGModuleCat.isSeparator_iff_isGenerator`). Coseparators of
`mod R` also have an elementwise description, but only on finitely generated modules: linear maps
into `M` separate the points of every finitely generated module (`FGModuleCat.isCoseparator_iff`).
This is weaker than being a cogenerator of the category of all `R`-modules, which embeds every
module into a possibly infinite product of copies of itself and need not be finitely generated,
while `mod R` may have no coseparator at all (`mod ℤ` has none). A finitely generated cogenerator,
`D A`, comes from the duality, which is why the cogenerator results here are stated for Artin
algebras.

The Artin hypothesis is needed for the indecomposable description. Over `ℤ`, the regular module is
not a coseparator of `mod ℤ`, since every morphism `ℤ/2ℤ ⟶ ℤ` is zero
(`FGModuleCat.not_isCoseparator_int`). Yet `mod ℤ` has no nonzero injective object, and more
generally neither has `mod R` for a domain `R` that is not a field
(`FGModuleCat.subsingleton_of_injective`): an injective object `I` is divisible, so for a nonzero
nonunit `p` Nakayama's lemma applied to `I = p I` gives a nonzero `r` killing `I`, and every
element of `I` is a multiple of `r`. Over a principal ideal domain, every indecomposable projective
object of `mod R` is isomorphic to `R` (`FGModuleCat.nonempty_iso_of_projective`), being free.
So every
indecomposable projective and every indecomposable injective object of `mod ℤ` is a direct summand
of `ℤ`, which is not a generator-cogenerator.

## Main results

* `FGModuleCat.isSeparator_iff_forall_indecomposable`: over a left Artinian ring, `M` is a
  separator of `mod A` exactly when every indecomposable projective is a direct summand of `M`.
* `TauCeti.IsInjectiveEnvelope.isCoseparator_iff_additiveClosure`: `M` is a coseparator of `mod A`
  exactly when `D A ∈ add M`.
* `TauCeti.IsInjectiveEnvelope.isGeneratorCogenerator_iff_additiveClosure`: `M` is a
  generator-cogenerator exactly when `A ∈ add M` and `D A ∈ add M`.
* `FGModuleCat.exists_injective_isCoseparator`: `mod A` has an injective coseparator in any
  universe in which `A` is small.
* `FGModuleCat.isCoseparator_iff_forall_indecomposable`: `M` is a coseparator exactly when every
  indecomposable injective is a direct summand of `M`.
* `TauCeti.isGeneratorCogenerator_iff_forall_indecomposable`: `M` is a generator-cogenerator exactly
  when every indecomposable projective and every indecomposable injective is a direct summand of
  `M`.
* `TauCeti.IsInjectiveEnvelope.isGeneratorCogenerator_regular_biprod_fgModuleCatMatlisDualRegular`:
  `A ⊕ D A` is a generator-cogenerator.
* `FGModuleCat.not_isCoseparator_int`: `ℤ` is not a coseparator of `mod ℤ`.
* `FGModuleCat.isAdditiveGenerator_of_nontrivial`: over a division ring, every nonzero object of
  `mod k` is an additive generator.
* `FGModuleCat.subsingleton_of_injective`: over a domain that is not a field, such as `ℤ`, every
  injective object of `mod R` is zero.
* `FGModuleCat.exists_smul_eq_of_injective`: an injective object of `mod R` is divisible by every
  non-zero-divisor.
* `FGModuleCat.nonempty_iso_of_projective`: over a principal ideal domain, an indecomposable
  projective object of `mod R` is isomorphic to `R`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Sections II.3 and VI.5.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- **The separators of `mod A` through indecomposables**: over a left Artinian ring, `M` is a
separator of `mod A` exactly when every indecomposable projective object is a direct summand of
`M`. The modules may live in any universe in which `A` is small. -/
theorem _root_.FGModuleCat.isSeparator_iff_forall_indecomposable {A : Type u} [Ring A]
    [IsArtinianRing A] [Small.{w} A] (M : FGModuleCat.{w} A) :
    IsSeparator M ↔
      ∀ P : FGModuleCat.{w} A, Projective P → Indecomposable P.obj → Nonempty (Retract P M) := by
  -- The regular module, shrunk to the universe `w`, is a projective separator.
  have : Module.Free A (Shrink.{w} A) := .of_equiv (Shrink.linearEquiv A A).symm
  have : Projective (FGModuleCat.of A (Shrink.{w} A)) := FGModuleCat.projective_of_free A _
  refine ⟨fun hM P hP hPi ↦ ?_, fun h ↦ ?_⟩
  · have := FGModuleCat.isLocalRing_end_of_indecomposable hPi
    have := FGModuleCat.isGenerator_of_isSeparator hM
    exact additiveClosure_iff_nonempty_retract.1
      (FGModuleCat.additiveClosure_of_isGenerator_of_projective M P)
  · refine (FGModuleCat.isSeparator_shrink A)
      |>.of_additiveClosure (additiveClosure_iff_forall_indecomposable.2 fun Y hY ⟨r⟩ ↦ ?_)
    exact h Y r.projective ((FGModuleCat.indecomposable_obj_iff Y).2 hY)

section Artin

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type v} [AddCommGroup E] [Module R E]
  [Small.{v} R] {f : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type v} [Ring A] [Algebra R A]
  [Module.Finite R A]

/-- **The coseparators of `mod A`**: `M` is a coseparator of `mod A` exactly when `D A` lies in
`add M`. The forward direction holds as `D A` is a finitely generated, hence Artinian, injective
object (`CategoryTheory.IsCoseparator.additiveClosure_of_injective`), and the converse as `D A` is a
coseparator. -/
theorem IsInjectiveEnvelope.isCoseparator_iff_additiveClosure (hf : IsInjectiveEnvelope f)
    (M : FGModuleCat.{v} A) :
    IsCoseparator M ↔ additiveClosure M (hf.fgModuleCatMatlisDualRegular (A := A)) :=
  have := IsArtinianRing.of_finite R A
  ⟨fun hM ↦ hM.additiveClosure_of_injective _,
    hf.isCoseparator_fgModuleCatMatlisDualRegular.of_additiveClosure⟩

/-- **The generator-cogenerators of `mod A`**: `M` is a generator-cogenerator exactly when the
regular module `A` and its dual `D A` lie in `add M`. -/
theorem IsInjectiveEnvelope.isGeneratorCogenerator_iff_additiveClosure
    (hf : IsInjectiveEnvelope f) (M : FGModuleCat.{v} A) :
    IsGeneratorCogenerator M ↔ additiveClosure M (FGModuleCat.of A A) ∧
      additiveClosure M (hf.fgModuleCatMatlisDualRegular (A := A)) :=
  isGeneratorCogenerator_iff.trans <| and_congr (FGModuleCat.isSeparator_iff_additiveClosure M)
    (hf.isCoseparator_iff_additiveClosure M)

/-- **`A ⊕ D A` is a generator-cogenerator** of `mod A`. -/
theorem IsInjectiveEnvelope.isGeneratorCogenerator_regular_biprod_fgModuleCatMatlisDualRegular
    (hf : IsInjectiveEnvelope f) :
    IsGeneratorCogenerator (FGModuleCat.of A A ⊞ hf.fgModuleCatMatlisDualRegular (A := A)) :=
  (hf.isGeneratorCogenerator_iff_additiveClosure _).2
    ⟨(additiveClosure _).prop_of_retract ⟨biprod.inl, biprod.fst, by simp⟩ (additiveClosure_self _),
      (additiveClosure _).prop_of_retract ⟨biprod.inr, biprod.snd, by simp⟩
        (additiveClosure_self _)⟩

end Artin

/-- The category of finitely generated modules over an Artin algebra has an injective
coseparator in any universe in which the algebra is small. -/
theorem _root_.FGModuleCat.exists_injective_isCoseparator (R : Type u) [CommRing R]
    [IsArtinianRing R] {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{w} A] :
    ∃ D : FGModuleCat.{w} A, Injective D ∧ IsCoseparator D := by
  -- Use the centre to take an injective hull of its semisimple quotient in universe `w`.
  let C := Subalgebra.center R A
  have : Module.Finite C A := Subalgebra.finite_centerAlgebra_of_finite
  have : Small.{w} C := inferInstanceAs (Small.{w} {a : A // a ∈ C})
  obtain ⟨E, _, _, f, hf, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson.{v, w} C
  -- Dualize the shrunk right regular module, a projective separator.
  let Φ := hf.fgModuleCatMatlisDuality (A := A)
  have : Small.{w} Aᵐᵒᵖ := small_of_injective MulOpposite.unop_injective
  let G := FGModuleCat.of Aᵐᵒᵖ (Shrink.{w} Aᵐᵒᵖ)
  have : Module.Free Aᵐᵒᵖ (Shrink.{w} Aᵐᵒᵖ) := .of_equiv (Shrink.linearEquiv Aᵐᵒᵖ Aᵐᵒᵖ).symm
  have : Projective G := FGModuleCat.projective_of_free _ _
  have : Projective (Φ.inverse.obj G) := (Φ.symm.map_projective_iff _).2 inferInstance
  exact ⟨(Φ.inverse.obj G).unop, inferInstanceAs (Injective (unop _)),
    (isCoseparator_unop_iff _).2 ((FGModuleCat.isSeparator_shrink Aᵐᵒᵖ).of_equivalence Φ.symm)⟩

/-- **The coseparators of `mod A` through indecomposables**: over an Artin algebra, `M` is a
coseparator of `mod A` exactly when every indecomposable injective object is a direct summand of
`M`. The modules may live in any universe in which `A` is small. -/
theorem _root_.FGModuleCat.isCoseparator_iff_forall_indecomposable (R : Type u) [CommRing R]
    [IsArtinianRing R] {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{w} A]
    (M : FGModuleCat.{w} A) :
    IsCoseparator M ↔
      ∀ I : FGModuleCat.{w} A, Injective I → Indecomposable I.obj → Nonempty (Retract I M) := by
  have := IsArtinianRing.of_finite R A
  refine ⟨fun hM I hI hIi ↦ ?_, fun h ↦ ?_⟩
  · have := FGModuleCat.isLocalRing_end_of_indecomposable hIi
    exact additiveClosure_iff_nonempty_retract.1
      (hM.additiveClosure_of_injective I)
  · obtain ⟨D, hDi, hD⟩ := FGModuleCat.exists_injective_isCoseparator R (A := A)
    refine hD.of_additiveClosure (additiveClosure_iff_forall_indecomposable.2 fun Y hY ⟨r⟩ ↦ ?_)
    exact h Y r.injective ((FGModuleCat.indecomposable_obj_iff Y).2 hY)

/-- **Generator-cogenerators through indecomposables**: over an Artin algebra, `M` is a
generator-cogenerator of `mod A` exactly when every indecomposable projective and every
indecomposable injective object of `mod A` is a direct summand of `M`. The modules may live in any
universe in which `A` is small. -/
theorem isGeneratorCogenerator_iff_forall_indecomposable (R : Type u) [CommRing R]
    [IsArtinianRing R] {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{w} A]
    (M : FGModuleCat.{w} A) :
    IsGeneratorCogenerator M ↔
      (∀ P : FGModuleCat.{w} A, Projective P → Indecomposable P.obj → Nonempty (Retract P M)) ∧
        ∀ I : FGModuleCat.{w} A, Injective I → Indecomposable I.obj → Nonempty (Retract I M) := by
  have := IsArtinianRing.of_finite R A
  exact isGeneratorCogenerator_iff.trans <| and_congr
    (FGModuleCat.isSeparator_iff_forall_indecomposable M)
      (FGModuleCat.isCoseparator_iff_forall_indecomposable R M)

/-- **Over a division ring, every nonzero object of `mod k` is an additive generator**: it is a
generator, and every object is projective. -/
theorem _root_.FGModuleCat.isAdditiveGenerator_of_nontrivial {k : Type u} [DivisionRing k]
    (M : FGModuleCat.{v} k) [Nontrivial M] : IsAdditiveGenerator M :=
  isAdditiveGenerator_def.2 fun X ↦
    have := FGModuleCat.projective k X
    FGModuleCat.additiveClosure_of_isGenerator_of_projective M X

/-- **An injective object of `mod R` is divisible by every non-zero-divisor** of a commutative
ring `R`. -/
theorem _root_.FGModuleCat.exists_smul_eq_of_injective {R : Type u} [CommRing R]
    (I : FGModuleCat.{u} R) [Injective I] {n : R} (hn : n ∈ nonZeroDivisors R) (x : I) :
    ∃ y : I, n • y = x := by
  -- Extend `1 ↦ x` along the monomorphism `n : R ⟶ R` and evaluate at `1`.
  let m : FGModuleCat.of R R ⟶ FGModuleCat.of R R := FGModuleCat.ofHom (LinearMap.lsmul R R n)
  have : Mono m := (ObjectProperty.ι _).mono_of_mono_map ((ModuleCat.mono_iff_injective _).2
    fun a b h ↦ (mul_cancel_left_mem_nonZeroDivisors hn).1 h)
  let g : FGModuleCat.of R R ⟶ I := FGModuleCat.ofHom (LinearMap.toSpanSingleton R I x)
  refine ⟨(Injective.factorThru g m).hom.hom 1, ?_⟩
  -- `n • 1` is `m 1`, by the definition of `m` as `FGModuleCat.ofHom (LinearMap.lsmul R R n)`.
  rw [← LinearMap.map_smul]
  exact congr(($(Injective.comp_factorThru g m)).hom.hom 1).trans
    (LinearMap.toSpanSingleton_apply_one R I x)

section Domain

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **`mod R` has no nonzero injective object** when `R` is a domain that is not a field, such as
`ℤ`. -/
theorem _root_.FGModuleCat.subsingleton_of_injective (hR : ¬ IsField R) (I : FGModuleCat.{u} R)
    [Injective I] : Subsingleton I := by
  have hdiv (n : R) (hn : n ≠ 0) (x : I) : ∃ y : I, n • y = x :=
    FGModuleCat.exists_smul_eq_of_injective I (mem_nonZeroDivisors_of_ne_zero hn) x
  obtain ⟨p, hp₀, hpu⟩ : ∃ p : R, p ≠ 0 ∧ ¬ IsUnit p := by
    by_contra! h
    exact hR ⟨exists_pair_ne R, mul_comm, fun hp ↦ (h _ hp).exists_right_inv⟩
  -- By Nakayama's lemma, `I = p I` is killed by some `r ≡ 1 mod p`, which is nonzero as `p` is
  -- not a unit; and every element of `I` is a multiple of `r`.
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {p}) (⊤ : Submodule R I) Module.Finite.fg_top fun x _ ↦ by
      obtain ⟨y, rfl⟩ := hdiv p hp₀ x
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self p) Submodule.mem_top
  have hr' : r ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hr
    exact hpu (.of_mul_eq_one (-c) (by linear_combination -hc))
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hdiv r hr' a
  obtain ⟨z, rfl⟩ := hdiv r hr' b
  rw [hr0 y trivial, hr0 z trivial]

end Domain

section PrincipalIdealRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **An indecomposable projective object of `mod R` is isomorphic to `R`** when `R` is a principal
ideal domain. -/
theorem _root_.FGModuleCat.nonempty_iso_of_projective (P : FGModuleCat.{u} R) [Projective P]
    (hP : Indecomposable P) : Nonempty (P ≅ FGModuleCat.of R R) := by
  -- `P` is projective, hence flat and torsion-free, and therefore free.
  have := FGModuleCat.moduleProjective_of_projective P
  let b := Module.Free.chooseBasis R P
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex R P) := by
    by_contra h
    have : IsEmpty (Module.Free.ChooseBasisIndex R P) := not_nonempty_iff.1 h
    exact hP.1 (FGModuleCat.isZero_iff_subsingleton.2 b.repr.toEquiv.subsingleton)
  -- A basis vector spans a direct summand isomorphic to `R`, which is everything.
  let j : FGModuleCat.of R R ⟶ P := FGModuleCat.ofHom (LinearMap.toSpanSingleton R P (b i))
  let ρ : P ⟶ FGModuleCat.of R R := FGModuleCat.ofHom (b.coord i)
  have hjρ : j ≫ ρ = 𝟙 _ := FGModuleCat.hom_ext (LinearMap.ext fun n ↦ by
    -- Composition of morphisms built by `FGModuleCat.ofHom` is composition of linear maps; the
    -- simp lemma `FGModuleCat.hom_hom_ofHom` does not fire on `FGModuleCat.of R R`.
    change b.coord i (LinearMap.toSpanSingleton R P (b i) n) = n
    simp)
  have : IsIso (j ≫ ρ) := hjρ ▸ inferInstance
  have := isIso_of_isIso_comp
    (fun (h : 𝟙 (FGModuleCat.of R R) = 0) ↦ one_ne_zero congr(($h).hom.hom (1 : R)))
    (fun _ he ↦ idempotent_eq_zero_or_id_of_indecomposable hP he) j ρ this
  exact ⟨(asIso j).symm⟩

end PrincipalIdealRing

/-- **`ℤ` is not a coseparator of `mod ℤ`.** -/
theorem _root_.FGModuleCat.not_isCoseparator_int : ¬ IsCoseparator (FGModuleCat.of ℤ ℤ) := by
  -- Every morphism `ℤ/2ℤ ⟶ ℤ` is zero, so the identity of `ℤ/2ℤ` is not detected by them.
  intro h
  have hz : ∀ g : FGModuleCat.of ℤ (ZMod 2) ⟶ FGModuleCat.of ℤ ℤ, g = 0 := fun g ↦ by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    have hx : (2 : ℤ) • x = 0 := by
      simp [zsmul_eq_mul, CharTwo.two_eq_zero]
    have h2 : (2 : ℤ) • g.hom.hom x = 0 := by rw [← map_zsmul, hx, map_zero]
    simpa using h2
  have h1 := (Preadditive.isCoseparator_iff _).1 h (𝟙 (FGModuleCat.of ℤ (ZMod 2)))
    fun g ↦ by rw [hz g, Limits.comp_zero]
  have := congr(($h1).hom.hom 1)
  simp at this

end TauCeti
