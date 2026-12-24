/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.FilteredColimit

import TauCeti.Topology.LocallyConstant.Connected
import TauCeti.Topology.LocallyConstant.Sum

/-!
# Locally constant functions on prime spectra

For an abelian group `Λ`, `CommRingCat.locallyConstantSpec Λ` is the functor from commutative
rings to abelian groups that sends `A` to the group `LC_Λ(A)` of locally constant functions
`Spec A → Λ`, a ring map `f : A ⟶ B` acting by pulling back along `Spec B → Spec A`. Restricted to
test rings (`TauCeti.TestRingCat`) it is the coefficient functor of the cohomology of functors on
test rings with locally constant coefficients, and restricted to test algebras over a ring it is
`TauCeti.TestRingOver.locallyConstant`.

Two properties of this functor are read off the topology of the spectra:

* it splits along products: if two ring maps `A ⟶ B₁` and `A ⟶ B₂` identify `A` with `B₁ × B₂`,
  they identify `LC_Λ(A)` with `LC_Λ(B₁) × LC_Λ(B₂)`, because `Spec (B₁ × B₂)` is the disjoint
  union of `Spec B₁` and `Spec B₂` (`CommRingCat.locallyConstantSpec_map_prod_bijective`);
* over rings with connected spectra, for instance domains, its values are the constants `Λ`, so
  every ring map between two such rings induces a bijection
  (`CommRingCat.locallyConstantSpec_map_bijective`).

## Main definitions

* `CommRingCat.locallyConstantSpec Λ`: the functor `A ↦ LC_Λ(A)`, whose underlying functor to
  types is `PrimeSpectrum.locallyConstantFunctor Λ` (`CommRingCat.locallyConstantSpec_comp_forget`).
* `CategoryTheory.Functor.oneLocallyConstant`: for `ι : C ⥤ CommRingCat`, the morphism
  `ι.oneLocallyConstant n` from the constant functor `ℤ` to
  `ι ⋙ CommRingCat.locallyConstantSpec (ULift (ZMod n))` sending the generator to the constant
  function `1` (`CategoryTheory.Functor.oneLocallyConstant_app_freeMk`). The coefficients `ZMod n`
  are lifted to an arbitrary universe, so that the values can live in a larger universe than the
  rings.

## Main results

* `CommRingCat.locallyConstantSpec_map_prod_bijective`: `LC_Λ` sends a product decomposition of a
  ring to a product decomposition of groups.
* `CommRingCat.locallyConstantSpec_map_bijective`: `LC_Λ` sends a ring map between rings with
  connected spectra to a bijection.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, files `src/Lib/Cohomology/Etale/Basic.lean`
  (declaration `New.Variety.locConstCoeff`), `src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
  (`New.Variety.hasPartitions_locConstCoeff`) and `src/Lib/Cohomology/Etale/FilteredLimits.lean`
  (`New.Variety.bijective_const_of_isDomain`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  coefficient functor and its two properties are adapted from these declarations. The morphism
  `CategoryTheory.Functor.oneLocallyConstant` is adapted from `New.Variety.oneLocConst` in
  `src/Lib/Cohomology/TorsionTheories.lean`, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open CategoryTheory

universe w u v' u'

namespace CommRingCat

variable (Λ : Type w) [AddCommGroup Λ]

/-- The functor sending a commutative ring `A` to the group of locally constant functions
`Spec A → Λ`; a ring map `f : A ⟶ B` acts by pulling back along `Spec B → Spec A`. -/
-- Implicit-reducible so that the values of its restrictions, such as
-- `TauCeti.TestRingOver.locallyConstant`, are seen as groups of locally constant functions when
-- synthesizing instances.
@[expose, implicit_reducible]
def locallyConstantSpec : CommRingCat.{u} ⥤ AddCommGrpCat.{max u w} where
  obj A := .of (LocallyConstant (PrimeSpectrum A) Λ)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom
    ⟨PrimeSpectrum.comap f.hom, PrimeSpectrum.continuous_comap _⟩)

/-- The underlying functor to types of `CommRingCat.locallyConstantSpec Λ` is
`PrimeSpectrum.locallyConstantFunctor Λ`. -/
lemma locallyConstantSpec_comp_forget :
    locallyConstantSpec.{w, u} Λ ⋙ forget AddCommGrpCat = PrimeSpectrum.locallyConstantFunctor Λ :=
  rfl

variable {Λ}

/-- A ring map acts on locally constant functions on spectra by pulling back along the induced
map of spectra. -/
@[simp]
lemma locallyConstantSpec_map_apply {A B : CommRingCat.{u}} (f : A ⟶ B)
    (g : LocallyConstant (PrimeSpectrum A) Λ) :
    (locallyConstantSpec Λ).map f g =
      g.comap ⟨PrimeSpectrum.comap f.hom, PrimeSpectrum.continuous_comap _⟩ :=
  (rfl)

/-- If two ring maps `π₁ : A ⟶ B₁` and `π₂ : A ⟶ B₂` identify `A` with `B₁ × B₂`, they identify
the locally constant functions on `Spec A` with pairs of locally constant functions on `Spec B₁`
and on `Spec B₂`: the spectrum of `A` is the disjoint union of the spectra of `B₁` and `B₂`. -/
theorem locallyConstantSpec_map_prod_bijective {A B₁ B₂ : CommRingCat.{u}} (π₁ : A ⟶ B₁)
    (π₂ : A ⟶ B₂) (h : Function.Bijective fun x : A ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun g : LocallyConstant (PrimeSpectrum A) Λ ↦
      (((locallyConstantSpec Λ).map π₁ g : LocallyConstant (PrimeSpectrum B₁) Λ),
        ((locallyConstantSpec Λ).map π₂ g : LocallyConstant (PrimeSpectrum B₂) Λ)) := by
  let H : PrimeSpectrum A ≃ₜ PrimeSpectrum B₁ ⊕ PrimeSpectrum B₂ :=
    (PrimeSpectrum.homeomorphOfRingEquiv (RingEquiv.ofBijective (π₁.hom.prod π₂.hom) h)).trans
      PrimeSpectrum.primeSpectrumProdHomeo
  -- `H⁻¹` pulls a prime of `B₁ × B₂` back along `A ≃+* B₁ × B₂`, and sends a prime of `Bᵢ` to its
  -- pull-back along the projection `B₁ × B₂ ⟶ Bᵢ`; the composite ring map is `πᵢ`.
  have hH (x : PrimeSpectrum B₁ ⊕ PrimeSpectrum B₂) :
      H.symm x = Sum.elim (PrimeSpectrum.comap π₁.hom) (PrimeSpectrum.comap π₂.hom) x := by
    change PrimeSpectrum.comap (π₁.hom.prod π₂.hom)
      ((PrimeSpectrum.primeSpectrumProd B₁ B₂).symm x) = _
    rcases x with p | p <;>
      simp only [PrimeSpectrum.primeSpectrumProd_symm_inl, PrimeSpectrum.primeSpectrumProd_symm_inr,
        ← PrimeSpectrum.comap_comp_apply, RingHom.fst_comp_prod, RingHom.snd_comp_prod,
        Sum.elim_inl, Sum.elim_inr]
  -- The map in question restricts along `H⁻¹ : Spec B₁ ⊕ Spec B₂ ≃ₜ Spec A` and then to the two
  -- summands.
  have key (g : LocallyConstant (PrimeSpectrum A) Λ) :
      LocallyConstant.sumEquiv (LocallyConstant.congrLeft H g) =
        ((locallyConstantSpec Λ).map π₁ g, (locallyConstantSpec Λ).map π₂ g) := by
    rw [LocallyConstant.sumEquiv_apply]
    exact Prod.ext (LocallyConstant.ext fun p ↦ congrArg g (hH (.inl p)))
      (LocallyConstant.ext fun p ↦ congrArg g (hH (.inr p)))
  exact funext key ▸
    ((LocallyConstant.congrLeft (Z := Λ) H).trans LocallyConstant.sumEquiv).bijective

/-- A ring map between two rings with connected spectra, for instance two domains, induces a
bijection on locally constant functions on the spectra: on both sides they are the constant
functions. -/
theorem locallyConstantSpec_map_bijective {A B : CommRingCat.{u}} (f : A ⟶ B)
    [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)] :
    Function.Bijective ((locallyConstantSpec Λ).map f) :=
  LocallyConstant.comap_bijective_of_connectedSpace _

end CommRingCat

namespace CategoryTheory.Functor

variable {C : Type u'} [Category.{v'} C] (ι : C ⥤ CommRingCat.{u}) (n : ℕ)

/-- The morphism from the constant functor `ℤ`, the free abelian group on the one-point functor, to
the locally constant functions on the spectra of the rings `ι c` with values in `ZMod n` (lifted to
the universe `w`), sending the generator to the constant function `1`. -/
noncomputable def oneLocallyConstant :
    (const C).obj PUnit.{max u w + 1} ⋙ AddCommGrpCat.free ⟶
      ι ⋙ CommRingCat.locallyConstantSpec (ULift.{w} (ZMod n)) where
  app c := AddCommGrpCat.freeDesc fun _ ↦ LocallyConstant.const (PrimeSpectrum (ι.obj c)) 1
  naturality _ _ f :=
    AddCommGrpCat.freeDesc_naturality (F := (const C).obj PUnit.{max u w + 1})
      (H := ι ⋙ CommRingCat.locallyConstantSpec (ULift.{w} (ZMod n)))
      (fun c _ ↦ LocallyConstant.const (PrimeSpectrum (ι.obj c)) (1 : ULift.{w} (ZMod n))) f
      fun _ ↦ rfl

/-- `ι.oneLocallyConstant n` sends the generator to the constant function `1`. -/
theorem oneLocallyConstant_app_freeMk (c : C) :
    (oneLocallyConstant.{w} ι n).app c (AddCommGrpCat.freeMk PUnit.unit) =
      LocallyConstant.const (PrimeSpectrum (ι.obj c)) 1 :=
  AddCommGrpCat.freeDesc_apply _ _

end CategoryTheory.Functor
