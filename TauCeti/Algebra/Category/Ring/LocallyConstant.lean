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
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.FilteredColimit

import TauCeti.Topology.LocallyConstant.Connected
import TauCeti.Topology.LocallyConstant.Sum

/-!
# Locally constant functions on prime spectra

For an abelian group `Λ`, `CommRingCat.locallyConstantSpec Λ` is the functor from commutative
rings to abelian groups that sends `A` to the group `LC_Λ(A)` of locally constant functions
`Spec A → Λ`, a ring map `f : A ⟶ B` acting by pulling back along `Spec B → Spec A`. Restricted to
test rings (`TauCeti.TestRingCat`) it is the coefficient functor of the cohomology of functors on
test rings with locally constant coefficients.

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
  coefficient functor and its two properties are adapted from these declarations.
-/

public section

open CategoryTheory

universe w u

namespace CommRingCat

variable (Λ : Type w) [AddCommGroup Λ]

/-- The functor sending a commutative ring `A` to the group of locally constant functions
`Spec A → Λ`; a ring map `f : A ⟶ B` acts by pulling back along `Spec B → Spec A`. -/
@[expose]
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
  -- The map in question restricts along `H⁻¹ : Spec B₁ ⊕ Spec B₂ ≃ₜ Spec A` and then to the two
  -- summands, on which `H⁻¹` is `Spec π₁` and `Spec π₂`.
  have h₁ (p : PrimeSpectrum B₁) : H.symm (.inl p) = PrimeSpectrum.comap π₁.hom p := by
    ext x
    simp only [H, PrimeSpectrum.homeomorphOfRingEquiv, PrimeSpectrum.primeSpectrumProdHomeo]
    simp [Ideal.prod]
    -- The first component of `(π₁ x, π₂ x)` is `π₁ x`.
    rfl
  have h₂ (p : PrimeSpectrum B₂) : H.symm (.inr p) = PrimeSpectrum.comap π₂.hom p := by
    ext x
    simp only [H, PrimeSpectrum.homeomorphOfRingEquiv, PrimeSpectrum.primeSpectrumProdHomeo]
    simp [Ideal.prod]
    -- The second component of `(π₁ x, π₂ x)` is `π₂ x`.
    rfl
  have key (g : LocallyConstant (PrimeSpectrum A) Λ) :
      LocallyConstant.sumEquiv (LocallyConstant.congrLeft H g) =
        ((locallyConstantSpec Λ).map π₁ g, (locallyConstantSpec Λ).map π₂ g) := by
    rw [LocallyConstant.sumEquiv_apply]
    -- Both sides evaluate `g` at the image of a prime of `B₁` or of `B₂` in `Spec A`.
    exact Prod.ext (LocallyConstant.ext fun p ↦ congrArg g (h₁ p))
      (LocallyConstant.ext fun p ↦ congrArg g (h₂ p))
  have hb := ((LocallyConstant.congrLeft (Z := Λ) H).trans LocallyConstant.sumEquiv).bijective
  exact ⟨fun g g' hg ↦ hb.1 ((key g).trans (hg.trans (key g').symm)),
    fun x ↦ (hb.2 x).imp fun g hg ↦ (key g).symm.trans hg⟩

/-- A ring map between two rings with connected spectra, for instance two domains, induces a
bijection on locally constant functions on the spectra: on both sides they are the constant
functions. -/
theorem locallyConstantSpec_map_bijective {A B : CommRingCat.{u}} (f : A ⟶ B)
    [ConnectedSpace (PrimeSpectrum A)] [ConnectedSpace (PrimeSpectrum B)] :
    Function.Bijective ((locallyConstantSpec Λ).map f) :=
  LocallyConstant.comap_bijective_of_connectedSpace _

end CommRingCat
