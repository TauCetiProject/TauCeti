/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Bijective
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# The pinning of a split torus

Let `G` be an affine group over a commutative ring `k` which is equal to a chosen split maximal
torus. Then `G` is its own Borel subgroup, and it has no simple roots. So if the spectrum of `k` is
connected, `G` has a pinning, and the pinning is determined by the parametrization of the torus.

## Main definitions

* `TauCeti.Pinning.ofSplitTorus`: the pinning of a split torus.
* `TauCeti.SplitTorus.pinning`: the pinning of the standard split torus of rank `r`.

## Main results

* `TauCeti.SplitMaximalTorus.isBorelOver_bot`: a split torus is its own Borel subgroup.
* `TauCeti.Pinning.eq_ofSplitTorus`: a pinning of a split torus is determined by its
  parametrization.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §5.1 and Definition 6.1.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

/-- **A split torus is its own Borel subgroup**, over every base. -/
theorem SplitMaximalTorus.isBorelOver_bot (T : SplitMaximalTorus k H r)
    (hT : T.definingIdeal = ⊥) : (⊥ : HopfIdeal k H).IsBorelOver k H := by
  have hH := T.reductive_of_definingIdeal_eq_bot hT
  have : Algebra.Smooth k H := hH.smooth
  refine .mk ?_ fun K _ _ _ ↦ ?_
  · let e : H ≃ₐc[k] CommHopfAlgCat.quotient H ⊥ :=
      _root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBotIso H).symm
    exact Algebra.Smooth.of_equiv (A := H) (e : H ≃ₐ[k] CommHopfAlgCat.quotient H ⊥)
  · rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
    have hmax := (T.baseChange K).isMaximalTorus_definingIdeal
    rw [T.definingIdeal_baseChange K, hT, CommHopfAlgCat.baseChangeHopfIdeal_bot] at hmax
    exact (HopfIdeal.isBorelOverAlgClosed_iff ..).mpr
      ⟨inferInstance, HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate hmax.torus,
        fun _ _ _ ↦ bot_le⟩

variable [ConnectedSpace (PrimeSpectrum k)]

namespace Pinning

variable [Algebra.Smooth k H]

/-- **The pinning of a split torus**: the torus is its own Borel subgroup, and there are no simple
roots. -/
def ofSplitTorus (T : SplitMaximalTorus k H r) (hT : T.definingIdeal = ⊥) : Pinning k H r where
  reductive := T.reductive_of_definingIdeal_eq_bot hT
  torus := T
  borel := ⊥
  isBorel := T.isBorelOver_bot hT
  borel_le_torus := bot_le
  rootSpaceEquiv α :=
    have := T.isCocomm_of_definingIdeal_eq_bot hT
    (T.not_isSimpleRoot_of_isCocomm _ _ α.property).elim

@[simp]
theorem ofSplitTorus_torus (T : SplitMaximalTorus k H r) (hT : T.definingIdeal = ⊥) :
    (ofSplitTorus T hT).torus = T := (rfl)

@[simp]
theorem ofSplitTorus_borel (T : SplitMaximalTorus k H r) (hT : T.definingIdeal = ⊥) :
    (ofSplitTorus T hT).borel = ⊥ := (rfl)

/-- The Borel subgroup of a pinned group which is equal to its maximal torus is the whole group. -/
theorem borel_eq_bot {p : Pinning k H r} (hp : p.torus.definingIdeal = ⊥) : p.borel = ⊥ :=
  le_bot_iff.mp (hp ▸ p.borel_le_torus)

/-- A split torus has exactly one pinning with a given parametrization. -/
theorem eq_ofSplitTorus (p : Pinning k H r) (hp : p.torus.definingIdeal = ⊥) :
    p = ofSplitTorus p.torus hp :=
  have := p.torus.isCocomm_of_definingIdeal_eq_bot hp
  ext_rootVector rfl (borel_eq_bot hp) fun _ h ↦
    (p.torus.not_isSimpleRoot_of_isCocomm _ _ h).elim

end Pinning

namespace SplitTorus

variable (k r)

/-- **The pinning of the standard split torus** of rank `r`, over every base with connected
spectrum. -/
def pinning :
    Pinning k (DiagonalizableGroup.coordinateRing k (characterGroup (ULift.{u} (Fin r)))).obj r :=
  .ofSplitTorus (.ofBijective (𝟙 _) (ConcreteCategory.bijective_of_isIso _)) <|
    SplitMaximalTorus.definingIdeal_ofBijective ..

@[simp]
theorem pinning_torus :
    (pinning k r).torus = .ofBijective (𝟙 _) (ConcreteCategory.bijective_of_isIso _) := (rfl)

@[simp]
theorem pinning_borel : (pinning k r).borel = ⊥ := (rfl)

end SplitTorus

end TauCeti
