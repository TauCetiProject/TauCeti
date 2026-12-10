/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic

/-!
# Close free homotopies of loops transport caps alike

Caps of a loop `γ₀` lift along a free homotopy of loops `F` from `γ₀` to `γ₁` to caps of `γ₁`
(`TauCeti.Floer.RawCap.transportAlong`, `TauCeti.Floer.SphericalCapClass.transportAlong`), and
the lift does not change along a continuous family of free homotopies with the same ends
(`TauCeti.Floer.RawCap.transportAlong_eq_of_continuous`). This file shows that free homotopies
which are close to each other give the same lift.

If an equiconnecting map `l` of `X` (`TauCeti.IsEquiconnecting`) is defined at every pair
`(F p, G p)` of values of two free homotopies of loops `F` and `G` with the same ends, then
`p ↦ l (F p, G p) μ` deforms `F` into `G` through free homotopies with the same ends, so lifting
caps along `F` and along `G` agrees. Hence, in a locally equiconnected space, free homotopies
converging to each other uniformly, in the sense that their pairs of values eventually lie in
every neighbourhood of the diagonal of `X × X`, eventually transport caps alike.

## Main results

* `TauCeti.Floer.RawCap.transportAlong_eq_of_isEquiconnecting`,
  `TauCeti.Floer.SphericalCapClass.transportAlong_eq_of_isEquiconnecting`: free homotopies of loops
  joined by an equiconnecting map transport caps alike.
* `TauCeti.Floer.SphericalCapClass.eventually_transportAlong_eq`: uniformly close free homotopies
  of loops in a locally equiconnected space eventually transport cap classes alike.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory ContinuousMap Filter Set Topology unitInterval

namespace TauCeti.Floer

section Close

variable {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ : Path x x} {γ₁ : Path y y}
  {W : Set (X × X)} {l : X × X → I → X}

/-- The free homotopies of loops `p ↦ l (F p, G p) μ`, `μ ∈ [0, 1]`, joining `F` to `G` along the
connecting paths of an equiconnecting map `l` defined at every pair of values of `F` and `G`. -/
private def equiconnectingHomotopy (hl : IsEquiconnecting W l)
    (F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hFG : ∀ p, (F p, G p) ∈ W) (μ : I) :
    HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1 where
  toFun p := l (F p, G p) μ
  continuous_toFun := hl.continuous_comp F.continuous G.continuous continuous_const hFG
  map_zero_left t := by simp [hl.apply_self]
  map_one_left t := by simp [hl.apply_self]
  prop' r := by
    have hF : F (r, 0) = F (r, 1) := by simpa using F.prop r
    have hG : G (r, 0) = G (r, 1) := by simpa using G.prop r
    simp [hF, hG]

private theorem equiconnectingHomotopy_apply (hl : IsEquiconnecting W l)
    (F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hFG : ∀ p, (F p, G p) ∈ W) (μ : I) (p : I × I) :
    equiconnectingHomotopy hl F G hFG μ p = l (F p, G p) μ :=
  (rfl)

namespace RawCap

/-- **Close free homotopies of loops transport raw caps alike.** If an equiconnecting map `l` is
defined at every pair `(F p, G p)` of values of two free homotopies of loops `F` and `G` from `γ₀`
to `γ₁`, then lifting a raw cap of `γ₀` along `F` and along `G` gives the same raw cap of `γ₁`:
the connecting paths of `l` deform `F` into `G` through free homotopies with the same ends. -/
theorem transportAlong_eq_of_isEquiconnecting (hl : IsEquiconnecting W l)
    {F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hFG : ∀ p, (F p, G p) ∈ W) (D : RawCap γ₀) :
    transportAlong F D = transportAlong G D := by
  have h₀ : equiconnectingHomotopy hl F G hFG 0 = F := HomotopyWith.ext fun p => by
    rw [equiconnectingHomotopy_apply, hl.apply_zero _ (hFG p)]
  have h₁ : equiconnectingHomotopy hl F G hFG 1 = G := HomotopyWith.ext fun p => by
    rw [equiconnectingHomotopy_apply, hl.apply_one _ (hFG p)]
  have h := transportAlong_eq_of_continuous (equiconnectingHomotopy hl F G hFG) (by
    simp only [equiconnectingHomotopy_apply]
    exact hl.continuous_comp (F.continuous.comp continuous_snd) (G.continuous.comp continuous_snd)
      continuous_fst fun q => hFG q.2) D
  rwa [h₀, h₁] at h

end RawCap

end Close

namespace SphericalCapClass

section Close

variable {X : Type} [TopologicalSpace X] {x y : X} {γ₀ : Path x x} {γ₁ : Path y y}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}

/-- **Close free homotopies of loops transport cap classes alike.** If an equiconnecting map `l`
is defined at every pair `(F p, G p)` of values of two free homotopies of loops `F` and `G` from
`γ₀` to `γ₁`, then lifting cap classes along `F` and along `G` agrees. -/
theorem transportAlong_eq_of_isEquiconnecting {W : Set (X × X)} {l : X × X → I → X}
    (hl : IsEquiconnecting W l)
    {F G : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hFG : ∀ p, (F p, G p) ∈ W) (q : SphericalCapClass ω c γ₀) :
    transportAlong F q = transportAlong G q := by
  induction q using induction_on with | h D =>
  rw [transportAlong_mk, transportAlong_mk, RawCap.transportAlong_eq_of_isEquiconnecting hl hFG]

/-- **Uniformly close free homotopies of loops eventually transport cap classes alike.** In a
locally equiconnected space, if free homotopies of loops `F k` and `G k` from `γ₀` to `γ₁` become
uniformly close, in that for every neighbourhood `W` of the diagonal eventually every pair of
values `(F k p, G k p)` lies in `W`, then eventually lifting cap classes along `F k` and along
`G k` agrees. -/
theorem eventually_transportAlong_eq [LocallyEquiconnectedSpace X] {ι : Type*} {l : Filter ι}
    {F G : ι → HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1}
    (hFG : ∀ W ∈ 𝓝ˢ (diagonal X), ∀ᶠ k in l, ∀ p, (F k p, G k p) ∈ W) :
    ∀ᶠ k in l, transportAlong (ω := ω) (c := c) (F k) = transportAlong (G k) := by
  obtain ⟨W, e, he⟩ := LocallyEquiconnectedSpace.exists_isEquiconnecting (X := X)
  filter_upwards [hFG W (he.isOpen.mem_nhdsSet.2 he.diagonal_subset)] with k hk
  exact funext (transportAlong_eq_of_isEquiconnecting he hk)

end Close

end SphericalCapClass

end TauCeti.Floer
