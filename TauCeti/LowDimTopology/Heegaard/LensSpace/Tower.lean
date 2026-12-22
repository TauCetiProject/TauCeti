/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.PlusConvention.Summand
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Grading
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Summand

/-!
# The bottom of the tower for the genus-one diagrams of lens spaces

On the genus-one diagram `TauCeti.HeegaardRegionSystem.lensSpace p q r` of `L(p, q)` a domain
joins only a generator to itself, and is then a multiple of the whole surface. So every function
of the generators is a Maslov grading (`TauCeti.HeegaardRegionSystem.isMaslovGrading_lensSpace`,
in `TauCeti.LowDimTopology.Heegaard.LensSpace.Grading`).
The minus differential of this diagram vanishes, so the bottom of the image of `HF^∞` in `HF⁺`
(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom`) is `gr(x₀) + 2` for a generator `x₀`
of least grading (`TauCeti.HeegaardRegionSystem.towerBottom_lensSpace`). For the diagram of
`S³ = L(1, 1)` with its single generator this is `gr(x₀) + 2`
(`TauCeti.HeegaardRegionSystem.towerBottom_lensSpace_one`), the degree `0` of Ozsváth and Szabó
when `x₀` has degree `0`; see `TauCeti.LowDimTopology.Heegaard.Flavor.Tower` for the conventions.

Each `ε`-class of this diagram consists of a single generator
(`TauCeti.HeegaardRegionSystem.epsilonClass_lensSpace_injective`), so the bottom of the tower in
the summand `HF⁺(c)` of a class `c` (`IsMaslovGrading.epsilonTowerBottom`, in
`TauCeti.LowDimTopology.Heegaard.Flavor.Summand`) is `gr(x) + 2` for the generator `x` of `c`
(`TauCeti.HeegaardRegionSystem.epsilonTowerBottom_lensSpace`). These are the bottoms of the `p`
towers of `L(p, q)`, one for each `ε`-class, relative to the grading `gr`; the absolute grading
that turns them into the correction terms is not part of this file.

In the convention of Ozsváth and Szabó for `HF⁺`
(`TauCeti.LowDimTopology.Heegaard.Flavor.PlusConvention`), the least degree of the image of `HF^∞`
is `gr(x₀)` for a generator `x₀` of least grading
(`TauCeti.HeegaardRegionSystem.isLeast_shiftedTowerDegrees_lensSpace`). For `S³` with its single
generator in degree `0`, the normalization of `HF̂(S³)`, this is `d(S³) = 0`
(`TauCeti.HeegaardRegionSystem.isLeast_shiftedTowerDegrees_lensSpace_one`). In the summand `HF⁺(c)`
of a class `c` (`TauCeti.LowDimTopology.Heegaard.Flavor.PlusConvention.Summand`), the least degree
of the image of `HF^∞` in their convention is `gr(x)` for the generator `x` of `c`
(`TauCeti.HeegaardRegionSystem.isLeast_shiftedEpsilonTowerDegrees_lensSpace`): the generator of
each `ε`-class lies at the bottom of its tower, one tower for each spin^c structure of `L(p, q)`.

## Main results

* `TauCeti.HeegaardRegionSystem.towerBottom_lensSpace`: the bottom of the tower for this diagram.
* `TauCeti.HeegaardRegionSystem.towerBottom_lensSpace_one`: the bottom of the tower for `S³`.
* `TauCeti.HeegaardRegionSystem.epsilonTowerBottom_lensSpace`: the bottom of the tower of each
  `ε`-class for this diagram.
* `TauCeti.HeegaardRegionSystem.isLeast_shiftedTowerDegrees_lensSpace`,
  `TauCeti.HeegaardRegionSystem.isLeast_shiftedTowerDegrees_lensSpace_one`: the bottom of the tower
  in the convention of Ozsváth and Szabó, for this diagram and for `S³`.
* `TauCeti.HeegaardRegionSystem.isLeast_shiftedEpsilonTowerDegrees_lensSpace`: the bottom of the
  tower of each `ε`-class in the convention of Ozsváth and Szabó.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p}

/-- **The bottom of the tower for the genus-one diagram of a lens space** is `gr(x₀) + 2` for a
generator `x₀` of least grading: the minus differential of this diagram vanishes. -/
theorem towerBottom_lensSpace {gr : (lensSpace p q r).Generator → ℚ}
    {hd : (lensSpace p q r).minusDifferential 1 ∘ₗ (lensSpace p q r).minusDifferential 1 = 0}
    {x₀ : (lensSpace p q r).Generator} (hx₀ : ∀ x, gr x₀ ≤ gr x) :
    (isMaslovGrading_lensSpace gr).towerBottom hd = gr x₀ + 2 :=
  (isMaslovGrading_lensSpace gr).towerBottom_eq_of_minusDifferential_eq_zero
    minusDifferential_lensSpace hx₀

/-- **The bottom of the tower for the genus-one diagram of `S³ = L(1, 1)`** is `gr(x₀) + 2` for its
single generator `x₀`. With `x₀` in degree `0`, the normalization of `HF̂(S³)`, this is `2`, the
degree `0` of Ozsváth and Szabó, and shifting the grading by `c` moves it to `2 + c`
(`IsMaslovGrading.towerBottom_add_const`). -/
theorem towerBottom_lensSpace_one {q : (ZMod 1)ˣ} {r : ZMod 1}
    (gr : (lensSpace 1 q r).Generator → ℚ)
    {hd : (lensSpace 1 q r).minusDifferential 1 ∘ₗ (lensSpace 1 q r).minusDifferential 1 = 0} :
    (isMaslovGrading_lensSpace gr).towerBottom hd = gr (lensSpaceGenerator 1 q r 0) + 2 := by
  refine towerBottom_lensSpace fun x => ?_
  obtain ⟨a, rfl⟩ := lensSpaceGenerator_bijective.2 x
  rw [Subsingleton.elim a 0]

/-- **The bottom of the tower of each `ε`-class for the genus-one diagram of a lens space** is
`gr(x) + 2` for the generator `x` of the class: the class consists of `x` alone, and the minus
differential of this diagram vanishes. -/
theorem epsilonTowerBottom_lensSpace [DecidableEq (lensSpace p q r).EpsilonClass]
    {gr : (lensSpace p q r).Generator → ℚ}
    {hd : (lensSpace p q r).minusDifferential 1 ∘ₗ (lensSpace p q r).minusDifferential 1 = 0}
    (x : (lensSpace p q r).Generator) :
    (isMaslovGrading_lensSpace gr).epsilonTowerBottom hd ((lensSpace p q r).epsilonClass x) =
      gr x + 2 :=
  (isMaslovGrading_lensSpace gr).epsilonTowerBottom_eq_of_minusDifferential_eq_zero
    minusDifferential_lensSpace fun _ hy => (epsilonClass_lensSpace_injective hy) ▸ le_rfl

/-- **The bottom of the tower of Ozsváth and Szabó for the genus-one diagram of a lens space** is
`gr(x₀)` for a generator `x₀` of least grading: in their convention the class of `x₀` itself lies
at the bottom of its tower. -/
theorem isLeast_shiftedTowerDegrees_lensSpace {gr : (lensSpace p q r).Generator → ℚ}
    {hd : (lensSpace p q r).minusDifferential 1 ∘ₗ (lensSpace p q r).minusDifferential 1 = 0}
    {x₀ : (lensSpace p q r).Generator} (hx₀ : ∀ x, gr x₀ ≤ gr x) :
    IsLeast ((isMaslovGrading_lensSpace gr).shiftedTowerDegrees hd) (gr x₀) :=
  (isMaslovGrading_lensSpace gr).isLeast_shiftedTowerDegrees_of_minusDifferential_eq_zero
    minusDifferential_lensSpace hx₀

/-- **The bottom of the tower of Ozsváth and Szabó of each `ε`-class for the genus-one diagram of
a lens space** is `gr(x)` for the generator `x` of the class: the class consists of `x` alone, and
the minus differential of this diagram vanishes. -/
theorem isLeast_shiftedEpsilonTowerDegrees_lensSpace [DecidableEq (lensSpace p q r).EpsilonClass]
    {gr : (lensSpace p q r).Generator → ℚ}
    {hd : (lensSpace p q r).minusDifferential 1 ∘ₗ (lensSpace p q r).minusDifferential 1 = 0}
    (x : (lensSpace p q r).Generator) :
    IsLeast ((isMaslovGrading_lensSpace gr).shiftedEpsilonTowerDegrees hd
      ((lensSpace p q r).epsilonClass x)) (gr x) :=
  (isMaslovGrading_lensSpace gr).isLeast_shiftedEpsilonTowerDegrees_of_minusDifferential_eq_zero
    minusDifferential_lensSpace fun _ hy => (epsilonClass_lensSpace_injective hy) ▸ le_rfl

/-- **The tower bottom of Ozsváth and Szabó for `S³ = L(1, 1)` is the degree of its generator.**
On the genus-one diagram of `S³ = L(1, 1)`, in the convention of Ozsváth and Szabó, the least
degree of the image of `HF^∞` in `HF⁺` is the degree `gr(x₀)` of the single generator `x₀`, for any
grading `gr`. For the grading normalized by putting the generator of `HF̂(S³)` in degree `0` this
is `0`, the value `d(S³) = 0`; shifting the grading by `c` moves it to `c`. -/
theorem isLeast_shiftedTowerDegrees_lensSpace_one {q : (ZMod 1)ˣ} {r : ZMod 1}
    (gr : (lensSpace 1 q r).Generator → ℚ)
    {hd : (lensSpace 1 q r).minusDifferential 1 ∘ₗ (lensSpace 1 q r).minusDifferential 1 = 0} :
    IsLeast ((isMaslovGrading_lensSpace gr).shiftedTowerDegrees hd)
      (gr (lensSpaceGenerator 1 q r 0)) := by
  refine isLeast_shiftedTowerDegrees_lensSpace fun x => ?_
  obtain ⟨a, rfl⟩ := lensSpaceGenerator_bijective.2 x
  rw [Subsingleton.elim a 0]

end HeegaardRegionSystem

end TauCeti
