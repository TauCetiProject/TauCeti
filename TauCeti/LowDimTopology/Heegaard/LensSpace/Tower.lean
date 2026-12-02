/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Tower
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram

/-!
# The bottom of the tower for the genus-one diagrams of lens spaces

On the genus-one diagram `TauCeti.HeegaardRegionSystem.lensSpace p q r` of `L(p, q)` a domain
joins only a generator to itself, and is then a multiple of the whole surface. So every function
of the generators is a Maslov grading (`TauCeti.HeegaardRegionSystem.isMaslovGrading_lensSpace`).
The minus differential of this diagram vanishes, so the bottom of the image of `HF^∞` in `HF⁺`
(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom`) is `gr(x₀) + 2` for a generator `x₀`
of least grading (`TauCeti.HeegaardRegionSystem.towerBottom_lensSpace`). For the diagram of
`S³ = L(1, 1)` with its single generator this is `gr(x₀) + 2`
(`TauCeti.HeegaardRegionSystem.towerBottom_lensSpace_one`), the degree `0` of Ozsváth and Szabó
when `x₀` has degree `0`; see `TauCeti.LowDimTopology.Heegaard.Flavor.Tower` for the conventions.

## Main results

* `TauCeti.HeegaardRegionSystem.isMaslovGrading_lensSpace`: every function of the generators of
  the genus-one diagram of `L(p, q)` is a Maslov grading.
* `TauCeti.HeegaardRegionSystem.towerBottom_lensSpace`: the bottom of the tower for this diagram.
* `TauCeti.HeegaardRegionSystem.towerBottom_lensSpace_one`: the bottom of the tower for `S³`.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p}

/-- On the genus-one diagram of `L(p, q)` **every function of the generators is a Maslov
grading**: a domain joins only a generator to itself, and is then a multiple `m Σ` of the whole
surface, with `μ(m Σ) = 2 m = 2 n_z(m Σ)`. -/
theorem isMaslovGrading_lensSpace (gr : (lensSpace p q r).Generator → ℚ) :
    (lensSpace p q r).IsMaslovGrading 1 gr where
  sub_eq {x y D} hD := by
    obtain rfl := exists_isDomainBetween_lensSpace_iff.mp ⟨D, hD⟩
    have hP := (isDomainBetween_self_iff_sub_smul_one_mem_periodicDomains ()).mp hD
    rw [periodicDomains_lensSpace, AddSubgroup.mem_bot, sub_eq_zero] at hP
    rw [hP, map_zsmul, maslovIndex_one_eq_two (by simp [ZMod.card]) x x, zsmul_eq_mul]
    simp only [sub_self, lensSpace_basepoint, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.univ_unique, Finset.sum_singleton]
    ring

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

end HeegaardRegionSystem

end TauCeti
