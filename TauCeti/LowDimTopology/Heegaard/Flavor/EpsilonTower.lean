/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Idempotent
public import TauCeti.LowDimTopology.Heegaard.Flavor.Summand
import Mathlib.Algebra.Field.ZMod

/-!
# The towers of the `ε`-class summands of `HF⁺`

Let `H` be a Heegaard diagram, given by its region incidence data `TauCeti.HeegaardRegionSystem`,
whose combinatorial minus differential squares to zero. The image of `HF^∞` in `HF⁺` is a direct
sum of towers `(ZMod 2)[U, U⁻¹] ⧸ (ZMod 2)[U]`, one for each unit of rank of `HF⁻` over
`(ZMod 2)[U]` (`TauCeti.HeegaardRegionSystem.nonempty_range_infinityToPlus_linearEquiv_pi`). This
file proves the same statement in the summand of each `ε`-class `c` of generators, which on an
actual diagram is the spin^c structure `s` represented by `c`: the image of `HF^∞` in `HF⁺(c)` is
a direct sum of towers, one for each unit of rank of `HF⁻(c)`
(`HeegaardRegionSystem.nonempty_range_infinityToPlus_inf_plusHomologySummand_linearEquiv_pi`).
For a rational homology sphere `HF^∞(Y, s)` has rank one, and the least degree of this one tower is
the correction term `d(Y, s)`, whose relative version is
`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom`.

* **The maps of a class.** The summands `HF⁻(c)`, `HF^∞(c)` and `HF⁺(c)` are the images of the
  projections induced by the projection of a chain onto the generators of `c`
  (`TauCeti.LowDimTopology.Heegaard.Flavor.Summand`). The maps `HF⁻ → HF^∞ → HF⁺` commute with
  these projections, so they restrict to maps `HF⁻(c) → HF^∞(c) → HF⁺(c)`
  (`TauCeti.HeegaardRegionSystem.minusToInfinitySummand`,
  `TauCeti.HeegaardRegionSystem.infinityToPlusSummand`).
* **Localization and exactness by class.** Since `HF⁻ → HF^∞` is the localization at the powers of
  `U`, so is its restriction `HF⁻(c) → HF^∞(c)`
  (`TauCeti.HeegaardRegionSystem.isLocalizedModule_minusToInfinitySummand`, by
  `IsLocalizedModule.restrict`), and exactness at `HF^∞` restricts to exactness at `HF^∞(c)`
  (`TauCeti.HeegaardRegionSystem.exact_minusToInfinitySummand_infinityToPlusSummand`).
* **The towers of a class.** The image of `HF^∞(c) → HF⁺(c)` is the part of the image of `HF^∞`
  lying in `HF⁺(c)` (`TauCeti.HeegaardRegionSystem.map_range_infinityToPlusSummand`), and by
  exactness it is the cokernel of the localization `HF⁻(c) → U⁻¹ HF⁻(c)`. Hence it is a direct sum
  of `r` towers, with `r` the rank of `HF⁻(c)` over `(ZMod 2)[U]`. It vanishes exactly when
  `HF⁻(c)` has rank zero
  (`TauCeti.HeegaardRegionSystem.range_infinityToPlus_inf_plusHomologySummand_eq_bot_iff`); so,
  for a Maslov grading, the tower degrees of `c` are nonempty exactly when `HF⁻(c)` has positive
  rank
  (`HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_nonempty_iff_finrank_ne_zero`),
  and only then is the bottom `IsMaslovGrading.epsilonTowerBottom` of the tower of `c` the least
  degree of an actual class.

As in `TauCeti.LowDimTopology.Heegaard.Flavor.Homology`, the complexes count domains, and
`∂⁻ ∘ ∂⁻ = 0` is a hypothesis.

## Main definitions

* `TauCeti.HeegaardRegionSystem.minusToInfinitySummand`,
  `TauCeti.HeegaardRegionSystem.infinityToPlusSummand`: the maps `HF⁻(c) → HF^∞(c) → HF⁺(c)`.

## Main results

* `TauCeti.HeegaardRegionSystem.isLocalizedModule_minusToInfinitySummand`: `HF^∞(c)` is the
  localization of `HF⁻(c)` at the powers of `U`.
* `TauCeti.HeegaardRegionSystem.exact_minusToInfinitySummand_infinityToPlusSummand`: exactness at
  `HF^∞(c)`.
* `HeegaardRegionSystem.nonempty_range_infinityToPlus_inf_plusHomologySummand_linearEquiv_pi`:
  the image of `HF^∞` in `HF⁺(c)` is a direct sum of towers, one for each unit of rank of `HF⁻(c)`.
* `TauCeti.HeegaardRegionSystem.range_infinityToPlus_inf_plusHomologySummand_eq_bot_iff` and
  `HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_nonempty_iff_finrank_ne_zero`: the
  tower of `c` is empty exactly when `HF⁻(c)` has rank zero.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the splitting
  `CF^∞(Y) = ⊕_s CF^∞(Y, s)` along spin^c structures, and its flavors).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4 (the tower `𝒯⁺` in `HF⁺(Y, s)` as
  the image of `HF^∞(Y, s)`, and Definition 4.1 of `d(Y, s)` as its least grading).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} [DecidableEq H.EpsilonClass]
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}

variable (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-- The map `HF⁻(c) → HF^∞(c)` restricting `HF⁻ → HF^∞` to the summands of the `ε`-class `c`. -/
noncomputable def minusToInfinitySummand (c : H.EpsilonClass) :
    H.minusHomologySummand hd c →ₗ[(ZMod 2)[X]] H.infinityHomologySummand hd c :=
  (H.minusToInfinity hd).restrict fun _ ha => mem_infinityHomologySummand_iff.mpr <| by
    rw [← minusToInfinity_minusHomologyProjection, mem_minusHomologySummand_iff.mp ha]

/-- The map `HF^∞(c) → HF⁺(c)` restricting `HF^∞ → HF⁺` to the summands of the `ε`-class `c`. -/
noncomputable def infinityToPlusSummand (c : H.EpsilonClass) :
    H.infinityHomologySummand hd c →ₗ[(ZMod 2)[X]] H.plusHomologySummand hd c :=
  (H.infinityToPlus hd).restrict fun _ hb => mem_plusHomologySummand_iff.mpr <| by
    rw [← infinityToPlus_infinityHomologyProjection, mem_infinityHomologySummand_iff.mp hb]

@[simp]
theorem coe_minusToInfinitySummand_apply (c : H.EpsilonClass) (a : H.minusHomologySummand hd c) :
    (H.minusToInfinitySummand hd c a : H.infinityHomology χ hd) = H.minusToInfinity hd a :=
  (rfl)

@[simp]
theorem coe_infinityToPlusSummand_apply (c : H.EpsilonClass)
    (b : H.infinityHomologySummand hd c) :
    (H.infinityToPlusSummand hd c b : H.plusHomology χ hd) = H.infinityToPlus hd b :=
  (rfl)

/-- **`HF^∞(c)` is the localization of `HF⁻(c)` at the powers of `U`**, as the restriction of the
localization `HF⁻ → HF^∞` to the images of compatible idempotents. -/
theorem isLocalizedModule_minusToInfinitySummand (c : H.EpsilonClass) :
    IsLocalizedModule (Submonoid.powers (X : (ZMod 2)[X])) (H.minusToInfinitySummand hd c) := by
  have := isLocalizedModule_minusToInfinity hd
  exact IsLocalizedModule.restrict _ (minusHomologyProjection_mem_minusHomologySummand hd c)
    (infinityHomologyProjection_mem_infinityHomologySummand hd c)
    (fun _ hb => mem_infinityHomologySummand_iff.mp hb) _
    (LinearMap.ext (minusToInfinity_minusHomologyProjection hd c))

/-- **Exactness at `HF^∞(c)`.** A class of `HF^∞(c)` vanishes in `HF⁺(c)` exactly when it comes
from `HF⁻(c)`: a class `b = f(a)` of `HF^∞(c)` is also `p(b) = f(p(a))` for the projections `p`. -/
theorem exact_minusToInfinitySummand_infinityToPlusSummand (c : H.EpsilonClass) :
    Function.Exact (H.minusToInfinitySummand hd c) (H.infinityToPlusSummand hd c) := by
  rintro ⟨b, hb⟩
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (exact_minusToInfinity_infinityToPlus hd b).mp (congrArg Subtype.val h0)
    refine ⟨⟨_, minusHomologyProjection_mem_minusHomologySummand hd c a⟩, Subtype.ext ?_⟩
    rw [coe_minusToInfinitySummand_apply, minusToInfinity_minusHomologyProjection, ha]
    exact mem_infinityHomologySummand_iff.mp hb
  · rintro ⟨a, ha⟩
    exact Subtype.ext ((exact_minusToInfinity_infinityToPlus hd b).mpr
      ⟨a, congrArg Subtype.val ha⟩)

/-- The image of `HF^∞(c) → HF⁺(c)` is the part of the image of `HF^∞ → HF⁺` lying in the summand
`HF⁺(c)`: a class `y = g(b)` of `HF⁺(c)` is also `p(y) = g(p(b))` for the projections `p`. -/
theorem map_range_infinityToPlusSummand (c : H.EpsilonClass) :
    (LinearMap.range (H.infinityToPlusSummand hd c)).map (H.plusHomologySummand hd c).subtype =
      LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c := by
  refine le_antisymm ?_ fun y ⟨⟨b, hb⟩, hy⟩ => ?_
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨⟨_, rfl⟩, (H.infinityToPlusSummand hd c b).property⟩
  · refine ⟨⟨y, hy⟩, ⟨⟨_, infinityHomologyProjection_mem_infinityHomologySummand hd c b⟩,
      Subtype.ext ?_⟩, rfl⟩
    rw [coe_infinityToPlusSummand_apply, infinityToPlus_infinityHomologyProjection, hb]
    exact mem_plusHomologySummand_iff.mp hy

/-- **The image of `HF^∞` in `HF⁺(c)` is a sum of towers.** For each `ε`-class `c`, the classes of
the summand `HF⁺(c)` coming from `HF^∞` form a `(ZMod 2)[U]`-module isomorphic to the direct sum of
`r` copies of the tower `(ZMod 2)[U, U⁻¹] ⧸ (ZMod 2)[U]`, where `r` is the rank of the summand
`HF⁻(c)` over `(ZMod 2)[U]`. By exactness at `HF^∞(c)` this part of the image is the cokernel of
the localization `HF⁻(c) → HF^∞(c)` at the powers of `U`, in which the `U`-torsion of `HF⁻(c)` dies
and each free summand contributes a tower. -/
theorem nonempty_range_infinityToPlus_inf_plusHomologySummand_linearEquiv_pi (c : H.EpsilonClass) :
    Nonempty (↥(LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c) ≃ₗ[(ZMod 2)[X]]
      (Fin (Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c)) →
        (ZMod 2)[T;T⁻¹] ⧸ LinearMap.range (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]))) := by
  have := isLocalizedModule_minusToInfinitySummand hd c
  obtain ⟨e⟩ := IsLocalizedModule.nonempty_quotient_range_linearEquiv_pi irreducible_X
    (H.minusToInfinitySummand hd c) (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹])
  rw [← (exact_minusToInfinitySummand_infinityToPlusSummand hd c).linearMap_ker_eq] at e
  refine ⟨((Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).trans
    (LinearEquiv.ofEq _ _ (map_range_infinityToPlusSummand hd c))).symm.trans
    ((H.infinityToPlusSummand hd c).quotKerEquivRange.symm.trans e)⟩

/-- **The image of `HF^∞` in `HF⁺(c)` vanishes exactly when `HF⁻(c)` has rank zero** over
`(ZMod 2)[U]`: it is a sum of one tower for each unit of rank of `HF⁻(c)`, and the tower is
nonzero. -/
theorem range_infinityToPlus_inf_plusHomologySummand_eq_bot_iff (c : H.EpsilonClass) :
    LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c = ⊥ ↔
      Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 0 := by
  obtain ⟨e⟩ := nonempty_range_infinityToPlus_inf_plusHomologySummand_linearEquiv_pi hd c
  have := nontrivial_quotient_range_algebraLinearMap (K := ZMod 2)
  rw [← not_iff_not, ← Ne, ← Submodule.nontrivial_iff_ne_bot, e.toEquiv.nontrivial_congr]
  refine ⟨fun hne hr => ?_, fun hr => Pi.nontrivial_at (⟨0, Nat.pos_of_ne_zero hr⟩ : Fin _)⟩
  rw [hr] at hne
  exact not_nontrivial _ hne

namespace IsMaslovGrading

variable {gr : H.Generator → ℚ} {hd}

/-- **The tower of `c` is nonempty exactly when `HF⁻(c)` has positive rank** over `(ZMod 2)[U]`.
So the bottom `IsMaslovGrading.epsilonTowerBottom` of the tower of `c` is the least degree of a
class of `HF⁺(c)` coming from `HF^∞` exactly when `HF⁻(c)` has positive rank, and it is `0` by
convention otherwise. -/
theorem epsilonTowerDegrees_nonempty_iff_finrank_ne_zero (h : H.IsMaslovGrading χ gr)
    (c : H.EpsilonClass) :
    (h.epsilonTowerDegrees hd c).Nonempty ↔
      Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) ≠ 0 := by
  rw [h.epsilonTowerDegrees_nonempty_iff, Ne, Ne,
    range_infinityToPlus_inf_plusHomologySummand_eq_bot_iff]

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
