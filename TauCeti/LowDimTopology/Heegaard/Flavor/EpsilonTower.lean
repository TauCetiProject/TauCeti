/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Idempotent
public import TauCeti.LowDimTopology.Heegaard.Flavor.Summand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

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
For a rational homology sphere `HF^∞(Y, s)` has rank one, and the least degree of this one tower
gives the correction term `d(Y, s)`. Its relative version here is
`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom`: on a diagram whose domain counts
agree with the holomorphic differential, `d(Y, s)` is `epsilonTowerBottom - 2` for the absolute
grading, a normalization that is not part of this file.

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
* **Rank one.** When `HF⁻(c)` has rank one, as for a rational homology sphere, the image is a
  single tower, whose classes killed by `U` are `0` and the class of `U⁻¹`
  (`TauCeti.HeegaardRegionSystem.eq_of_X_smul_eq_zero_of_finrank_eq_one`).
* **The degrees of the tower.** For a Maslov grading, `U` lowers degrees by two, so it kills the
  classes of the tower of `c` at its bottom
  (`IsMaslovGrading.X_smul_eq_zero_of_mem_plusHomologyGrading_piece_epsilonTowerBottom`). In rank
  one these span the `U`-kernel of the tower, so a nonzero class of the tower killed by `U` lies at
  the bottom (`IsMaslovGrading.eq_epsilonTowerBottom_of_X_smul_eq_zero`). Every class of the tower
  is killed by a power of `U`, and the last nonzero power lies at the bottom
  (`IsMaslovGrading.exists_lt_eq_epsilonTowerBottom_add_two_mul`); so in rank one the tower degrees
  are exactly `epsilonTowerBottom + 2 k`, `k : ℕ`
  (`IsMaslovGrading.epsilonTowerDegrees_eq_range_of_finrank_eq_one`). The non-torsion degrees of
  `HF⁻(c)` are computed from this in `TauCeti.LowDimTopology.Heegaard.Flavor.NonTorsion`.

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
* `TauCeti.HeegaardRegionSystem.eq_of_X_smul_eq_zero_of_finrank_eq_one`: when `HF⁻(c)` has rank
  one, the classes of this tower killed by `U` form a line.
* `TauCeti.HeegaardRegionSystem.range_infinityToPlus_inf_plusHomologySummand_eq_bot_iff` and
  `HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_nonempty_iff_finrank_ne_zero`: the
  tower of `c` is empty exactly when `HF⁻(c)` has rank zero.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.eq_epsilonTowerBottom_of_X_smul_eq_zero`: in rank
  one, a nonzero class of the tower killed by `U` lies at the bottom.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_eq_range_of_finrank_eq_one`:
  in rank one, the tower degrees are `epsilonTowerBottom + 2 k`.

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
from `HF⁻(c)`. -/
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
`HF⁺(c)`. -/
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
`HF⁻(c)` over `(ZMod 2)[U]`. -/
theorem nonempty_range_infinityToPlus_inf_plusHomologySummand_linearEquiv_pi (c : H.EpsilonClass) :
    Nonempty (↥(LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c) ≃ₗ[(ZMod 2)[X]]
      (Fin (Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c)) →
        (ZMod 2)[T;T⁻¹] ⧸ LinearMap.range (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]))) := by
  have := isLocalizedModule_minusToInfinitySummand hd c
  obtain ⟨e⟩ := IsLocalizedModule.nonempty_range_linearEquiv_pi_of_exact irreducible_X _
    (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹])
    (exact_minusToInfinitySummand_infinityToPlusSummand hd c)
  exact ⟨((Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).trans
    (LinearEquiv.ofEq _ _ (map_range_infinityToPlusSummand hd c))).symm.trans e⟩

/-- **The image of `HF^∞` in `HF⁺(c)` vanishes exactly when `HF⁻(c)` has rank zero** over
`(ZMod 2)[U]`. -/
theorem range_infinityToPlus_inf_plusHomologySummand_eq_bot_iff (c : H.EpsilonClass) :
    LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c = ⊥ ↔
      Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 0 := by
  have := isLocalizedModule_minusToInfinitySummand hd c
  rw [← map_range_infinityToPlusSummand, ← Submodule.map_bot (H.plusHomologySummand hd c).subtype,
    (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff]
  exact IsLocalizedModule.range_eq_bot_iff_of_exact irreducible_X _
    (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹])
    (exact_minusToInfinitySummand_infinityToPlusSummand hd c)

/-- **The tower of a class of rank one has a one-dimensional `U`-kernel.** If `HF⁻(c)` has rank
one over `(ZMod 2)[U]`, two nonzero classes of `HF⁺(c)` coming from `HF^∞` and killed by `U` are
equal: these classes form a single tower `(ZMod 2)[U, U⁻¹] ⧸ (ZMod 2)[U]`, in which the classes
killed by `U` are the multiples of the class of `U⁻¹`. -/
theorem eq_of_X_smul_eq_zero_of_finrank_eq_one {c : H.EpsilonClass}
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1)
    {y₁ y₂ : H.plusHomology χ hd}
    (hy₁ : y₁ ∈ LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c)
    (hy₂ : y₂ ∈ LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c)
    (hX₁ : (X : (ZMod 2)[X]) • y₁ = 0) (hX₂ : (X : (ZMod 2)[X]) • y₂ = 0) (h₁ : y₁ ≠ 0)
    (h₂ : y₂ ≠ 0) : y₁ = y₂ := by
  obtain ⟨e⟩ := nonempty_range_infinityToPlus_inf_plusHomologySummand_linearEquiv_pi hd c
  rw [hc] at e
  let e' := e.trans (LinearEquiv.funUnique (Fin 1) (ZMod 2)[X] _)
  -- A nonzero class killed by `U` corresponds to the class of `U⁻¹`, the only nonzero multiple.
  have key (y : ↥(LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c))
      (hX : (X : (ZMod 2)[X]) • y = 0) (h0 : y ≠ 0) :
      e' y = Submodule.Quotient.mk (T (-1)) := by
    obtain ⟨a, ha⟩ :=
      (LaurentPolynomial.X_smul_eq_zero_iff_exists_eq_C_smul_mk_T_neg_one (t := e' y)).mp
        (by rw [← map_smul, hX, map_zero])
    obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
    · exact absurd (e'.injective (by rw [ha, map_zero, zero_smul, map_zero])) h0
    · rwa [map_one, one_smul] at ha
  exact congrArg Subtype.val (e'.injective <|
    (key ⟨y₁, hy₁⟩ (Subtype.ext hX₁) (by simpa using h₁)).trans
      (key ⟨y₂, hy₂⟩ (Subtype.ext hX₂) (by simpa using h₂)).symm)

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

/-- **The bottom of the tower of `c` is killed by `U`.** `U` maps a class of the tower of `c` at
the bottom into the tower of `c` in degree two lower, where it vanishes. -/
theorem X_smul_eq_zero_of_mem_plusHomologyGrading_piece_epsilonTowerBottom
    (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass} {y : H.plusHomology χ hd}
    (hy : y ∈ (h.plusHomologyGrading hd).piece (h.epsilonTowerBottom hd c))
    (hyr : y ∈ LinearMap.range (H.infinityToPlus hd)) (hyc : y ∈ H.plusHomologySummand hd c) :
    (X : (ZMod 2)[X]) • y = 0 := by
  by_contra hXy
  have hle := h.epsilonTowerBottom_le (q := h.epsilonTowerBottom hd c - 2)
    (h.mem_epsilonTowerDegrees_iff.mpr ⟨_, h.X_smul_mem_plusHomologyGrading_piece hy,
      Submodule.smul_mem _ _ hyr, Submodule.smul_mem _ _ hyc, hXy⟩)
  linarith

variable {c : H.EpsilonClass}

/-- **In rank one, the `U`-kernel of the tower of `c` lies at the bottom.** If `HF⁻(c)` has rank
one, a nonzero class of the tower of `c` of degree `q` killed by `U` has `q = epsilonTowerBottom`:
the tower has a one-dimensional `U`-kernel, which contains the nonzero classes at the bottom. -/
theorem eq_epsilonTowerBottom_of_X_smul_eq_zero (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) {q : ℚ}
    {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q)
    (hyr : y ∈ LinearMap.range (H.infinityToPlus hd)) (hyc : y ∈ H.plusHomologySummand hd c)
    (hX : (X : (ZMod 2)[X]) • y = 0) (hy0 : y ≠ 0) : q = h.epsilonTowerBottom hd c := by
  obtain ⟨z, hz, hzr, hzc, hz0⟩ := h.mem_epsilonTowerDegrees_iff.mp
    (h.isLeast_epsilonTowerBottom ⟨q, h.mem_epsilonTowerDegrees_iff.mpr ⟨y, hy, hyr, hyc, hy0⟩⟩).1
  obtain rfl := eq_of_X_smul_eq_zero_of_finrank_eq_one hd hc ⟨hyr, hyc⟩ ⟨hzr, hzc⟩ hX
    (h.X_smul_eq_zero_of_mem_plusHomologyGrading_piece_epsilonTowerBottom hz hzr hzc) hy0 hz0
  by_contra hq
  exact hy0 (by rw [← DirectSum.decompose_of_mem_same _ hy, DirectSum.decompose_of_mem_ne _ hz
    (Ne.symm hq)])

/-- In rank one, a nonzero class of the tower of `c` of degree `q` killed by `U ^ N` has
`q = epsilonTowerBottom + 2 k` for some `k < N`: if `U ^ (k + 1)` is the least power of `U`
killing it, then `U ^ k` times it is a nonzero class of degree `q - 2 k` killed by `U`. -/
theorem exists_lt_eq_epsilonTowerBottom_add_two_mul (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) {q : ℚ}
    {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q)
    (hyr : y ∈ LinearMap.range (H.infinityToPlus hd)) (hyc : y ∈ H.plusHomologySummand hd c)
    (hy0 : y ≠ 0) {N : ℕ} (hN : (X : (ZMod 2)[X]) ^ N • y = 0) :
    ∃ k < N, q = h.epsilonTowerBottom hd c + 2 * k := by
  classical
  have hex : ∃ m, (X : (ZMod 2)[X]) ^ m • y = 0 := ⟨N, hN⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => hy0 (by simpa [h0] using Nat.find_spec hex)
  have hkN : k < N := by have := Nat.find_min' hex hN; omega
  refine ⟨k, hkN, ?_⟩
  have hdeg := h.eq_epsilonTowerBottom_of_X_smul_eq_zero hc
    (h.X_pow_smul_mem_plusHomologyGrading_piece hy k) (Submodule.smul_mem _ _ hyr)
    (Submodule.smul_mem _ _ hyc) (by rw [← mul_smul, ← pow_succ', ← hk]; exact Nat.find_spec hex)
    (Nat.find_min hex (by omega))
  linarith

/-- **The tower degrees of a class of rank one.** If `HF⁻(c)` has rank one, the degrees of the
tower of `c` are exactly `epsilonTowerBottom + 2 k` for `k : ℕ`. -/
theorem epsilonTowerDegrees_eq_range_of_finrank_eq_one (h : H.IsMaslovGrading χ gr)
    (hc : Module.finrank (ZMod 2)[X] (H.minusHomologySummand hd c) = 1) :
    h.epsilonTowerDegrees hd c = Set.range fun k : ℕ => h.epsilonTowerBottom hd c + 2 * k := by
  have hne : (h.epsilonTowerDegrees hd c).Nonempty :=
    (h.epsilonTowerDegrees_nonempty_iff_finrank_ne_zero c).mpr (by rw [hc]; exact one_ne_zero)
  ext q
  refine ⟨fun hq => ?_, ?_⟩
  · obtain ⟨y, hy, hyr, hyc, hy0⟩ := h.mem_epsilonTowerDegrees_iff.mp hq
    obtain ⟨b, rfl⟩ := id hyr
    obtain ⟨N, hN⟩ := exists_X_pow_smul_infinityToPlus_eq_zero hd b
    obtain ⟨k, -, rfl⟩ := h.exists_lt_eq_epsilonTowerBottom_add_two_mul hc hy hyr hyc hy0 hN
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact h.epsilonTowerBottom_add_two_mul_mem_epsilonTowerDegrees hne k

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
