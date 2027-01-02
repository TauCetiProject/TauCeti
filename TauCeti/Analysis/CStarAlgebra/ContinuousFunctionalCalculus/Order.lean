/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Order properties of star-ordered algebras with a continuous functional calculus

In a star-ordered algebra `A` carrying a continuous functional calculus over a star-ordered
scalar semiring `R`, `TauCeti.starModule_of_cfc` gives `StarModule R A`, so `A` is an ordered
`R`-module (`TauCeti.isOrderedModule_of_cfc`) without needing a separate `StarModule R A`
assumption.

Over `ℝ`, the square-root congruence argument also generalizes Mathlib's C⋆-algebra theorems
`IsStrictlyPositive.add_nonneg` and `IsStrictlyPositive.nonneg_add` to arbitrary star-ordered
algebras with a real continuous functional calculus (`IsStrictlyPositive.add_nonneg_of_cfc`,
`IsStrictlyPositive.nonneg_add_of_cfc`): if `a` is strictly positive and `0 ≤ b`, then
`a + b = √a (1 + √a⁻¹ b √a⁻¹) √a` is strictly positive. Consequently the cone
`{p : A | IsStrictlyPositive p}` of strictly positive elements is convex over `ℝ`
(`TauCeti.convex_setOf_isStrictlyPositive`).

## Main declarations

* `TauCeti.CStarAlgebra.norm_mul_sq_le_of_nonneg_of_le`: control of `S * y` by `T * y` for
  `0 ≤ S ≤ T`.

* `TauCeti.isOrderedModule_of_cfc`: a star-ordered algebra with a continuous functional calculus
  over a star-ordered scalar semiring `R` is an ordered `R`-module.
* `IsStrictlyPositive.add_nonneg_of_cfc`, `IsStrictlyPositive.nonneg_add_of_cfc`: adding a
  nonnegative element to a strictly positive element (on either side) yields a strictly positive
  element in any real-CFC star-ordered algebra.
* `TauCeti.convex_setOf_isStrictlyPositive`: `{p : A | IsStrictlyPositive p}` is convex over `ℝ`.
* `CStarAlgebra.norm_mem_quasispectrum_of_nonneg`: the norm of a nonnegative element of a
  C⋆-algebra, unital or not, belongs to its quasispectrum.
* `CStarAlgebra.star_mul_self_mul_self_le`: `(a⋆a)² ≤ ‖a‖² • a⋆a` in a C⋆-algebra, unital or not.
* `IsSelfAdjoint.le_norm_smul_one`: a self-adjoint element of a unital C⋆-algebra is at most
  its norm times `1`.
* `Monotone.exists_eventually_norm_le`: a monotone net in a C⋆-algebra that is bounded above is
  bounded in norm from some index on.
-/

public section

namespace TauCeti

section OrderedModule

variable {R A : Type*} [CommSemiring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R]
  [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra R A]

/-- In a star-ordered algebra carrying a continuous functional calculus over a star-ordered
scalar semiring `R`, the scalar action makes `A` an ordered `R`-module without requiring an
explicit `StarModule R A` instance. -/
theorem isOrderedModule_of_cfc {p : A → Prop} [ContinuousFunctionalCalculus R A p] :
    IsOrderedModule R A :=
  have : StarModule R A := starModule_of_cfc (p := p)
  inferInstance

end OrderedModule

end TauCeti

section StrictPositivity

variable {A : Type*} [Ring A] [PartialOrder A] [StarRing A] [StarOrderedRing A]
  [TopologicalSpace A] [Algebra ℝ A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [NonnegSpectrumClass ℝ A] [IsSemitopologicalRing A] [T2Space A]

/-- Adding a nonnegative element `b` to a strictly positive element `a` in a real-CFC star-ordered
algebra yields a strictly positive element `a + b` (generalizing `IsStrictlyPositive.add_nonneg`
from C⋆-algebras to any algebra with a real continuous functional calculus). -/
theorem IsStrictlyPositive.add_nonneg_of_cfc {a b : A} (ha : IsStrictlyPositive a) (hb : 0 ≤ b) :
    IsStrictlyPositive (a + b) := by
  have hs : IsStrictlyPositive (CFC.sqrt a) := ha.sqrt
  let u : Aˣ := hs.isUnit.unit
  have hu_sa : IsSelfAdjoint (u : A) := hs.isSelfAdjoint
  have hinv_sa : IsSelfAdjoint (↑u⁻¹ : A) := Units.isSelfAdjoint_coe_inv hu_sa
  let q : A := (↑u⁻¹ : A) * b * star (↑u⁻¹ : A)
  have hq0 : 0 ≤ q := star_right_conjugate_nonneg hb (↑u⁻¹ : A)
  have h1q : IsStrictlyPositive (1 + q) := by
    have hcfc : cfc (fun x : ℝ ↦ 1 + x) q = 1 + q := by
      rw [cfc_add .., cfc_const _ _ hq0.isSelfAdjoint, cfc_id' ℝ q, Algebra.algebraMap_eq_smul_one,
        one_smul]
    rw [← hcfc]
    exact (cfc_isStrictlyPositive_iff (fun x : ℝ ↦ 1 + x) q).2 fun x hx ↦
      add_pos_of_pos_of_nonneg one_pos (spectrum_nonneg_of_nonneg hq0 hx)
  have hconj : (u : A) * (1 + q) * (u : A) = a + b := by
    have huu : (u : A) * (u : A) = a := by
      simpa only [u, IsUnit.unit_spec] using CFC.sqrt_mul_sqrt_self a ha.nonneg
    calc (u : A) * (1 + q) * (u : A)
        = (u : A) * (u : A) + ((u : A) * ↑u⁻¹) * b * (↑u⁻¹ * (u : A)) := by
            simp only [q, hinv_sa.star_eq, mul_add, add_mul, mul_one, mul_assoc]
      _ = a + b := by rw [huu, u.mul_inv, u.inv_mul, one_mul, mul_one]
  rw [← hconj]
  exact IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint (1 + q) (u : A) u.isUnit hu_sa h1q

/-- Adding a strictly positive element `b` to a nonnegative element `a` in a real-CFC star-ordered
algebra yields a strictly positive element `a + b` (generalizing `IsStrictlyPositive.nonneg_add`
from C⋆-algebras to any algebra with a real continuous functional calculus). -/
theorem IsStrictlyPositive.nonneg_add_of_cfc {a b : A} (ha : 0 ≤ a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (a + b) :=
  add_comm b a ▸ hb.add_nonneg_of_cfc ha

/-- The cone `{p : A | IsStrictlyPositive p}` of strictly positive elements is convex over `ℝ`. -/
theorem TauCeti.convex_setOf_isStrictlyPositive : Convex ℝ {p : A | IsStrictlyPositive p} := by
  have : IsOrderedModule ℝ A := TauCeti.isOrderedModule_of_cfc
  rw [convex_iff_forall_pos]
  intro p hp q hq u v hu hv _
  exact (hp.smul hu).add_nonneg_of_cfc (smul_nonneg hv.le hq.nonneg)

end StrictPositivity

/-- A self-adjoint element of a unital C⋆-algebra is at most its norm times `1`: the scalar
multiplication form of `IsSelfAdjoint.le_algebraMap_norm_self`. -/
theorem IsSelfAdjoint.le_norm_smul_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a) : a ≤ ‖a‖ • (1 : A) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ha.le_algebraMap_norm_self

/-- A nonnegative scalar in a complex C⋆-algebra is the image of its norm. -/
theorem TauCeti.eq_algebraMap_norm_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : 0 ≤ x) (h : x ∈ Set.range (algebraMap ℂ A)) :
    x = algebraMap ℂ A (‖x‖ : ℂ) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨z, rfl⟩ := h
  have hz : (‖algebraMap ℂ A z‖ : ℂ) = z := by
    simpa [spectrum.scalar_eq] using
      spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg _ hx)
  exact congrArg (algebraMap ℂ A) hz.symm

/-- The norm of a nonnegative element of a C⋆-algebra, unital or not, belongs to its
quasispectrum. -/
theorem CStarAlgebra.norm_mem_quasispectrum_of_nonneg {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x : A} (hx : 0 ≤ x) : ‖x‖ ∈ quasispectrum ℝ x := by
  obtain ⟨y, hy, h⟩ := (NonUnitalIsometricContinuousFunctionalCalculus.isGreatest_norm_quasispectrum
    (𝕜 := ℝ) x (.of_nonneg hx)).1
  dsimp only at h
  rwa [← h, Real.norm_of_nonneg (quasispectrum_nonneg_of_nonneg x hx y hy)]

/-- In a C⋆-algebra, unital or not, the square of `star a * a` is at most `‖a‖ ^ 2` times it. -/
theorem CStarAlgebra.star_mul_self_mul_self_le {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) :
    star a * a * (star a * a) ≤ ‖a‖ ^ 2 • (star a * a) := by
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul a (a * star a) (.mul_star_self a)
  rw [CStarRing.norm_self_mul_star, ← sq] at h
  simpa only [mul_assoc] using h

open Filter in
/-- A monotone net in a C⋆-algebra that is bounded above is bounded in norm from some index on. -/
theorem Monotone.exists_eventually_norm_le {A ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Preorder ι] {v : ι → A} (hv : Monotone v)
    (hb : BddAbove (Set.range v)) : ∃ r, ∀ᶠ i in atTop, ‖v i‖ ≤ r := by
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨0, .of_forall isEmptyElim⟩
  -- The tail from `i₀` on is bounded above and below.
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 <|
    CStarAlgebra.isBounded_of_bddAbove_of_bddBelow
      (hb.mono (Set.image_subset_range v (Set.Ici i₀)))
      ⟨v i₀, Set.forall_mem_image.2 fun _ hi ↦ hv hi⟩
  exact ⟨r, (eventually_ge_atTop i₀).mono fun i hi ↦ hr _ (Set.mem_image_of_mem v hi)⟩

namespace TauCeti.CStarAlgebra

variable {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

/-- If `0 ≤ S ≤ T`, the norm of `S * y` is controlled by the norm of `S` and the action of
`T` on `y`. -/
theorem norm_mul_sq_le_of_nonneg_of_le {S T : E} (hS : 0 ≤ S) (hST : S ≤ T)
    (y : E) : ‖S * y‖ ^ 2 ≤ ‖S‖ * (‖y‖ * ‖T * y‖) := by
  have h₁ : ‖S * y‖ ≤ ‖CFC.sqrt S‖ * ‖CFC.sqrt S * y‖ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS, mul_assoc]
    exact norm_mul_le _ _
  have h₂ : ‖CFC.sqrt S * y‖ ^ 2 = ‖star y * S * y‖ :=
    (CFC.norm_star_mul_mul_self_of_nonneg y hS).symm
  have h₃ : ‖star y * S * y‖ ≤ ‖star y * T * y‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg (star_left_conjugate_le_conjugate hST y)
      (star_left_conjugate_nonneg hS y)
  have h₄ : ‖star y * T * y‖ ≤ ‖y‖ * ‖T * y‖ := by
    rw [mul_assoc, ← norm_star y]
    exact norm_mul_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  rw [mul_pow, CFC.norm_sqrt _ hS, Real.sq_sqrt (norm_nonneg _), h₂]
  exact mul_le_mul_of_nonneg_left (h₃.trans h₄) (norm_nonneg _)

end TauCeti.CStarAlgebra
