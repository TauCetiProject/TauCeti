/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.Lie.Filtered.Action
public import TauCeti.LinearAlgebra.GradedModule.Shifted.Basic

/-!
# Positive Lie actions on shifted coefficient modules

A positively graded Lie algebra preserves the module supported in any translate
`p + P` of its positive monoid. On this module, the action raises relative degree:
a Lie element above cutoff `a` sends coefficients of order `b` to order
`a + b + 1`. Over a rational algebra these filtered representations give exponential
actions on shifted coefficients via `TauCeti.Algebra.Lie.Filtered.Module`.

The relative filtration is `TauCeti.PositiveDegrees.shiftedFiltration`; its presentation
on `TauCeti.PositiveDegrees.shiftedLieSubmodule` retains Mathlib's restricted Lie action.
The construction uses `SetLike.GradedBracket.bracket_mem` and the homogeneous decomposition,
with no positivity requirement on the ambient coefficient grading.

## Attribution

Adapted from `Mei/Algebra/Lie/Graded/Shifted/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). Original notice:
Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1 and Definition 2.10.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  arXiv:1411.1394v2, §3.
-/

public section

noncomputable section

namespace TauCeti.PositiveDegrees

section MonoidAction

variable {Γ R L M : Type*} [AddCommMonoid Γ] [Semiring R]
  [LieRing L] [Module R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [DecidableEq Γ]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) (ℳ : Γ → Submodule R M)
  [hℒ : DirectSum.Decomposition ℒ] [hpos : IsPositiveGrading d ℒ]
  [hbr : SetLike.GradedBracket ℒ ℳ] (p : Γ)

include hℒ hpos hbr

/-- Positive Lie degrees preserve coefficients supported on `p + P`. -/
theorem lie_mem_shiftedSubmodule (x : L) {y : M} (hy : y ∈ shiftedSubmodule ℳ d.monoid p) :
    ⁅x, y⁆ ∈ shiftedSubmodule ℳ d.monoid p := by
  rw [shiftedSubmodule_def] at hy
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | @homogeneous n x =>
    by_cases hn : n ∈ d.monoid
    · refine Submodule.iSup_induction (fun m : d.monoid => ℳ (p + m))
        (motive := fun y => ⁅(x : L), y⁆ ∈ shiftedSubmodule ℳ d.monoid p) hy ?_ ?_ ?_
      · intro m y hy
        apply le_shiftedSubmodule ℳ d.monoid p (d.monoid.add_mem hn m.property)
        simpa only [vadd_eq_add, add_comm, add_left_comm, add_assoc] using
          SetLike.GradedBracket.bracket_mem x.property hy
      · simp
      · intro y z hy hz
        simpa [lie_add] using Submodule.add_mem (shiftedSubmodule ℳ d.monoid p) hy hz
    · have hx : (x : L) = 0 := by
        simpa only [IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) n (Or.inl hn),
          Submodule.mem_bot] using x.property
      simp [hx]
  | add x z hx hz => simpa [add_lie] using Submodule.add_mem _ hx hz

end MonoidAction

section Restricted
variable {Γ R L M : Type*} [CommRing R]
  [LieRing L] [Module R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [DecidableEq Γ]

section Monoid

variable [AddCommMonoid Γ]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) (ℳ : Γ → Submodule R M)
  [hℒ : DirectSum.Decomposition ℒ] [hpos : IsPositiveGrading d ℒ]
  [hbr : SetLike.GradedBracket ℒ ℳ] (p : Γ)

include hℒ hpos hbr

/-- The shifted coefficient module with its restricted Lie action. -/
abbrev shiftedLieSubmodule : LieSubmodule R L M where
  toSubmodule := shiftedSubmodule ℳ d.monoid p
  lie_mem {x _} hy := d.lie_mem_shiftedSubmodule ℒ ℳ p x hy

/-- Forgetting the restricted Lie action recovers the shifted submodule. -/
@[simp]
theorem shiftedLieSubmodule_toSubmodule :
    (d.shiftedLieSubmodule ℒ ℳ p).toSubmodule = shiftedSubmodule ℳ d.monoid p := (rfl)

/-- The restricted action shifts relative degrees by the original Lie degree. -/
instance shiftedGrading_gradedBracket :
    SetLike.GradedBracket (M := d.shiftedLieSubmodule ℒ ℳ p)
      ℒ (shiftedGrading ℳ d.monoid p) where
  bracket_mem _ _ _ _ hx ha := by
    rw [mem_shiftedGrading, LieSubmodule.coe_bracket]
    simpa only [vadd_eq_add, add_left_comm, add_assoc] using
      SetLike.GradedBracket.bracket_mem hx ((mem_shiftedGrading ℳ d.monoid p).mp ha)

end Monoid

section Group

variable [AddCommGroup Γ]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) (ℳ : Γ → Submodule R M)
  [hℒ : DirectSum.Decomposition ℒ] [hpos : IsPositiveGrading d ℒ]
  [hbr : SetLike.GradedBracket ℒ ℳ] (p : Γ)

include hℒ hpos hbr

/-- The relative filtration on the shifted Lie module. Its carrier remembers the
restricted action, so filtered-action instances can be inferred. -/
abbrev shiftedLieFiltration : ℕ → Submodule R (d.shiftedLieSubmodule ℒ ℳ p) :=
  d.shiftedFiltration ℳ p

/-- Include a smaller translated support as a linear map between shifted Lie submodules. -/
abbrev shiftedSupportLieInclusion (q : Γ) (hpq : p - q ∈ d.monoid) :
    d.shiftedLieSubmodule ℒ ℳ p →ₗ[R] d.shiftedLieSubmodule ℒ ℳ q :=
  shiftedSupportInclusion ℳ d.monoid p q hpq

/-- The Lie support inclusion is the identity on ambient coefficients. -/
@[simp]
theorem coe_shiftedSupportLieInclusion (q : Γ) (hpq : p - q ∈ d.monoid)
    (y : d.shiftedLieSubmodule ℒ ℳ p) :
    (d.shiftedSupportLieInclusion ℒ ℳ p q hpq y : M) = y :=
  coe_shiftedSupportInclusion ℳ d.monoid p q hpq y

/-- The support inclusion between shifted Lie submodules is equivariant for the restricted
Lie action. -/
theorem shiftedSupportLieInclusion_lie (q : Γ) (hpq : p - q ∈ d.monoid)
    (x : L) (y : d.shiftedLieSubmodule ℒ ℳ p) :
    d.shiftedSupportLieInclusion ℒ ℳ p q hpq ⁅x, y⁆ =
      ⁅x, d.shiftedSupportLieInclusion ℒ ℳ p q hpq y⁆ := by
  apply Subtype.ext
  simp only [coe_shiftedSupportLieInclusion, LieSubmodule.coe_bracket]

end Group

end Restricted

section Filtered

variable {Γ R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [DecidableEq Γ] [AddCommGroup Γ]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) (ℳ : Γ → Submodule R M)
  [DirectSum.Decomposition ℒ] [IsPositiveGrading d ℒ] [SetLike.GradedBracket ℒ ℳ] (p : Γ)

variable [DirectSum.Decomposition ℳ]

/-- The restricted Lie action raises the relative coefficient filtration. -/
instance shiftedLieFiltration_isFiltrationRaising :
    IsFiltrationRaising d ℒ (d.shiftedLieFiltration ℒ ℳ p) where
  lie_mem {a b x y} hx hy := by
    classical
    rw [d.degreeSubmodule_def ℒ a] at hx
    refine Submodule.iSup_induction (fun n : {n : Γ // (a : ℤ) < d.degree n} => ℒ n)
      (motive := fun x =>
        ⁅x, y⁆ ∈ d.shiftedLieFiltration ℒ ℳ p (a + b + 1)) hx ?_ (by simp) ?_
    · intro n x hx
      rw [d.mem_shiftedFiltration_iff ℳ p]
      intro q hq
      rw [LieSubmodule.coe_bracket]
      rw [← DirectSum.sum_support_decompose ℳ (y : M)]
      simp only [lie_sum, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hm : d.degree (m - p) < b
      · rw [(d.mem_shiftedFiltration_iff ℳ p).mp hy m hm]
        simp
      · apply DirectSum.decompose_of_mem_ne ℳ
          (SetLike.GradedBracket.bracket_mem hx (DirectSum.decompose ℳ (y : M) m).property)
        intro he
        have hd : d.degree (q - p) = d.degree n.val + d.degree (m - p) := by
          rw [← he, vadd_eq_add, add_sub_assoc, map_add]
        have := n.property
        omega
    · intro x z hx hz
      simpa [add_lie] using
        Submodule.add_mem (d.shiftedLieFiltration ℒ ℳ p (a + b + 1)) hx hz

/-- The order-`k` quotient map induced by support inclusion intertwines the finite-order
Lie representations on shifted coefficient modules. -/
theorem mapQ_shiftedSupportLieInclusion_quotientLieAction [LieModule R L M]
    (q : Γ) (hpq : p - q ∈ d.monoid) (k : ℕ) (x : L)
    (y : d.shiftedLieSubmodule ℒ ℳ p ⧸ d.shiftedLieFiltration ℒ ℳ p (k + 1)) :
    (d.shiftedLieFiltration ℒ ℳ p (k + 1)).mapQ (d.shiftedLieFiltration ℒ ℳ q (k + 1))
        (d.shiftedSupportLieInclusion ℒ ℳ p q hpq)
        (d.shiftedSupportInclusion_filtered ℳ p q hpq (k + 1))
        (d.quotientLieAction ℒ (d.shiftedLieFiltration ℒ ℳ p)
          (d.shiftedFiltration_antitone ℳ p) k x y) =
      d.quotientLieAction ℒ (d.shiftedLieFiltration ℒ ℳ q)
        (d.shiftedFiltration_antitone ℳ q) k x
        ((d.shiftedLieFiltration ℒ ℳ p (k + 1)).mapQ (d.shiftedLieFiltration ℒ ℳ q (k + 1))
          (d.shiftedSupportLieInclusion ℒ ℳ p q hpq)
          (d.shiftedSupportInclusion_filtered ℳ p q hpq (k + 1)) y) :=
  d.mapQ_quotientLieAction ℒ (d.shiftedLieFiltration ℒ ℳ p) (d.shiftedFiltration_antitone ℳ p)
    (d.shiftedLieFiltration ℒ ℳ q) (d.shiftedFiltration_antitone ℳ q)
    (d.shiftedSupportLieInclusion ℒ ℳ p q hpq)
    (d.shiftedSupportLieInclusion_lie ℒ ℳ p q hpq)
    (d.shiftedSupportInclusion_filtered ℳ p q hpq (k + 1)) x y

end Filtered

end TauCeti.PositiveDegrees
