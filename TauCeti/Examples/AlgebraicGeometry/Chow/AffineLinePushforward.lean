/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.AffineSpace
public import TauCeti.AlgebraicGeometry.Chow.PointCycle

/-!
# Example: pushforward of cycles along the affine line does not descend to `CH_0`

On the affine line `𝔸¹_k = Spec k[X]` over a field `k`, the zero-cycle `[0]` of the origin is
rationally equivalent to zero, as `CH_0(𝔸¹_k) = 0`
(`TauCeti.AlgebraicGeometry.Chow.subsingleton_chowGroup_zero_affineLine`), but its pushforward
along the structure morphism `𝔸¹_k ⟶ Spec k`, which is not proper, is the class of the point,
which is `1` under `CH_0(Spec k) ≃ ℤ`. So the cycle-level pushforward along `𝔸¹_k ⟶ Spec k`
induces no map `CH_0(𝔸¹_k) ⟶ CH_0(Spec k)`: proper pushforward on Chow groups needs properness.

For the same reason the degree of zero-cycles `Chow.cyclesDegree`, which is defined on
`CH_0` for proper schemes over `k` (`TauCeti.AlgebraicGeometry.Chow.ChowGroup.degree`), does not
descend to `CH_0(𝔸¹_k)`: `[0]` has zero class but degree one (`not_exists_degree_affineLine`).
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial

namespace TauCeti.AlgebraicGeometry.Chow.AffineLinePushforwardExample

universe u

variable (k : Type u) [Field k]

/-- The structure morphism `𝔸¹_k ⟶ Spec k` lies over `Spec k`, where `Spec k` is over itself
through Mathlib's `specOverSpec`. Local, since only this example needs it to push cycles forward
along the structure morphism. -/
local instance isOver_affineLine : (Spec (.of k[X]) ↘ Spec (.of k)).IsOver (Spec (.of k)) :=
  ⟨by rw [specOverSpec_over (A := .of k), Algebra.algebraMap_self, CommRingCat.ofHom_id,
    Spec.map_id, Category.comp_id]⟩

/-- The zero-cycle `[0]` of the origin of the affine line. -/
noncomputable abbrev originCycle [DecidableEq (Spec (.of k[X]))] :
    cyclesOfDimension (Spec (.of k[X])) 0 :=
  ⟨_, single_mem_cyclesOfDimension_zero
    (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
      (SpecMap_constantCoeff_comp_SpecMap_algebraMap k)) 1⟩

/-- The pushforward of `[0]` along `𝔸¹_k ⟶ Spec k` has class `1` in `CH_0(Spec k) ≃ ℤ`. -/
theorem equivIntOfUnique_cycleClass_cyclesMap_originCycle [DecidableEq (Spec (.of k[X]))] :
    ChowGroup.equivIntOfUnique (Spec (.of k))
      (cycleClass (cyclesMap k (Spec (.of k[X]) ↘ Spec (.of k)) (originCycle k))) = 1 := by
  classical
  have h : (Spec (.of k[X]) ↘ Spec (.of k)).residueDegree
      (Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := k)))
        (IsLocalRing.closedPoint k)) = 1 :=
    TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section
      (SpecMap_constantCoeff_comp_SpecMap_algebraMap k) _
  rw [ChowGroup.equivIntOfUnique_cycleClass, cyclesMap_single, one_mul,
    Function.locallyFinsuppWithin.single_apply]
  split_ifs with hc
  · rw [h, Nat.cast_one]
  · exact absurd (Subsingleton.elim _ _) hc

/-- **Pushforward along `𝔸¹_k ⟶ Spec k` does not descend to `CH_0`.** No additive map
`CH_0(𝔸¹_k) ⟶ CH_0(Spec k)` is compatible with the cycle-level pushforward along the structure
morphism: `[0]` is rationally equivalent to zero, but its pushforward is not. -/
theorem not_exists_chowGroup_pushforward :
    ¬ ∃ φ : ChowGroup (Spec (.of k[X])) 0 →+ ChowGroup (Spec (.of k)) 0,
      ∀ α, φ (cycleClass α) =
        cycleClass (cyclesMap k (Spec (.of k[X]) ↘ Spec (.of k)) α) := by
  classical
  rintro ⟨φ, hφ⟩
  have := subsingleton_chowGroup_zero_affineLine (κ := k)
  have h := equivIntOfUnique_cycleClass_cyclesMap_originCycle k
  rw [← hφ, Subsingleton.elim (cycleClass (originCycle k)) 0, map_zero, map_zero] at h
  exact zero_ne_one h

/-- **The degree of zero-cycles on `𝔸¹_k` does not descend to `CH_0`.** No function on
`CH_0(𝔸¹_k)` recovers the degree of cycles: the origin has zero class and degree one. -/
theorem not_exists_degree_affineLine :
    ¬ ∃ d : ChowGroup (Spec (.of k[X])) 0 → ℤ,
      ∀ α : cyclesOfDimension (Spec (.of k[X])) 0,
        d (cycleClass α) = cyclesDegree k (Spec (.of k[X])) α := by
  classical
  rintro ⟨d, hd⟩
  have := subsingleton_chowGroup_zero_affineLine (κ := k)
  have hzero : d 0 = 0 := by simpa using hd 0
  have h := hd (originCycle k)
  rw [Subsingleton.elim (cycleClass (originCycle k)) 0, hzero] at h
  exact zero_ne_one (h.trans (cyclesDegree_single_affineLine_origin k))

end TauCeti.AlgebraicGeometry.Chow.AffineLinePushforwardExample
