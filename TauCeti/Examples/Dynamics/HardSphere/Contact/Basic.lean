/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact

/-!
# Examples: hard-core sets, contacts and boundary pieces in the plane

Checks of the hard-core sets (`HardSphere.hardCoreSet`, `HardSphere.openHardCoreSet`), contact
pairs (`TauCeti.HardSphere.contactPairs`) and signed boundary pieces
(`TauCeti.HardSphere.signedContact`) for spheres of diameter `ε = 1` in `ℝ²`.

* Positions `0`, `(1, 0)` are in the closed hard-core set but not in the open one; positions `0`,
  `(1/2, 0)` are in neither.
* Three positions `0`, `(1, 0)`, `(−1, 0)` have the contact pairs `{0, 1}` and `{0, 2}`, which share
  particle `0`: the contacts are not a matching.
* With `x₀ = (1, 0)`, `x₁ = 0` and `v₁ = 0`, the state lies in `∂⁺(0, 1)` for `v₀ = (1, 0)`, in
  `∂⁻(0, 1)` for `v₀ = (−1, 0)`, and in neither for the grazing velocity `v₀ = (0, 1)`. The
  outgoing state also lies in `∂⁺(1, 0)`, the same piece: pieces are indexed by unordered pairs.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere _root_.HardSphere

/-- The unit vector `(1, 0)` of `ℝ²`. -/
abbrev ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The unit vector `(0, 1)` of `ℝ²`. -/
abbrev ey : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Two spheres at `0` and `(r, 0)`, at rest. -/
def pairAt (r : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(0, 0), (r • ex, 0)]

theorem norm_sub_pairAt (r : ℝ) {i j : Fin 2} (hij : i ≠ j) :
    ‖(pairAt r i).1 - (pairAt r j).1‖ = |r| := by
  fin_cases i <;> fin_cases j <;> simp_all [pairAt, norm_smul]

/-- **Check: touching spheres.** Positions `0`, `(1, 0)` lie in the closed hard-core set at
`ε = 1` but not in the open one. -/
theorem pairAt_one_mem_hardCoreSet_and_notMem_openHardCoreSet :
    pairAt 1 ∈ hardCoreSet 1 2 ∧ pairAt 1 ∉ openHardCoreSet 1 2 := by
  refine ⟨mem_hardCoreSet_iff_norm.2 fun i j hij ↦ by simp [norm_sub_pairAt 1 hij], fun h ↦ ?_⟩
  have := mem_openHardCoreSet_iff_norm.1 h (show (0 : Fin 2) ≠ 1 by decide)
  simp [norm_sub_pairAt 1 (show (0 : Fin 2) ≠ 1 by decide)] at this

/-- **Check: overlapping spheres.** Positions `0`, `(1/2, 0)` lie in neither hard-core set at
`ε = 1`. -/
theorem pairAt_half_notMem_hardCoreSet_and_notMem_openHardCoreSet :
    pairAt (1 / 2) ∉ hardCoreSet 1 2 ∧ pairAt (1 / 2) ∉ openHardCoreSet 1 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := mem_hardCoreSet_iff_norm.1 h h01
    beta_reduce at this
    rw [norm_sub_pairAt _ h01] at this
    norm_num at this
  · have := mem_openHardCoreSet_iff_norm.1 h h01
    beta_reduce at this
    rw [norm_sub_pairAt _ h01] at this
    norm_num at this

/-- Three spheres at `0`, `(1, 0)` and `(−1, 0)`, at rest. -/
def triple : Fin 3 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(0, 0), (ex, 0), (-ex, 0)]

/-- **Check: contacts sharing a particle.** The contact pairs `{0, 1}` and `{0, 2}` of three
spheres at `0`, `(1, 0)`, `(−1, 0)` share particle `0`, so they are not a matching. -/
theorem not_isContactMatching_triple : ¬ IsContactMatching 1 triple := by
  intro h
  have h01 : s(0, 1) ∈ contactPairs (1 : ℝ) triple := by
    rw [mk_mem_contactPairs]
    exact ⟨by decide, by simp [triple, dist_eq_norm]⟩
  have h02 : s(0, 2) ∈ contactPairs (1 : ℝ) triple := by
    rw [mk_mem_contactPairs]
    exact ⟨by decide, by simp [triple, dist_eq_norm]⟩
  exact (isContactMatching_iff 1 triple).1 h h01 h02 (by decide) 0 (Sym2.mem_mk_left _ _)
    (Sym2.mem_mk_left _ _)

/-- Two spheres at `x₀ = (1, 0)` and `x₁ = 0`, with velocities `v₀ = v` and `v₁ = 0`. -/
def touching (v : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(ex, v), (0, 0)]

theorem touching_def (v : EuclideanSpace ℝ (Fin 2)) : touching v = ![(ex, v), (0, 0)] :=
  (rfl)

@[simp]
theorem touching_zero (v : EuclideanSpace ℝ (Fin 2)) : touching v 0 = (ex, v) := by
  simp [touching]

@[simp]
theorem touching_one (v : EuclideanSpace ℝ (Fin 2)) : touching v 1 = (0, 0) := by
  simp [touching]

theorem touching_mem_hardCoreSet (v : EuclideanSpace ℝ (Fin 2)) :
    touching v ∈ hardCoreSet 1 2 := by
  rw [mem_hardCoreSet_two_iff]
  simp

theorem contactPairs_touching (v : EuclideanSpace ℝ (Fin 2)) :
    contactPairs 1 (touching v) = {s(0, 1)} := by
  ext p
  induction p using Sym2.ind with
  | mk i j =>
    rw [mk_mem_contactPairs, Set.mem_singleton_iff]
    fin_cases i <;> fin_cases j <;> simp [touching, dist_eq_norm, Sym2.eq_swap]

theorem normalVelocity_touching (v : EuclideanSpace ℝ (Fin 2)) :
    normalVelocity 2 1 (touching v) 0 1 = v 0 := by
  simp [normalVelocity_def, touching, EuclideanSpace.inner_single_right]

/-- **Check: an outgoing state.** For `v₀ = (1, 0)` the state lies in `∂⁺(0, 1)` and, the
same piece, in `∂⁺(1, 0)`, and not in `∂⁻(0, 1)`. -/
theorem touching_ex_mem_signedContact_and_mem_swap_and_notMem_neg :
    touching ex ∈ signedContact (X := EuclideanSpace ℝ (Fin 2)) 2 1 1 0 1 ∧
      touching ex ∈ signedContact (X := EuclideanSpace ℝ (Fin 2)) 2 1 1 1 0 ∧
      touching ex ∉ signedContact (X := EuclideanSpace ℝ (Fin 2)) 2 1 (-1) 0 1 := by
  have hpos : touching ex ∈ signedContact (X := EuclideanSpace ℝ (Fin 2)) 2 1 1 0 1 :=
    mem_signedContact_iff.2 ⟨touching_mem_hardCoreSet ex, contactPairs_touching ex,
      by simp [normalVelocity_touching]⟩
  exact ⟨hpos, by rw [signedContact_swap]; exact hpos,
    Set.disjoint_left.1 (disjoint_signedContact_neg 1 1 0 1) hpos⟩

/-- **Check: an incoming state.** For `v₀ = (−1, 0)` the state lies in `∂⁻(0, 1)`. -/
theorem touching_neg_ex_mem_signedContact :
    touching (-ex) ∈ signedContact (X := EuclideanSpace ℝ (Fin 2)) 2 1 (-1) 0 1 :=
  mem_signedContact_iff.2 ⟨touching_mem_hardCoreSet _, contactPairs_touching _,
    by simp [normalVelocity_touching]⟩

/-- **Check: a grazing state.** For `v₀ = (0, 1)` the normal relative velocity is `0`, so the
state lies in neither boundary piece. -/
theorem touching_ey_notMem_signedContact (sign : ℝ) :
    touching ey ∉ signedContact (X := EuclideanSpace ℝ (Fin 2)) 2 1 sign 0 1 := by
  intro h
  have := (mem_signedContact_iff.1 h).2.2
  simp [normalVelocity_touching] at this

end TauCeti.Examples.HardSphere
