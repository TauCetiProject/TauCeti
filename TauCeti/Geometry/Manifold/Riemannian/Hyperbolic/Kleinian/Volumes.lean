/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Covolume

/-!
# The set of volumes of hyperbolic three-manifolds, and Thurston's question 23

A complete orientable hyperbolic three-manifold of finite volume is a quotient `Γ \ ℍ³` of
hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ` by a torsion-free Kleinian group
`Γ ≤ PSL(2, ℂ)` (`Subgroup.IsTorsionFreeKleinian`) of finite covolume
(`Subgroup.IsCofiniteKleinian`), and its volume is the covolume of `Γ`, the hyperbolic volume of
any fundamental domain. This file defines the set `TauCeti.hyperbolicVolumes` of these volumes
through such a witnessing group, without forming the quotient manifold.

Every quotient by a subgroup of `PSL(2, ℂ)` is orientable, so these are the volumes of the
orientable manifolds. A non-orientable manifold has half the volume of its orientation double
cover, so adding the non-orientable ones would change the set but not the rational relations
among its members.

The volumes are positive, and the set is closed under multiplication by the degree of a finite
cover: a subgroup of finite index `n` in a witness witnesses `n` times its volume. Commensurable
groups have covolumes in positive rational ratio
(`Subgroup.Commensurable.exists_rat_covolume_toReal_eq_mul`), and covolume is a conjugacy
invariant, so volumes of commensurable manifolds are rationally related.

Thurston's question 23 asks to show that the volumes are not all rationally related to one
another (`TauCeti.ThurstonQuestion23`). This is open. By the remarks above, a positive answer
gives two torsion-free cofinite Kleinian groups no conjugate of one of which is commensurable
with the other (`TauCeti.ThurstonQuestion23.exists_forall_not_commensurable_conjAct_smul`).
Incommensurability of two manifolds does not by itself make their volumes rationally unrelated:
there are incommensurable hyperbolic three-manifolds of equal volume (Millichap).

## Main definitions

* `TauCeti.hyperbolicVolumes`: the real covolumes of torsion-free cofinite Kleinian groups, the
  volumes of the orientable complete finite-volume hyperbolic three-manifolds.
* `TauCeti.ThurstonQuestion23`: some two members of `TauCeti.hyperbolicVolumes` are not rational
  multiples of one another.

## Main results

* `TauCeti.pos_of_mem_hyperbolicVolumes`: every member is positive.
* `Subgroup.IsTorsionFreeKleinian.relIndex_mul_covolume_toReal_mem_hyperbolicVolumes`: a
  subgroup of finite index in a witness gives the index times its volume.
* `TauCeti.not_thurstonQuestion23_iff`: a negative answer says that any two volumes are rational
  multiples of one another, not that they are rational.
* `TauCeti.ThurstonQuestion23.exists_forall_not_commensurable_conjAct_smul`: a positive answer
  gives two torsion-free cofinite Kleinian groups not commensurable up to conjugation.

## References

* W. P. Thurston, *Three-dimensional manifolds, Kleinian groups and hyperbolic geometry*,
  Bull. Amer. Math. Soc. (N.S.) 6 (1982), 357–381, question 23 on p. 380.
* C. Maclachlan, A. W. Reid, *The Arithmetic of Hyperbolic 3-Manifolds*, Springer GTM 219 (2003),
  §1.2 (torsion-free Kleinian groups and hyperbolic three-manifolds) and §1.3 (commensurability).
* W. D. Neumann, J. Yang, *Bloch invariants of hyperbolic 3-manifolds*, Duke Math. J. 96 (1999),
  29–59 (why the rational relations among volumes are an arithmetic question).
* C. Millichap, *Mutations and short geodesics in hyperbolic 3-manifolds*, Comm. Anal. Geom. 25
  (2017), 625–683 (incommensurable hyperbolic three-manifolds of equal volume).
-/

public section

open MeasureTheory TauCeti.UpperHalfSpace

open scoped MatrixGroups Pointwise

namespace TauCeti

/-- The **volumes of the orientable complete finite-volume hyperbolic three-manifolds**: `v` is a
member when some torsion-free cofinite Kleinian group `Γ ≤ PSL(2, ℂ)` has real covolume `v`,
which is the volume of the manifold `Γ \ ℍ³`. -/
def hyperbolicVolumes : Set ℝ :=
  {v | ∃ Γ : Subgroup PSL(2, ℂ), Γ.IsTorsionFreeKleinian ∧ Γ.IsCofiniteKleinian ∧
    (covolume Γ (UpperHalfSpace ℂ)).toReal = v}

/-- A real number is a volume of a hyperbolic three-manifold exactly when it is the real covolume
of a torsion-free cofinite Kleinian group. -/
theorem mem_hyperbolicVolumes {v : ℝ} :
    v ∈ hyperbolicVolumes ↔ ∃ Γ : Subgroup PSL(2, ℂ), Γ.IsTorsionFreeKleinian ∧
      Γ.IsCofiniteKleinian ∧ (covolume Γ (UpperHalfSpace ℂ)).toReal = v :=
  Iff.rfl

/-- The volume of a complete finite-volume hyperbolic three-manifold is positive. -/
theorem pos_of_mem_hyperbolicVolumes {v : ℝ} (hv : v ∈ hyperbolicVolumes) : 0 < v := by
  obtain ⟨Γ, -, hΓ, rfl⟩ := hv
  exact ENNReal.toReal_pos hΓ.covolume_pos.ne' hΓ.covolume_ne_top

end TauCeti

namespace Subgroup.IsTorsionFreeKleinian

open TauCeti

variable {Γ : Subgroup PSL(2, ℂ)}

/-- The covolume of a torsion-free cofinite Kleinian group, the volume of the hyperbolic
three-manifold `Γ \ ℍ³`, is a member of `TauCeti.hyperbolicVolumes`. -/
theorem covolume_toReal_mem_hyperbolicVolumes (hΓ : Γ.IsTorsionFreeKleinian)
    (hΓ' : Γ.IsCofiniteKleinian) :
    (covolume Γ (UpperHalfSpace ℂ)).toReal ∈ hyperbolicVolumes :=
  ⟨Γ, hΓ, hΓ', rfl⟩

/-- **Volumes of finite covers**: if `Γ` is a torsion-free cofinite Kleinian group and `Δ` has
finite index `n` relative to `Γ`, then `n` times the volume of `Γ \ ℍ³` is a member of
`TauCeti.hyperbolicVolumes`, witnessed by `Δ ⊓ Γ`, which gives an `n`-sheeted cover of
`Γ \ ℍ³`. -/
theorem relIndex_mul_covolume_toReal_mem_hyperbolicVolumes (hΓ : Γ.IsTorsionFreeKleinian)
    (hΓ' : Γ.IsCofiniteKleinian) {Δ : Subgroup PSL(2, ℂ)} (hn : Δ.relIndex Γ ≠ 0) :
    (Δ.relIndex Γ : ℝ) * (covolume Γ (UpperHalfSpace ℂ)).toReal ∈ hyperbolicVolumes := by
  have := hΓ.discreteTopology
  have hle : Δ ⊓ Γ ≤ Γ := inf_le_right
  have : (Δ ⊓ Γ).IsFiniteRelIndex Γ := ⟨by rwa [inf_relIndex_right]⟩
  have hcov := covolume_eq_index_mul_covolume (μ := (volume : Measure (UpperHalfSpace ℂ))) hle
  rw [← relIndex, inf_relIndex_right] at hcov
  refine ⟨Δ ⊓ Γ, hΓ.of_le hle, ?_, by simp [hcov]⟩
  refine (isCofiniteKleinian_iff_isCofiniteKleinian_and_finiteIndex hle).2 ⟨hΓ', ?_⟩
  exact ⟨by rwa [← relIndex, inf_relIndex_right]⟩

end Subgroup.IsTorsionFreeKleinian

namespace TauCeti

/-- **Thurston's question 23** (Thurston, Bull. AMS 1982, p. 380): the volumes of hyperbolic
three-manifolds are not all rationally related, that is, some two members `v`, `w` of
`TauCeti.hyperbolicVolumes` have `v ≠ q * w` for every rational `q`. Thurston asks for a proof;
it is open, and nothing here proves or refutes it. -/
def ThurstonQuestion23 : Prop :=
  ∃ v ∈ hyperbolicVolumes, ∃ w ∈ hyperbolicVolumes, ∀ q : ℚ, v ≠ q * w

/-- The positive answer to Thurston's question 23, unfolded: two volumes of hyperbolic
three-manifolds, neither a rational multiple of the other. -/
theorem thurstonQuestion23_iff :
    ThurstonQuestion23 ↔
      ∃ v ∈ hyperbolicVolumes, ∃ w ∈ hyperbolicVolumes, ∀ q : ℚ, v ≠ q * w :=
  Iff.rfl

/-- A negative answer to Thurston's question 23 says that any two volumes of hyperbolic
three-manifolds are rational multiples of one another; it does not say that they are rational. -/
theorem not_thurstonQuestion23_iff :
    ¬ThurstonQuestion23 ↔
      ∀ v ∈ hyperbolicVolumes, ∀ w ∈ hyperbolicVolumes, ∃ q : ℚ, v = q * w := by
  simp [thurstonQuestion23_iff]

/-- A positive answer to Thurston's question 23 gives two torsion-free cofinite Kleinian groups
`Γ`, `Δ` that are not commensurable in the wide sense: no conjugate of `Δ` is commensurable with
`Γ`. Indeed the covolumes of commensurable groups are rationally related, and covolume is a
conjugacy invariant. -/
theorem ThurstonQuestion23.exists_forall_not_commensurable_conjAct_smul
    (h : ThurstonQuestion23) :
    ∃ Γ Δ : Subgroup PSL(2, ℂ), Γ.IsTorsionFreeKleinian ∧ Γ.IsCofiniteKleinian ∧
      Δ.IsTorsionFreeKleinian ∧ Δ.IsCofiniteKleinian ∧
      ∀ g : PSL(2, ℂ), ¬Γ.Commensurable (ConjAct.toConjAct g • Δ) := by
  obtain ⟨_, ⟨Γ, hΓ, hΓ', rfl⟩, _, ⟨Δ, hΔ, hΔ', rfl⟩, hne⟩ := h
  refine ⟨Γ, Δ, hΓ, hΓ', hΔ, hΔ', fun g hc ↦ ?_⟩
  have := hΓ.discreteTopology
  have := hΔ.discreteTopology
  have : DiscreteTopology (ConjAct.toConjAct g • Δ : Subgroup PSL(2, ℂ)) :=
    hc.discreteTopology_iff.mp ‹_›
  obtain ⟨q, -, hq⟩ := hc.exists_rat_covolume_toReal_eq_mul
    (μ := (volume : Measure (UpperHalfSpace ℂ)))
  rw [covolume_conjAct_smul] at hq
  exact hne q hq

end TauCeti
