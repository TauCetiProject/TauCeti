/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic

/-!
# Checks: a trivial torus action on a symplectic torus keeps its odd cohomology

For a torus `G` acting smoothly by symplectomorphisms of a compact symplectic manifold `(M, σ)`
with a moment map, if every fixed point is isolated then the odd Betti numbers of `M` vanish
(`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_zero_of_odd`), because a generic component of
the moment map is then a Morse function with only even indices. This file checks that the
isolation of the fixed points cannot be dropped.

Let `G` act trivially on the torus `T = ∀ i : ι ⊕ ι, AddCircle (p i)` of dimension `2 |ι|`, with
its standard symplectic form `ω_T = ∑ j, dt_(inl j) ∧ dt_(inr j)`
(`TauCeti.torusSymplecticForm`). Every hypothesis of that theorem other than isolation holds:

* the fundamental vector fields of a trivial action vanish, so the zero map is a moment map
  (`TauCeti.Examples.TrivialTorusAction.isMomentMap_zero`);
* `ω_T` is nondegenerate (`TauCeti.isSymplectic_torusSymplecticForm`) and every element of `G`,
  acting as the identity, preserves it (`TauCeti.Examples.TrivialTorusAction.eval₂_mfderiv_smul`).

But every point of `T` is fixed (`TauCeti.Examples.TrivialTorusAction.fixedPoints_eq_univ`), so
there is a single fixed component, `T` itself, and for `ι` nonempty not every fixed point is
isolated (`TauCeti.Examples.TrivialTorusAction.not_forall_mem_fixedPoints_eventually_eq`). And the
first Betti number of `T` is `2 |ι|` over every nontrivial commutative ring
(`TauCeti.Examples.TrivialTorusAction.bettiNumber_one`), in particular `2` for the two-torus, so it
does not vanish (`TauCeti.Examples.TrivialTorusAction.bettiNumber_one_ne_zero`). The trivial
action of any Lie group, for instance of the circle, is smooth
(`TauCeti.Examples.TrivialTorusAction.contMDiffSMul_trivialMulAction`), so these statements are
not vacuous.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, § 27.1 and Homework 21.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold ContDiff

namespace TauCeti.Examples.TrivialTorusAction

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type} (p : ι ⊕ ι → ℝ)

/-! ### The trivial action -/

section TrivialAction

variable (G : Type*) [Monoid G]

/-- The trivial action of a monoid `G` on the torus `∀ i, AddCircle (p i)`: every element acts as
the identity. -/
abbrev trivialMulAction : MulAction G (∀ i, AddCircle (p i)) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Under the trivial action every element fixes every point. -/
theorem trivialMulAction_smul (g : G) (x : ∀ i, AddCircle (p i)) :
    letI := trivialMulAction p G
    g • x = x :=
  (rfl)

/-- **The trivial action is smooth.** For every Lie group `G`, for instance the circle, the
trivial action of `G` on the torus is a smooth action. -/
theorem contMDiffSMul_trivialMulAction [Fintype ι] [∀ i, Fact (0 < p i)] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace G] [ChartedSpace H G] :
    letI := trivialMulAction p G
    ContMDiffSMul I (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) ∞ G (∀ i, AddCircle (p i)) :=
  letI := trivialMulAction p G
  -- The action map `(g, x) ↦ g • x` is the second projection.
  ⟨contMDiff_snd⟩

end TrivialAction

/-! ### The hypotheses other than isolation hold -/

section Hypotheses

variable {G : Type*} [Group G] [MulAction G (∀ i, AddCircle (p i))] {p}

/-- **The zero map is a moment map of a trivial action.** If a Lie group `G` acts smoothly and
trivially on the torus, the zero map is a moment map of its infinitesimal action for the standard
symplectic form. -/
theorem isMomentMap_zero [Fintype ι] [∀ i, Fact (0 < p i)] {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [ContMDiffSMul I (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) ∞ G (∀ i, AddCircle (p i))]
    (htriv : ∀ (g : G) (x : ∀ i, AddCircle (p i)), g • x = x) :
    (torusSymplecticForm p).IsMomentMap
      (InfinitesimalAction.fundamental I G (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
        (∀ i, AddCircle (p i))) 0 := by
  rw [InfinitesimalAction.fundamental_eq_zero_of_forall_smul_eq htriv]
  exact SmoothTwoForm.isMomentMap_zero_const 0

/-- **A trivial action preserves the symplectic form.** If `G` acts trivially on the torus, every
element of `G` acts as the identity, which preserves the standard symplectic form. -/
theorem eval₂_mfderiv_smul [Fintype ι] [∀ i, Fact (0 < p i)]
    (htriv : ∀ (g : G) (x : ∀ i, AddCircle (p i)), g • x = x) (a : G)
    (x : ∀ i, AddCircle (p i))
    (u v : TangentSpace (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) x) :
    (torusSymplecticForm p).eval₂ (a • x)
        (mfderiv (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
          (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (a • ·) x u)
        (mfderiv (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
          (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (a • ·) x v) =
      (torusSymplecticForm p).eval₂ x u v := by
  -- The map `a • ·` is the identity; generalize it so that the base point `a • x` follows.
  have key : ∀ f : (∀ i, AddCircle (p i)) → ∀ i, AddCircle (p i), f = id →
      (torusSymplecticForm p).eval₂ (f x)
          (mfderiv (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
            (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) f x u)
          (mfderiv (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
            (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) f x v) =
        (torusSymplecticForm p).eval₂ x u v := by
    rintro f rfl
    simp
  exact key _ (funext (htriv a))

/-- **Every point is fixed** by a trivial action. -/
theorem fixedPoints_eq_univ (htriv : ∀ (g : G) (x : ∀ i, AddCircle (p i)), g • x = x) :
    MulAction.fixedPoints G (∀ i, AddCircle (p i)) = univ :=
  eq_univ_of_forall fun x g ↦ htriv g x

/-! ### Isolation fails, and so does the conclusion -/

/-- **The fixed points of a trivial action are not all isolated.** If `G` acts trivially on a torus
of positive dimension, not every fixed point is isolated among the fixed points, so the isolation
hypothesis of `TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_zero_of_odd` fails: the fixed
points form the whole torus, which has no isolated points. -/
theorem not_forall_mem_fixedPoints_eventually_eq [Nonempty ι] [∀ i, Fact (0 < p i)]
    (htriv : ∀ (g : G) (x : ∀ i, AddCircle (p i)), g • x = x) :
    ¬ ∀ x ∈ MulAction.fixedPoints G (∀ i, AddCircle (p i)),
      ∀ᶠ y in 𝓝 x, y ∈ MulAction.fixedPoints G (∀ i, AddCircle (p i)) → y = x := by
  intro h
  rw [fixedPoints_eq_univ htriv] at h
  -- The point `0` would be isolated, but punctured neighbourhoods in the torus are nonempty.
  have h0 : ∀ᶠ y in 𝓝[≠] (0 : ∀ i, AddCircle (p i)), y = 0 :=
    nhdsWithin_le_nhds ((h 0 (mem_univ 0)).mono fun y hy ↦ hy (mem_univ y))
  obtain ⟨y, hy, hy0⟩ := (h0.and self_mem_nhdsWithin).exists
  exact hy0 hy

end Hypotheses

/-- **The first Betti number of the symplectic torus.** Over every nontrivial commutative ring
`k`, the torus `∀ i : ι ⊕ ι, AddCircle (p i)` of dimension `2 |ι|` has first Betti number
`2 |ι|`; for the two-torus it is `2`. -/
theorem bettiNumber_one [Finite ι] [∀ i, Fact (0 < p i)] (k : Type) [CommRing k] [Nontrivial k] :
    bettiNumber k (∀ i, AddCircle (p i)) 1 = 2 * Nat.card ι := by
  have (i : ι ⊕ ι) : NeZero (p i) := ⟨(Fact.out : 0 < p i).ne'⟩
  rw [bettiNumber_pi_addCircle, Nat.choose_one_right, Nat.card_sum, two_mul]

/-- **A trivial torus action keeps the odd cohomology.** The first Betti number of a symplectic
torus of positive dimension does not vanish, although the trivial action of a torus on it has a
moment map and preserves its symplectic form: the vanishing of the odd Betti numbers for
isolated fixed points (`TauCeti.SmoothTwoForm.IsMomentMap.bettiNumber_eq_zero_of_odd`) needs
the isolation. -/
theorem bettiNumber_one_ne_zero [Finite ι] [Nonempty ι] [∀ i, Fact (0 < p i)] (k : Type)
    [CommRing k] [Nontrivial k] : bettiNumber k (∀ i, AddCircle (p i)) 1 ≠ 0 := by
  rw [bettiNumber_one]
  exact mul_ne_zero two_ne_zero Nat.card_pos.ne'

end TauCeti.Examples.TrivialTorusAction
