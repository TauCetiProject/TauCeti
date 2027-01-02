/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Homeomorph.TransferInstance
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Diffeomorphism classes of Lindelöf manifolds form a small type

The Lindelöf manifolds in a universe that are modelled on a fixed space `H` do not form a small
type, but their diffeomorphism classes do: a Lindelöf charted space over `H` injects into `ℕ × H`,
so it is diffeomorphic to one whose points form a subset of `ℕ × H`. The theorem
`ModelWithCorners.small_quotient_of_diffeomorph` states this for Lindelöf manifolds with a map to a
fixed type `X`, and for any equivalence relation that identifies `(M, f)` and `(N, g)` whenever a
diffeomorphism `M → N` carries `g` to `f`. The Lindelöf condition cannot be dropped: the discrete
spaces in a universe are manifolds of dimension zero, and there is one for each cardinal.

This applies to bordism, where cycles that are diffeomorphic over `X` are bordant. If the model
space `H` lies in `Type`, then the bordism classes of cycles in any universe form a type that is
small in the universe of `X`.
-/

public section

open Function
open scoped Manifold ContDiff

universe u uH uX

namespace ModelWithCorners

/-- **Diffeomorphism classes are small.** Let `M a` be a family of Lindelöf charted spaces over `H`,
with maps `f a : M a → X`, and let `r` be an equivalence relation on the index type that relates `a`
and `b` whenever there is a `C^n` diffeomorphism `φ : M a → M b` with `f b ∘ φ = f a`. Then the
quotient by `r` is small in the universe of `H` and `X`, whatever the universe of the spaces. -/
theorem small_quotient_of_diffeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type uH} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) {X : Type uX} {A : Type*} {M : A → Type u}
    [∀ a, TopologicalSpace (M a)] [∀ a, ChartedSpace H (M a)] [∀ a, LindelofSpace (M a)]
    (f : ∀ a, M a → X) (r : Setoid A)
    (hr : ∀ a b (φ : M a ≃ₘ^n⟮I, I⟯ M b), f b ∘ φ = f a → r a b) :
    Small.{max uH uX} (Quotient r) := by
  -- A code is a subset of `ℕ × H` with a topology, an atlas and a map to `X`.
  let Code := Σ (S : Set (ℕ × H)) (_ : TopologicalSpace S) (_ : ChartedSpace H S), S → X
  let Represents (c : Code) (a : A) : Prop :=
    letI := c.2.1
    letI := c.2.2.1
    ∃ φ : c.1 ≃ₘ^n⟮I, I⟯ M a, f a ∘ φ = c.2.2.2
  have hcode (a : A) : ∃ c, Represents c a := by
    obtain ⟨g, hg⟩ := ChartedSpace.exists_injective_nat_prod_of_lindelof H (M a)
    let e := (Equiv.ofInjective g hg).symm
    let := e.topologicalSpace
    let := e.homeomorph.pullbackChartedSpace (H := H)
    exact ⟨⟨_, _, _, f a ∘ e⟩, e.homeomorph.pullbackDiffeomorph I n,
      congrArg (f a ∘ ·) (e.homeomorph.coe_pullbackDiffeomorph I n)⟩
  choose c hc using hcode
  refine small_of_injective (f := fun q : Quotient r ↦ c q.out) fun p q (h : c p.out = c q.out) ↦ ?_
  have hq : Represents (c p.out) q.out := h ▸ hc q.out
  let := (c p.out).2.1
  let := (c p.out).2.2.1
  obtain ⟨φ, hφ⟩ := hc p.out
  obtain ⟨ψ, hψ⟩ := hq
  rw [← p.out_eq, ← q.out_eq]
  refine Quotient.sound (hr _ _ (φ.symm.trans ψ) ?_)
  rw [Diffeomorph.coe_trans, ← comp_assoc, hψ, ← hφ]
  ext x
  simp

end ModelWithCorners
