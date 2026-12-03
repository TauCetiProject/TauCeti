/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.LinearAlgebra.Prod

/-!
# Transversals of a foliation

A transversal of a foliation `F` of rank `k` on `M` is an embedded submanifold complementary to the
leaves: a `C^n` embedding `ι : N → M` whose differential at every point `z` has range
complementary to the tangent space of `F` at `ι z`,
`T_{ι z} M = dι (T_z N) ⊕ F_{ι z}`. Transversals are the domains of the holonomy germs of a
foliation: sliding a leafwise path along the leaves carries the points of one transversal near its
start to the points of another near its end, and the germ of this map is the holonomy of the path.

The condition is pointwise and does not ask the transversal to be closed, compact, or to meet
every leaf. It forces the dimension of a transversal to be the codimension of the foliation
(`TauCeti.Foliation.IsTransversal.finrank_add`). In a normed space foliated by the translates of a
subspace `S`, every affine map `z ↦ c + L z` with `L` injective and with range complementary to
`S` is a transversal (`TauCeti.Foliation.isTransversal_ofSubmodule_const_add`); for the lines of
slope `θ` in `ℝ²` this makes every vertical line `{c} × ℝ` a transversal
(`TauCeti.Foliation.isTransversal_slope`).

The closed transversals of `TauCeti.Foliation.IsClosedTransversal` are a different notion: they
are periodic curves, not required to be embedded, and their velocity is complementary to the
leaves only in codimension one.

## Main definitions

* `TauCeti.Foliation.IsTransversal F J ι`: the `C^n` embedding `ι : N → M` of a manifold modelled
  on `J` has range of its differential complementary to the tangent space of `F` at every point.

## Main results

* `TauCeti.Foliation.IsTransversal.finrank_add`: a transversal has the codimension of `F` as its
  dimension, `dim N + k = dim M`.
* `TauCeti.Foliation.isTransversal_ofSubmodule_const_add`: affine transversals of the foliation of
  a finite-dimensional normed space by the translates of a subspace.
* `TauCeti.Foliation.isTransversal_slope`: for the lines of slope `θ` in `ℝ²`, every vertical line
  is a transversal.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2;
  arXiv:math/0504095v2.
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 2.
-/

public section

noncomputable section

open Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ G H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The map `ι : N → M` is a transversal of the foliation `F`: a `C^n` embedding of a manifold `N`
modelled on `J` whose differential at every point `z` has range complementary to the tangent space
of `F` at `ι z`, so that `T_{ι z} M = dι (T_z N) ⊕ F_{ι z}`. -/
structure IsTransversal (ι : N → M) : Prop where
  /-- A transversal is a `C^n` embedding. -/
  isSmoothEmbedding : IsSmoothEmbedding J I n ι
  /-- The range of the differential of a transversal is complementary to the leaves. -/
  isCompl : ∀ z : N,
    IsCompl (LinearMap.range (mfderiv J I ι z).toLinearMap) (F.distribution (ι z))

variable {F J} {ι : N → M}

/-- A transversal is injective. -/
theorem IsTransversal.injective (hι : F.IsTransversal J ι) : Function.Injective ι :=
  hι.isSmoothEmbedding.isEmbedding.injective

/-- A transversal is continuous. -/
theorem IsTransversal.continuous (hι : F.IsTransversal J ι) : Continuous ι :=
  hι.isSmoothEmbedding.isEmbedding.continuous

/-- The differential of a transversal is injective at every point. -/
theorem IsTransversal.injective_mfderiv (hι : F.IsTransversal J ι) (z : N) :
    Function.Injective (mfderiv J I ι z) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd F.one_le (by simp)
  exact hι.isSmoothEmbedding.isImmersion.mfderiv_injective hn z

/-- **The dimension of a transversal is the codimension of the foliation.** If `ι : N → M` is a
transversal of a foliation `F` of rank `k` on a manifold modelled on a finite-dimensional space
`E`, then `dim N + k = dim M`. -/
theorem IsTransversal.finrank_add [FiniteDimensional ℝ E] (hι : F.IsTransversal J ι) (z : N) :
    finrank ℝ G + k = finrank ℝ E := by
  have hrange := LinearMap.finrank_range_of_inj (hι.injective_mfderiv z)
  have hsum := Submodule.finrank_add_eq_of_isCompl (hι.isCompl z)
  rw [F.finrank_distribution] at hsum
  -- The tangent spaces of the models `J` and `I` are `G` and `E` by definition.
  exact hrange ▸ hsum

section ofSubmodule

variable [FiniteDimensional ℝ E] (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hn : 1 ≤ n)

/-- **Affine transversals.** In the foliation of a finite-dimensional normed space `E` by the
translates of a subspace `S`, the affine map `z ↦ c + L z` is a transversal when the linear map
`L` is injective with range complementary to `S`. -/
theorem isTransversal_ofSubmodule_const_add (c : E) {L : G →L[ℝ] E}
    (hL : Function.Injective L) (hLS : IsCompl (LinearMap.range L.toLinearMap) S) :
    (ofSubmodule S hn).IsTransversal 𝓘(ℝ, G) (fun z ↦ c + L z) := by
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective L.toLinearMap hL
  have hderiv (z : G) : mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E) (fun z ↦ c + L z) z = L :=
    (L.hasFDerivAt.const_add c).hasMFDerivAt.mfderiv
  have hemb : Topology.IsEmbedding fun z ↦ c + L z :=
    (Homeomorph.addLeft c).isEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL)).isEmbedding
  refine ⟨⟨?_, hemb⟩, fun z ↦ ?_⟩
  · refine (contDiff_const.add L.contDiff).contMDiff.isImmersion_of_injective_mfderiv
      ((ofSubmodule S hn).one_le) fun z ↦ ?_
    rw [hderiv z]
    exact hL
  · rw [hderiv z, ofSubmodule_distribution]
    exact hLS

end ofSubmodule

section slope

variable (hn : 1 ≤ n)

/-- For the lines of slope `θ` in `ℝ²`, every vertical line `{c} × ℝ` is a transversal. -/
theorem isTransversal_slope (θ c : ℝ) :
    (ofSubmodule (Submodule.span ℝ {((1 : ℝ), θ)}) hn).IsTransversal 𝓘(ℝ, ℝ)
      (fun v : ℝ ↦ (c, v)) := by
  have hL : Function.Injective (ContinuousLinearMap.inr ℝ ℝ ℝ) := fun a b hab ↦ by
    simpa using congrArg Prod.snd hab
  -- The line spanned by `(1, θ)` is the graph of `a ↦ a • θ`, a complement of `0 × ℝ`.
  have hgraph : Submodule.span ℝ {((1 : ℝ), θ)} = (LinearMap.toSpanSingleton ℝ ℝ θ).graph := by
    ext ⟨a, b⟩
    simp [Submodule.mem_span_singleton, LinearMap.mem_graph_iff, eq_comm]
  have hcompl : IsCompl (LinearMap.range (ContinuousLinearMap.inr ℝ ℝ ℝ).toLinearMap)
      (Submodule.span ℝ {((1 : ℝ), θ)}) := by
    rw [ContinuousLinearMap.coe_inr, LinearMap.range_inr, hgraph]
    exact (LinearMap.isCompl_graph_ker_fst _).symm
  convert isTransversal_ofSubmodule_const_add _ hn (c, 0) hL hcompl using 2
  ext <;> simp

end slope

end Foliation

end TauCeti
