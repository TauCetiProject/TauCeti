/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart

/-!
# Equivariant symplectic charts of subsets of a normed space

Let `S` be a subset of a normed space `X` with a continuous bilinear form `Ω`, and let `D` be a
symplectic chart of `S` at `0` by a subspace `ℋ`. Suppose that the elements `g` of a type `K`, for
instance a group, act by maps `T g` on `X` and by linear maps `L g` on `ℋ`. The chart is equivariant
if its domain is invariant and `D (L g y) = T g (D y)`.

Equivariant charts exist under the following hypotheses. The subspace `ℋ` is finite-dimensional, and
`Ω` is alternating and nondegenerate on `ℋ`. Each `T g` restricts to `L g` on `ℋ`. There is a local
diffeomorphism `φ` of `X` with `S = φ⁻¹(ℋ)` that fixes `0`, is tangent to the identity there, has an
invariant domain and commutes with the `T g`. Finally, `0` has arbitrarily small invariant open
neighbourhoods in `X`. Then there are arbitrarily small equivariant charts of `S`.

On any equivariant chart, if `T g` is linear and preserves `Ω`, then `L g` preserves the symplectic
form.

## Main definitions

* `TauCeti.SymplecticSubspaceChart.IsEquivariantStraightening`: the local diffeomorphisms of `X`
  that straighten `S` onto `ℋ` and commute with the `T g`.
* `TauCeti.SymplecticSubspaceChart.IsEquivariant`: the equivariant symplectic charts.
* `TauCeti.SymplecticSubspaceChart.IsSymplecticSelfMap`: an abbreviation for the symplectic maps
  (`TauCeti.SmoothTwoForm.IsSymplecticMap`) of the domain of a chart to itself.

## Main results

* `TauCeti.SymplecticSubspaceChart.exists_isEquivariant_of_isEquivariantStraightening`: existence of
  small equivariant charts.
* `TauCeti.SymplecticSubspaceChart.IsEquivariant.isSymplecticSelfMap`: linear symmetries that
  preserve `Ω` preserve the symplectic form of an equivariant chart.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SymplecticSubspaceChart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : X →L[ℝ] X →L[ℝ] ℝ}
  {ℋ : Submodule ℝ X} {S : Set X} {K : Type*}

/-- A local homeomorphism `φ` of a normed space `X` is an **equivariant straightening at `0`** of a
subset `S` onto a subspace `ℋ`, for maps `T g` of `X`, if it is smooth with smooth inverse, fixes
`0` and is tangent to the identity there, `S = φ⁻¹(ℋ)`, its domain is invariant under every `T g`,
and it commutes with every `T g` on its domain. -/
structure IsEquivariantStraightening (φ : OpenPartialHomeomorph X X) (ℋ : Submodule ℝ X) (S : Set X)
    (T : K → X → X) : Prop where
  zero_mem_source : 0 ∈ φ.source
  map_zero : φ 0 = 0
  hasFDerivAt_zero : HasFDerivAt φ (.id ℝ X) 0
  contDiffOn : ContDiffOn ℝ ∞ φ φ.source
  contDiffOn_symm : ContDiffOn ℝ ∞ φ.symm φ.target
  preimage_eq : φ ⁻¹' ℋ = S
  apply_mem_source (g : K) {a : X} (ha : a ∈ φ.source) : T g a ∈ φ.source
  map_apply (g : K) {a : X} (ha : a ∈ φ.source) : φ (T g a) = T g (φ a)

/-- A symplectic chart `D` of a subset of `X` by a subspace `ℋ` is **equivariant** for linear maps
`L g` of `ℋ` and maps `T g` of `X` if its domain is invariant under every `L g`, and
`D (L g y) = T g (D y)`. -/
structure IsEquivariant (D : SymplecticSubspaceChart Ω ℋ S) (L : K → ℋ →L[ℝ] ℋ) (T : K → X → X) :
    Prop where
  apply_mem_source (g : K) {y : ℋ} (hy : y ∈ D.source) : L g y ∈ D.source
  map_apply (g : K) (y : D.source) : D ⟨L g y, apply_mem_source g y.property⟩ = T g (D y)

/-- A map `f` of the domain of a symplectic chart to itself is **symplectic** if it is a symplectic
map from the form of the chart to itself, `TauCeti.SmoothTwoForm.IsSymplecticMap D.form D.form f`.
This abbreviation takes the normed space and manifold structures from the type of `D`. Statements
about a concrete subspace `ℋ` of a Sobolev space need this, since instance search for the norm of
such an `ℋ` times out. -/
abbrev IsSymplecticSelfMap (D : SymplecticSubspaceChart Ω ℋ S) (f : D.source → D.source) : Prop :=
  D.form.IsSymplecticMap D.form f

/-- **Existence of equivariant symplectic charts.** Let the continuous alternating form `Ω` be
nondegenerate on the finite-dimensional subspace `ℋ`, and let the maps `T g` of `X` restrict to the
linear maps `L g` of `ℋ`. Suppose that `S` has an equivariant straightening onto `ℋ`, and that `0`
has arbitrarily small open neighbourhoods that are invariant under all `T g`. Then every
neighbourhood `N` of `0` contains the range of an equivariant symplectic chart of `S` whose range is
open in `S`. -/
theorem exists_isEquivariant_of_isEquivariantStraightening [FiniteDimensional ℝ ℋ]
    {L : K → ℋ →L[ℝ] ℋ} {T : K → X → X}
    (hΩ : ∀ a, Ω a a = 0) (hnd : ∀ v : ℋ, (∀ w : ℋ, Ω v w = 0) → v = 0)
    (hLT : ∀ g v, (L g v : X) = T g v)
    {φ : OpenPartialHomeomorph X X} (hφ : IsEquivariantStraightening φ ℋ S T)
    (hT : ∀ V ∈ 𝓝 (0 : X), ∃ O, IsOpen O ∧ 0 ∈ O ∧ (∀ g, ∀ a ∈ O, T g a ∈ O) ∧ O ⊆ V)
    {N : Set X} (hN : N ∈ 𝓝 0) :
    ∃ D : SymplecticSubspaceChart Ω ℋ S, D.IsEquivariant L T ∧ range D ⊆ N ∧
      ∃ O, IsOpen O ∧ range D = O ∩ S := by
  obtain ⟨h0, hφ0, hφ', hφ, hφs, rfl, hφ₁, hφ₂⟩ := hφ
  obtain ⟨U₀, h0U, h⟩ :=
    exists_forall_source_eq_of_openPartialHomeomorph ℋ φ hΩ hnd h0 hφ0 hφ' hφ hφs
  -- The inverse of `φ` maps the points of `ℋ` near `0` to `N`.
  have h0t : (0 : X) ∈ φ.target := hφ0 ▸ φ.map_source h0
  have hφ0' : φ.symm 0 = 0 := by simpa [hφ0] using φ.left_inv h0
  have hV : φ.symm ⁻¹' N ∈ 𝓝 (0 : X) :=
    (φ.continuousAt_symm h0t).preimage_mem_nhds (by rwa [hφ0'])
  obtain ⟨V, hV', hVU⟩ := (mem_nhds_subtype _ _ _).1 (U₀.isOpen.mem_nhds h0U)
  obtain ⟨O, hO, hO0, hOT, hOV⟩ := hT _ (inter_mem hV' hV)
  let U : Opens ℋ := ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtypeVal⟩
  have hU (g : K) (y : ℋ) (hy : y ∈ U) : L g y ∈ U :=
    mem_preimage.2 (hLT g y ▸ hOT g y hy)
  obtain ⟨D, hDU, hD, hDO⟩ := h U (fun y hy ↦ hVU (hOV hy).1) hO0
  refine ⟨D, ⟨fun g y hy ↦ hDU.ge (hU g y (hDU.le hy)), fun g y ↦ ?_⟩, ?_, hDO⟩
  · refine φ.injOn (hD _).1 (hφ₁ g (hD y).1) ?_
    rw [(hD _).2, hφ₂ g (hD y).1, (hD y).2, hLT]
  · rintro _ ⟨y, rfl⟩
    have hy : φ.symm y ∈ N := (hOV (hDU.le y.property)).2
    rwa [← (hD y).2, φ.left_inv (hD y).1] at hy

namespace IsEquivariant

variable {D : SymplecticSubspaceChart Ω ℋ S} {L : K → ℋ →L[ℝ] ℋ} {T : K → X → X}
  (hD : D.IsEquivariant L T)

include hD

/-- On an equivariant chart `T g` carries the point of `y` to the point of `y'` if and only if `L g`
carries `y` to `y'`. -/
theorem map_eq_iff (g : K) (y y' : D.source) : T g (D y) = D y' ↔ L g y = y' := by
  rw [← hD.map_apply, D.isEmbedding_toFun.injective.eq_iff, Subtype.ext_iff]

/-- **Linear symmetries preserve the form of an equivariant chart.** If `T g` is a continuous linear
map that preserves `Ω`, then `L g` is a symplectic map of the domain of the chart. -/
theorem isSymplecticSelfMap (g : K) (hT : ∃ A : X →L[ℝ] X, ∀ a, A a = T g a)
    (hΩ : ∀ a b, Ω (T g a) (T g b) = Ω a b) :
    D.IsSymplecticSelfMap fun y ↦ ⟨L g y, hD.apply_mem_source g y.property⟩ := by
  obtain ⟨A, hA⟩ := hT
  exact D.isSymplecticMap_of_apply_eq (T := A) (fun a b ↦ by rw [hA, hA, hΩ])
    (fun _ hy ↦ hD.apply_mem_source g hy) fun y ↦ (hD.map_apply g y).trans (hA _).symm

end IsEquivariant

end TauCeti.SymplecticSubspaceChart
