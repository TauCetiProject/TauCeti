/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.LivesOver
public import TauCeti.Geometry.Manifold.Orientation.Cover.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass

/-!
# The twisted fundamental class lives over the fundamental class at every point

Let `M` be a compact boundaryless smooth manifold of dimension `n + 1`, orientable or not, with
orientation double cover `π : M' → M` and orientation-twisted fundamental class
`[M]_or ∈ Hₙ₊₁(M; o(TM))` (`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`). This file
shows that `[M]_or` lives over the fundamental class of `M` at every point `b`: its localization

`Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ {b}; o(TM))`

is nonzero
(`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_id_twistedFundamentalClass`).
More generally, for any map `p : M → N` and any `b` in its range, the localization
`Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ p⁻¹(b); o(TM))` of `[M]_or` is nonzero
(`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_twistedFundamentalClass`).
These are instances of `TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`, which is
stated for an arbitrary local system `K`. Here `K` is `o(TM)`, so the statement makes sense even
when `M` has no integral fundamental class: for a compact connected `M` with no homological
orientation, such as `ℝP²`, the integral top homology `Hₙ₊₁(M; ℤ)` vanishes
(`TauCeti.subsingleton_singularHomology_of_isEmpty_homologicalOrientation`).

The proof reads `[M]_or` on the cover. Reading functions on the fibres of `π` as formal sums of
sheets carries `[M]_or` to the class of `[M']` in the homology of `M` twisted by the permutation
local system `ℤ[π⁻¹ x]`, and localization commutes with this change of coefficients. Relative to
the complement of the fibre `p⁻¹(b)`, the twisted homology of `M` with coefficients in `ℤ[π⁻¹ x]`
is the relative singular homology of `(M', M' ∖ π⁻¹(p⁻¹(b)))`, compatibly with the absolute
comparison (`IsCoveringMap.singularHomologyπ_comp_singularPairHomologyPermutationIso_hom`,
`IsCoveringMap.livesOverFundamentalClass_signLocalSystem_of_signHomologyToCover`). So the
localization of `[M]_or` at `b` vanishes only if the image of `[M']` in
`Hₙ₊₁(M', M' ∖ π⁻¹(p⁻¹(b)); ℤ)` does, and then so does its further image in the local homology
`Hₙ₊₁(M', M' ∖ {x}; ℤ)` at a point `x` over `p⁻¹(b)`. That image is the local orientation of `M'`
at `x`, which is nonzero.

## Main results

* `TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_twistedFundamentalClass`: the
  orientation-twisted fundamental class lives over the fundamental class along any map, at every
  point of its range.
* `TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_id_twistedFundamentalClass`: the
  orientation-twisted fundamental class lives over the fundamental class at every point.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H, the orientation
  local system and the fundamental class of a nonorientable manifold with twisted coefficients.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti.LocalCoefficientSystem
open scoped Manifold

namespace TauCeti.Manifold.OrientationCover

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1) [CompactSpace M]

/-- The fundamental class `[M']` of the orientation cover lives over the fundamental class at `b`
for `p ∘ π`, for a map `p : M → N` and a point `b` in its range: its image in the local homology at
a point of the cover over `p⁻¹(b)` is a local orientation. -/
private theorem livesOverFundamentalClass_coverFundamentalClass {N : Type*} (p : M → N) {b : N}
    (hb : b ∈ Set.range p) :
    LivesOverFundamentalClass (ModuleCat.of ℤ ℤ) (p ∘ projHom (E := E) M) b
      (coverFundamentalClass M hE) := by
  obtain ⟨a, rfl⟩ := hb
  obtain ⟨x, hx⟩ := VectorBundleOrientationCover.surjective_proj (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : M → Type)) (Fintype.card_fin _) a
  -- The cover has a fundamental class with coefficients in `ℤ`, transported from `ULift ℤ`.
  have hfund : IsFundamentalClass (coverFundamentalClass M hE) := by
    rw [coverFundamentalClass_def, uliftIntHomologyIso_hom]
    exact (isFundamentalClass_singularHomologyFunctor_map_app_iff uliftIntIso _).2
      ((homologicalOrientation hE).isFundamentalClass_fundamentalClass hE)
  -- The point `x` lies in the fibre over `p⁻¹(b)`, where the local orientation is nonzero.
  rw [← hx]
  exact .of_singularHomologyToLocalHomology_ne_zero _
    (hfund.singularHomologyToLocalHomology_ne_zero hE x)

/-- **The twisted fundamental class lives over the fundamental class along any map**: for a map
`p : M → N` and a point `b` in its range, the localization
`Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ p⁻¹(b); o(TM))` sends the orientation-twisted fundamental class
`[M]_or` to a nonzero class. This holds whether or not `M` is orientable. -/
theorem livesOverFundamentalClass_twistedFundamentalClass {N : Type*} (p : M → N) {b : N}
    (hb : b ∈ Set.range p) :
    ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck).LivesOverFundamentalClass p b
        (twistedFundamentalClass M hE) :=
  (isCoveringMap_projHom E M).livesOverFundamentalClass_signLocalSystem_of_signHomologyToCover
    ℤ p b VectorBundleOrientationCover.proj_comp_deck (finite_preimage_projHom M) <| by
      -- Read on the cover, the twisted fundamental class is `[M']`.
      rw [IsCoveringMap.signHomologyToCover_def, ModuleCat.comp_apply,
        singularHomologyPermutationIso_inv_twistedFundamentalClass]
      exact livesOverFundamentalClass_coverFundamentalClass hE p hb

/-- **The twisted fundamental class lives over the fundamental class at every point**: the
localization `Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ {b}; o(TM))` sends the orientation-twisted fundamental
class `[M]_or` to a nonzero class, for every point `b` of `M`. This holds whether or not `M` is
orientable. -/
theorem livesOverFundamentalClass_id_twistedFundamentalClass (b : M) :
    ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck).LivesOverFundamentalClass (id : M → M) b
        (twistedFundamentalClass M hE) :=
  livesOverFundamentalClass_twistedFundamentalClass hE id ⟨b, rfl⟩

end TauCeti.Manifold.OrientationCover
