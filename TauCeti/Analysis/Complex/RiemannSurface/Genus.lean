/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.GenusZero
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Sphere
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Topology.Instances.Shrink

/-!
# The genus of a Riemann surface

The topological genus `TauCeti.RiemannSurface.genus X = ((2 - χ(X)) / 2).toNat` is defined in
the finite-CW Euler-characteristic library. This file connects it to the complex-analytic theory.

Given `χ = 2 - 2 · genus` on both sides, the branched-cover formula
`χ(X) = deg f · χ(Y) - R(f)` becomes the Riemann–Hurwitz formula in genus form
`2 genus X - 2 = deg f · (2 genus Y - 2) + R(f)`
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.two_mul_genus_sub_two_eq_of_eulerChar_eq`, in
`TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic`).

Every compact connected Hausdorff Riemann surface satisfies `χ(X) = 2 - 2 · genus X`
(`TauCeti.RiemannSurface.eulerChar_eq_two_sub_two_mul_genus`). For `X : Type` this is read off a
canonical divisor `K`: `deg K = -χ(X)` by the topological Riemann–Hurwitz formula over the sphere,
and `deg K = 2 g_an - 2` with `g_an = genus X` by Serre duality. A surface in any universe is
biholomorphic to one in `Type`, `Shrink.{0} X` with the pulled-back charts, and the Euler
characteristic does not depend on the universe
(`TauCeti.RiemannSurface.exists_eulerChar_eq_nonempty_diffeomorph`). So Riemann–Hurwitz holds in
genus form for every finite holomorphic map of compact connected Riemann surfaces
(`TauCeti.RiemannSurface.riemannHurwitz`). The same identity `χ = 2 - 2 · genus` holds on every
closed connected oriented surface, by Poincaré duality
(`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`); the proof here instead goes
through the analytic genus.

Since `deg f ≥ 1` and `R(f) ≥ 0`, Riemann–Hurwitz compares the genera of the two surfaces, for
every finite holomorphic map `f : X → Y` from a compact Riemann surface to a connected one:

* `deg f · (genus Y - 1) ≤ genus X - 1`, with equality exactly when `f` is unramified;
* `genus Y ≤ genus X`, with equality exactly when `deg f = 1`, or `genus Y = 1` and `f` is
  unramified, or `genus Y = 0` and `R(f) = 2 deg f - 2`.

The two inequalities hold for a disconnected source as well: there `χ(X)` need not be
`2 - 2 · genus X`, but `2 genus X ≥ 1 - χ(X)` always holds, which is enough. The equality cases
need `X` connected; two disjoint spheres over a sphere are an unramified cover of genus `0`
over genus `0` with `deg f · (genus Y - 1) = -2 ≠ -1 = genus X - 1`.

In analytic genus zero, Riemann–Roch gives a finite holomorphic map `X → ℙ¹` of degree one
(`TauCeti.RiemannSurface.exists_finiteHolomorphicMap_degree_eq_one_of_analyticGenus_eq_zero`).
It is unramified
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.ramificationDegree_eq_zero_of_degree_eq_one`), so
the topological Riemann–Hurwitz formula over the sphere gives `χ(X) = 2` and topological genus
`0`. Conversely, the analytic genus does not increase under finite holomorphic maps of compact
connected Riemann surfaces, since it is the topological genus. So a compact Riemann surface that
is the image of a finite holomorphic map from the Riemann sphere has genus `0` and is the Riemann
sphere, the Riemann surface form of Lüroth's theorem.

The topological genus is also half the first rational Betti number, `TauCeti.surfaceGenus X`, by
Poincaré duality (`TauCeti.HomologicalOrientation.genus_eq_surfaceGenus`). So a compact connected
Riemann surface whose first rational homology has dimension at most one is the Riemann sphere,
and in particular simply connected. This is how the components of a nodal curve of arithmetic
genus zero are recognised as Riemann spheres.

## Main results

* `TauCeti.RiemannSurface.exists_eulerChar_eq_nonempty_diffeomorph`: a compact connected Riemann
  surface in any universe is biholomorphic to one in `Type` with the same Euler characteristic.
* `TauCeti.RiemannSurface.eulerChar_eq_two_sub_two_mul_genus`: `χ(X) = 2 - 2 · genus X` for a
  compact connected Riemann surface.
* `TauCeti.RiemannSurface.eulerChar_eq_two_of_genus_eq_zero`: a compact connected Riemann surface of
  genus `0` has `χ(X) = 2`.
* `TauCeti.RiemannSurface.riemannHurwitz`: the Riemann–Hurwitz formula
  `2 genus X - 2 = deg f · (2 genus Y - 2) + R(f)` for compact connected Riemann surfaces.
* `TauCeti.RiemannSurface.eulerChar_eq_two_of_analyticGenus_eq_zero` and
  `TauCeti.RiemannSurface.genus_eq_zero_of_analyticGenus_eq_zero`: a compact connected Riemann
  surface with analytic genus `0` has `χ(X) = 2` and topological
  genus `0`.
* `TauCeti.RiemannSurface.analyticGenus_eq_surfaceGenus`: the analytic genus is half the first
  rational Betti number, `TauCeti.surfaceGenus X`.
* `TauCeti.RiemannSurface.genus_eq_zero_iff_nonempty_diffeomorph_onePoint`: a compact connected
  Riemann surface, in any universe, has topological genus `0` exactly when it is the Riemann
  sphere.
* `TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint` and
  `TauCeti.RiemannSurface.simplyConnectedSpace_of_surfaceGenus_eq_zero`: a compact connected
  Riemann surface of genus `TauCeti.surfaceGenus X = 0` is the Riemann sphere, and so is simply
  connected.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.degree_mul_genus_sub_one_le`,
  `TauCeti.RiemannSurface.FiniteHolomorphicMap.degree_mul_genus_sub_one_eq_iff`: the bound
  `deg f · (genus Y - 1) ≤ genus X - 1` and its equality case.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.genus_le_genus`,
  `TauCeti.RiemannSurface.FiniteHolomorphicMap.genus_eq_genus_iff`: `genus Y ≤ genus X` and its
  equality case.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.analyticGenus_le_analyticGenus`: the same
  inequality for the analytic genus.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.nonempty_diffeomorph_onePoint`: a Riemann surface
  covered by the Riemann sphere is biholomorphic to it.

## Checks

The Riemann sphere and the level-one modular curve have genus `0`: see
`TauCeti.RiemannSurface.genus_onePoint_complex` (in
`TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus`) and
`TauCeti.ModularGroup.genus_compactifiedQuotient`.

## References

* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II §4.
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §17 (Theorem 17.14, the Riemann–Hurwitz formula).
-/

public section

noncomputable section

open scoped Manifold ContDiff

universe u

namespace TauCeti

namespace RiemannSurface

section AnalyticGenus

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **Analytic genus zero gives Euler characteristic two.** A compact connected Riemann surface
with analytic genus `0` has `χ(X) = 2`. -/
theorem eulerChar_eq_two_of_analyticGenus_eq_zero (h : analyticGenus X = 0) :
    eulerChar X = 2 := by
  obtain ⟨F, hF⟩ := exists_finiteHolomorphicMap_degree_eq_one_of_analyticGenus_eq_zero h
  rw [F.eulerChar_eq_two_mul_degree_sub_ramificationDegree, hF,
    F.ramificationDegree_eq_zero_of_degree_eq_one hF]
  norm_num

/-- **Analytic genus zero gives topological genus zero.** A compact connected Riemann surface
with analytic genus `0` has topological genus `0`. -/
theorem genus_eq_zero_of_analyticGenus_eq_zero (h : analyticGenus X = 0) : genus X = 0 :=
  genus_eq_of_eulerChar_eq (by rw [eulerChar_eq_two_of_analyticGenus_eq_zero h]; norm_num)

/-- **The analytic genus is half the first Betti number.** On a compact connected Hausdorff
Riemann surface, `g_an` is the genus `TauCeti.surfaceGenus X = ⌊dim H₁(X; ℚ) / 2⌋` read off
rational homology: the analytic genus is the topological genus, which on a closed oriented
surface is half the first Betti number. -/
theorem analyticGenus_eq_surfaceGenus : analyticGenus X = surfaceGenus X := by
  rw [analyticGenus_eq_genus,
    (complexHomologicalOrientation X).genus_eq_surfaceGenus Complex.finrank_real_complex]

/-- **A Riemann surface with no first homology is the Riemann sphere.** A compact connected
Hausdorff Riemann surface has genus `TauCeti.surfaceGenus X = 0`, that is `dim H₁(X; ℚ) ≤ 1`,
exactly when it is biholomorphic to the Riemann sphere. -/
theorem surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint :
    surfaceGenus X = 0 ↔ Nonempty (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  rw [← analyticGenus_eq_surfaceGenus, analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint]

/-- **The Riemann sphere has genus zero**: `TauCeti.surfaceGenus (OnePoint ℂ) = 0`. -/
@[simp]
theorem surfaceGenus_onePoint_complex : surfaceGenus (OnePoint ℂ) = 0 :=
  surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.mpr ⟨Diffeomorph.refl _ _ _⟩

/-- **A Riemann surface of genus zero is simply connected.** A compact connected Hausdorff Riemann
surface with `TauCeti.surfaceGenus X = 0` is biholomorphic, hence homeomorphic, to the Riemann
sphere, which is simply connected. -/
theorem simplyConnectedSpace_of_surfaceGenus_eq_zero (h : surfaceGenus X = 0) :
    SimplyConnectedSpace X := by
  obtain ⟨φ⟩ := surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.1 h
  exact φ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

end AnalyticGenus

section EulerNumber

/-- `χ = 2 - 2 · genus` for compact connected Riemann surfaces in `Type`, where the analytic
theory lives: a canonical divisor `K` has `deg K = 2 g_an - 2` and `deg K = -χ(X)`, and
`g_an = genus X`. -/
private theorem eulerChar_eq_two_sub_two_mul_genus_of_type (X : Type) [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    eulerChar X = 2 - 2 * (genus X : ℤ) := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := X)
  have h := hK.degree_eq_two_mul_analyticGenus_sub_two
  rw [hK.degree_eq_neg_eulerChar, analyticGenus_eq_genus] at h
  omega

/-- **Compact Riemann surfaces come from `Type`.** A compact connected Riemann surface in any
universe is biholomorphic to one in `Type` with the same Euler characteristic: `Shrink.{0} M`
with the pulled-back charts. This transfers the analytic theory, developed for surfaces in
`Type`, to every universe. -/
theorem exists_eulerChar_eq_nonempty_diffeomorph (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [T2Space M] [ConnectedSpace M] :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : ChartedSpace ℂ M₀) (_ : IsManifold 𝓘(ℂ) 1 M₀)
      (_ : CompactSpace M₀) (_ : T2Space M₀) (_ : ConnectedSpace M₀),
      eulerChar M₀ = eulerChar M ∧ Nonempty (M₀ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) := by
  have := ChartedSpace.small_of_lindelof.{0} ℂ M
  let e : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let : ChartedSpace ℂ (Shrink.{0} M) := e.symm.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) 1 (Shrink.{0} M) := e.symm.pullback_isManifold 𝓘(ℂ) 1
  have : ConnectedSpace (Shrink.{0} M) := e.surjective.connectedSpace e.continuous
  -- `ULift` does not change Euler characteristics.
  have hχ : eulerChar (Shrink.{0} M) = eulerChar M :=
    ((e.trans Homeomorph.ulift.symm).eulerChar_eq.trans (eulerChar_ulift _)).symm
  exact ⟨Shrink.{0} M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hχ, ⟨e.symm.pullbackDiffeomorph 𝓘(ℂ) ∞⟩⟩

/-- **The Euler number of a compact Riemann surface.** A compact connected Hausdorff Riemann
surface `X` has Euler characteristic `χ(X) = 2 - 2 · genus X`; equivalently, `χ(X)` is even and
at most `2` (Miranda, Chapter II §4; Forster, §17). -/
theorem eulerChar_eq_two_sub_two_mul_genus (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    eulerChar X = 2 - 2 * (genus X : ℤ) := by
  obtain ⟨X₀, _, _, _, _, _, _, hχ, _⟩ := exists_eulerChar_eq_nonempty_diffeomorph X
  rw [eulerChar_eq_two_sub_two_mul_genus_iff, ← hχ, ← eulerChar_eq_two_sub_two_mul_genus_iff]
  exact eulerChar_eq_two_sub_two_mul_genus_of_type X₀

/-- **Genus zero gives Euler characteristic two.** A compact connected Hausdorff Riemann surface of
genus `0`, in any universe, has `χ(X) = 2`. -/
theorem eulerChar_eq_two_of_genus_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] (h : genus X = 0) :
    eulerChar X = 2 := by
  simp [eulerChar_eq_two_sub_two_mul_genus, h]

/-- **Compact Riemann surfaces of genus zero are the Riemann sphere.** A compact connected Riemann
surface, in any universe, has genus zero exactly when it is biholomorphic to `OnePoint ℂ`. -/
theorem genus_eq_zero_iff_nonempty_diffeomorph_onePoint {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [T2Space M] [ConnectedSpace M] :
    genus M = 0 ↔ Nonempty (M ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  obtain ⟨M₀, _, _, _, _, _, _, hχ, ⟨φ⟩⟩ := exists_eulerChar_eq_nonempty_diffeomorph M
  have hg : genus M = analyticGenus M₀ := by rw [analyticGenus_eq_genus, genus_def, genus_def, hχ]
  rw [hg, analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- **The Riemann–Hurwitz formula.** For a finite holomorphic map `f : X → Y` of compact connected
Hausdorff Riemann surfaces, `2 genus X - 2 = deg f · (2 genus Y - 2) + R(f)`, where
`R(f) = ∑ₓ (eₓ - 1)` is the ramification degree (Forster, Theorem 17.14; Miranda, Chapter II
§4). `Y` is compact and nonempty as the image of `X`. -/
theorem riemannHurwitz {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [PreconnectedSpace Y]
    (f : FiniteHolomorphicMap X Y) :
    2 * (genus X : ℤ) - 2 =
      degree f * (2 * (@genus Y _ f.finiteCWType_codomain : ℤ) - 2) + ramificationDegree f := by
  have := f.compactSpace_codomain
  have : ConnectedSpace Y := { toNonempty := ⟨f (Classical.arbitrary X)⟩ }
  exact f.two_mul_genus_sub_two_eq_of_eulerChar_eq (eulerChar_eq_two_sub_two_mul_genus X)
    (eulerChar_eq_two_sub_two_mul_genus Y)

namespace FiniteHolomorphicMap

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y] [FiniteCWType Y]
  (f : FiniteHolomorphicMap X Y)

/-- **The multiplicity bound** of Riemann–Hurwitz: `deg f · (genus Y - 1) ≤ genus X - 1` for a
finite holomorphic map `f : X → Y` from a compact Riemann surface to a connected one. When
`genus Y ≥ 2` this bounds the degree of a finite holomorphic map out of `X` by
`(genus X - 1) / (genus Y - 1)`. The source `X` need not be connected. -/
theorem degree_mul_genus_sub_one_le : (degree f : ℤ) * (genus Y - 1) ≤ genus X - 1 := by
  have := f.compactSpace_codomain
  have : ConnectedSpace Y := { toNonempty := ⟨f f.nonconstant.choose⟩ }
  -- `genus X ≥ (1 - χ(X)) / 2`, and `χ(X) = deg f · (2 - 2 genus Y) - R(f)`
  have hX := genus_def X
  have hY := eulerChar_eq_two_sub_two_mul_genus Y
  have h := f.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
  have hd : (degree f : ℤ) * (2 - 2 * genus Y) = -2 * ((degree f : ℤ) * (genus Y - 1)) := by ring
  rw [hY, hd] at h
  omega

/-- The multiplicity bound `deg f · (genus Y - 1) ≤ genus X - 1` is an equality exactly when `f`
is unramified, for a compact connected source `X`. -/
theorem degree_mul_genus_sub_one_eq_iff [ConnectedSpace X] :
    (degree f : ℤ) * (genus Y - 1) = genus X - 1 ↔ ramificationDegree f = 0 := by
  have := riemannHurwitz f
  constructor <;> intro h <;> linarith

include f in
/-- **The genus does not increase under finite holomorphic maps**: if `f : X → Y` is a finite
holomorphic map from a compact Riemann surface to a connected one, then `genus Y ≤ genus X`. The
source `X` need not be connected. -/
theorem genus_le_genus : genus Y ≤ genus X := by
  have h := f.degree_mul_genus_sub_one_le
  have hd : (1 : ℤ) ≤ degree f := by exact_mod_cast degree_pos f
  rcases Nat.eq_zero_or_pos (genus Y) with h0 | h0
  · omega
  · have : (1 : ℤ) * (genus Y - 1) ≤ degree f * (genus Y - 1) :=
      mul_le_mul_of_nonneg_right hd (by omega)
    omega

/-- **The equality case of `genus Y ≤ genus X`.** A finite holomorphic map `f : X → Y` of compact
connected Riemann surfaces preserves the genus exactly when it has degree one, or `Y` has genus one
and `f` is unramified, or `Y` has genus zero and the ramification degree is `2 deg f - 2`. -/
theorem genus_eq_genus_iff [ConnectedSpace X] :
    genus X = genus Y ↔ degree f = 1 ∨ genus Y = 1 ∧ ramificationDegree f = 0 ∨
      genus Y = 0 ∧ ramificationDegree f + 2 = 2 * degree f := by
  have h := riemannHurwitz f
  have hd : (1 : ℤ) ≤ degree f := by exact_mod_cast degree_pos f
  constructor
  · intro hg
    rw [hg] at h
    rcases lt_trichotomy (genus Y) 1 with h0 | h1 | h2
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      rw [show genus Y = 0 by omega] at h
      push_cast at h
      omega
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      rw [h1] at h
      push_cast at h
      omega
    · refine Or.inl ?_
      -- `(deg f - 1) (2 genus Y - 2) + R = 0` with both summands nonnegative.
      have hpos : (0 : ℤ) < 2 * genus Y - 2 := by omega
      have : ((degree f : ℤ) - 1) * (2 * genus Y - 2) ≤ 0 := by linarith
      have : (degree f : ℤ) - 1 ≤ 0 := nonpos_of_mul_nonpos_left this hpos
      omega
  · rintro (h1 | ⟨h1, hR⟩ | ⟨h0, hR⟩)
    · rw [h1, ramificationDegree_eq_zero_of_degree_eq_one h1] at h
      push_cast at h
      omega
    · rw [h1, hR] at h
      push_cast at h
      omega
    · rw [h0] at h ⊢
      have : (ramificationDegree f : ℤ) + 2 = 2 * degree f := by exact_mod_cast hR
      push_cast at h
      omega

end FiniteHolomorphicMap

end EulerNumber

section GenusComparison

namespace FiniteHolomorphicMap

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [PreconnectedSpace Y]

/-- **The analytic genus does not increase under finite holomorphic maps**: if `f : X → Y` is a
finite holomorphic map from a compact connected Riemann surface to a connected one, then
`g_an(Y) ≤ g_an(X)`. Both analytic genera are topological genera. -/
theorem analyticGenus_le_analyticGenus [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (f : FiniteHolomorphicMap X Y) : analyticGenus Y ≤ analyticGenus X := by
  have := f.compactSpace_codomain
  have : ConnectedSpace Y := f.surjective.connectedSpace f.holomorphic.continuous
  rw [analyticGenus_eq_genus, analyticGenus_eq_genus]
  exact f.genus_le_genus

/-- **A Riemann surface covered by the Riemann sphere is the Riemann sphere.** If a connected
Hausdorff Riemann surface `Y` is the target of a finite holomorphic map from the Riemann sphere,
then `Y` is biholomorphic to the Riemann sphere: its analytic genus is at most that of the sphere,
which is `0`. This is the Riemann surface form of Lüroth's theorem. -/
theorem nonempty_diffeomorph_onePoint (f : FiniteHolomorphicMap (OnePoint ℂ) Y) :
    Nonempty (Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  have := f.compactSpace_codomain
  have : ConnectedSpace Y := f.surjective.connectedSpace f.holomorphic.continuous
  refine analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.1 (Nat.eq_zero_of_le_zero ?_)
  simpa using f.analyticGenus_le_analyticGenus

end FiniteHolomorphicMap

end GenusComparison

end RiemannSurface

end TauCeti
