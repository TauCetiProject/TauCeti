/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Genus
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.AbelJacobi
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.Diffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.Topology.Instances.Shrink

/-!
# Finiteness of automorphism groups of compact Riemann surfaces

Let `M` be a compact connected Riemann surface of genus `g`. This file decides when the group of
biholomorphisms of `M` fixing every point of a finite set `s` is finite: exactly when
`2g - 2 + #s > 0`, that is `χ(M) < #s`
(`Diffeomorph.finite_fixingSubgroup_iff_eulerChar_lt`). This is the stability condition on the
components of a marked nodal curve, `s` being the set of marks and node branches on a component.

The three cases are treated separately.

* **Genus at least two** (Schwarz's theorem). The whole automorphism group of `M` is finite
  (`TauCeti.RiemannSurface.finite_diffeomorph_of_two_le_genus`). Pulling meromorphic functions
  back along an automorphism embeds it in the automorphism group of the function field `M(M) / ℂ`
  (`TauCeti.RiemannSurface.MeromorphicFunction.comapAlgEquiv_injective`), because meromorphic
  functions separate points. The function field has the genus of `M`
  (`TauCeti.RiemannSurface.MeromorphicFunction.genus_eq`), and the automorphism group of a function
  field of genus at least two over `ℂ` is finite (`TauCeti.finite_algEquiv_of_two_le_genus`, by
  Weierstrass points).
* **Genus zero.** `M` is biholomorphic to the Riemann sphere
  (`TauCeti.RiemannSurface.nonempty_diffeomorph_onePoint_of_genus_eq_zero`), whose automorphisms
  fixing `s` form a finite group exactly when `s` has at least three points.
* **Genus one.** `M` is biholomorphic to a complex torus `ℂ ⧸ Λ`
  (`TauCeti.RiemannSurface.exists_zlattice_nonempty_diffeomorph_of_genus_eq_one`), whose
  automorphisms fixing `s` form a finite group exactly when `s` is nonempty.

The analytic theory of compact Riemann surfaces is developed for surfaces in `Type`. A surface in
any universe is biholomorphic to one in `Type` with the same Euler characteristic, namely
`Shrink.{0} M` with the pulled-back charts, and the statements here hold in every universe.

The biholomorphisms are taken of any regularity `n ≠ 0`: they are the same maps for every such
`n` (`Diffeomorph.ofNeZero`).

## Main results

* `TauCeti.RiemannSurface.finite_diffeomorph_of_two_le_genus`: a compact connected Riemann surface
  of genus at least two has finitely many automorphisms.
* `TauCeti.RiemannSurface.nonempty_diffeomorph_onePoint_of_genus_eq_zero`: a compact connected
  Riemann surface of genus zero is biholomorphic to the Riemann sphere.
* `Diffeomorph.finite_fixingSubgroup_iff_eulerChar_lt`: the automorphisms fixing a finite set `s`
  form a finite group exactly when `χ(M) < #s`.

## References

* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Section V.1
  (finiteness of the automorphism group in genus at least two, by Weierstrass points).
* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for stability as finiteness of automorphisms.
-/

public noncomputable section

open Set
open scoped Manifold ContDiff

universe u

namespace TauCeti.RiemannSurface

namespace MeromorphicFunction

/-- **Automorphisms act faithfully on the function field.** For a compact connected Riemann
surface `Y`, a biholomorphism `X ≃ Y` is determined by its pullback of meromorphic functions,
since meromorphic functions on `Y` separate points. -/
theorem comapAlgEquiv_injective {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] :
    Function.Injective (comapAlgEquiv : (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) → _) := by
  intro e e' h
  ext x
  by_contra hx
  obtain ⟨f, hf⟩ := exists_apply_ne_apply_of_ne hx
  exact hf (by simpa using congr($h f x))

end MeromorphicFunction

/-- A compact connected Riemann surface in any universe is biholomorphic to one in `Type` with
the same Euler characteristic: `Shrink.{0} M` with the pulled-back charts. -/
private theorem exists_eulerChar_eq_nonempty_diffeomorph (M : Type u) [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] [CompactSpace M] [T2Space M] [ConnectedSpace M] :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : ChartedSpace ℂ M₀) (_ : IsManifold 𝓘(ℂ) 1 M₀)
      (_ : CompactSpace M₀) (_ : T2Space M₀) (_ : ConnectedSpace M₀),
      eulerChar M₀ = eulerChar M ∧ Nonempty (M₀ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) := by
  have := ChartedSpace.small_of_lindelof.{0} ℂ M
  let e : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let : ChartedSpace ℂ (Shrink.{0} M) := e.symm.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) 1 (Shrink.{0} M) := e.symm.pullback_isManifold 𝓘(ℂ) 1
  have : ConnectedSpace (Shrink.{0} M) := e.surjective.connectedSpace e.continuous
  have hχ : eulerChar (Shrink.{0} M) = eulerChar M :=
    ((e.trans Homeomorph.ulift.symm).eulerChar_eq.trans (eulerChar_ulift _)).symm
  exact ⟨Shrink.{0} M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hχ, ⟨e.symm.pullbackDiffeomorph 𝓘(ℂ) ∞⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {n : ℕ∞ω}

/-- **Schwarz's theorem.** A compact connected Riemann surface of genus at least two has finitely
many automorphisms, of any regularity `n ≠ 0`. -/
theorem finite_diffeomorph_of_two_le_genus (hn : n ≠ 0) (hg : 2 ≤ genus M) :
    Finite (M ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) := by
  obtain ⟨M₀, _, _, _, _, _, _, hχ, ⟨φ⟩⟩ := exists_eulerChar_eq_nonempty_diffeomorph M
  have hg₀ : 2 ≤ genus M₀ := by rwa [genus_def, hχ, ← genus_def]
  -- The automorphisms of `M₀` embed in those of its function field, of genus `genus M₀`.
  have : Finite (MeromorphicFunction M₀ ≃ₐ[ℂ] MeromorphicFunction M₀) :=
    finite_algEquiv_of_two_le_genus (MeromorphicFunction.isFunctionField (X := M₀))
      isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [MeromorphicFunction.genus_eq]; exact hg₀)
  have : Finite (M₀ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ M₀) :=
    Finite.of_injective _ MeromorphicFunction.comapAlgEquiv_injective
  -- Conjugating by `φ : M₀ ≃ M` embeds the automorphisms of `M` in those of `M₀`.
  refine Finite.of_injective (fun f : M ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ M ↦
    φ.trans ((f.ofNeZero hn).trans φ.symm)) fun f g h ↦ Diffeomorph.ext fun x ↦ ?_
  simpa using congr($h (φ.symm x))

/-- **Compact Riemann surfaces of genus zero are the Riemann sphere.** A compact connected Riemann
surface of genus zero, in any universe, is biholomorphic to `OnePoint ℂ`. -/
theorem nonempty_diffeomorph_onePoint_of_genus_eq_zero (hg : genus M = 0) :
    Nonempty (M ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  obtain ⟨M₀, _, _, _, _, _, _, hχ, ⟨φ⟩⟩ := exists_eulerChar_eq_nonempty_diffeomorph M
  have h₀ : analyticGenus M₀ = 0 := by rw [analyticGenus_eq_genus, genus_def, hχ, ← genus_def, hg]
  obtain ⟨ψ⟩ := analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint.1 h₀
  exact ⟨φ.symm.trans ψ⟩

end TauCeti.RiemannSurface

namespace Diffeomorph

open TauCeti TauCeti.RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {n : ℕ∞ω}

/-- **Stability is finiteness of automorphisms.** On a compact connected Riemann surface `M`, the
automorphisms of any regularity `n ≠ 0` fixing every point of a finite set `s` form a finite
group exactly when `χ(M) < #s`, that is `2g - 2 + #s > 0` for the genus `g` of `M`. -/
theorem finite_fixingSubgroup_iff_eulerChar_lt (hn : n ≠ 0) {s : Set M} (hs : s.Finite) :
    Finite (fixingSubgroup (I := 𝓘(ℂ)) (n := n) s) ↔ eulerChar M < s.ncard := by
  have hχ := eulerChar_eq_two_sub_two_mul_genus M
  rcases (by omega : RiemannSurface.genus M = 0 ∨ RiemannSurface.genus M = 1 ∨
    2 ≤ RiemannSurface.genus M) with hg | hg | hg
  · -- Genus zero: the Riemann sphere, stable with three special points.
    obtain ⟨e⟩ := nonempty_diffeomorph_onePoint_of_genus_eq_zero hg
    rw [(e.ofNeZero (by simp)).finite_fixingSubgroup_iff_two_lt_encard hn, ← hs.cast_ncard_eq,
      hχ, hg, Nat.ofNat_lt_cast]
    omega
  · -- Genus one: a complex torus, stable with one special point.
    obtain ⟨L, _, _, ⟨e⟩⟩ := exists_zlattice_nonempty_diffeomorph_of_genus_eq_one hg
    rw [(e.ofNeZero (by simp)).finite_fixingSubgroup_iff_nonempty hn, ← ncard_pos hs, hχ, hg]
    omega
  · -- Genus at least two: always stable, with finitely many automorphisms.
    have := finite_diffeomorph_of_two_le_genus (M := M) hn hg
    exact iff_of_true inferInstance (by omega)

end Diffeomorph
