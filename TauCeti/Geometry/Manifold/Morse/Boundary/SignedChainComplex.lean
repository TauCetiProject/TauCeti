/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.GradedIntegral
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.ModuleCat.Finrank

/-!
# The integral Morse chain complex

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `𝔬 : TauCeti.MorseOrientation f X` orientations of the unstable
manifolds. The integral Morse boundary `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary` with
coefficients in a ring `R` squares to zero
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary`), so
its graded pieces `TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt` are the differentials of
a chain complex of `R`-modules indexed by `ℕ`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplex`). Its term in degree `n` is the
free `R`-module on the critical points of index `n`, and its differential from degree `n + 1` to
degree `n` counts the trajectories between critical points with their signs. Its homology is the
Morse homology of `(f, X)` with coefficients in `R`.

The vanishing of `∂ ∘ ∂` also holds without the Morse–Smale condition in some cases. In dimension
at most one it holds for every pseudo-gradient and every choice of orientations, since there are no
critical points of index `2`
(`signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one`).
Once it holds over `ℤ`, it holds with coefficients in every ring
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_int`).

With coefficients in `ZMod 2`, the complex is the mod-two Morse complex
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseComplex`, whatever the orientations
(`IsMorseSmale.signedMorseComplex_zmod_two`). The complex and its homology vanish above the
dimension of `M`. When the boundary vanishes, the homology in degree `n` is free of rank the number
of critical points of index `n`
(`IsMorseSmale.free_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero` and
`IsMorseSmale.finrank_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero` in the namespace
`TauCeti.IsAdaptedPseudoGradient`). If `f` has a unique critical point of index `0` and the
differential from degree `1` to degree `0` vanishes, the homology in degree `0` is `R`
(`IsMorseSmale.nonempty_linearEquiv_homology_zero_signedMorseComplex`).

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.signedMorseComplex`: the integral Morse chain complex, with coefficients in a ring
  `R`.
* `IsMorseSmale.signedMorseComplex_X`, `IsMorseSmale.signedMorseComplex_d_apply`: its terms and
  differentials.
* `signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_int`: `∂² = 0` over `ℤ` gives `∂² = 0`
  with coefficients in every ring.
* `IsMorseSmale.signedMorseComplex_zmod_two`: modulo two it is the mod-two Morse complex.
* `signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one`: `∂² = 0` in dimension
  at most one.
* `IsMorseSmale.free_signedMorseComplex_X`: its terms are free modules.
* `IsMorseSmale.isZero_homology_signedMorseComplex_of_finrank_lt`: the homology vanishes above the
  dimension.
* `IsMorseSmale.free_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero`,
  `IsMorseSmale.finrank_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero`: with zero
  boundary, the homology is free of rank the number of critical points of each index.
* `IsMorseSmale.nonempty_linearEquiv_homology_zero_signedMorseComplex`: with a unique minimum and
  zero differential into degree `0`, the homology in degree `0` is `R`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (the Morse complex over `ℤ`).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients and its homology).
-/

public section

open CategoryTheory Limits Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {R : Type*} [Ring R]

/-- If the total integral Morse boundary vanishes, so does every graded boundary. -/
theorem signedMorseBoundaryAt_eq_zero_of_signedMorseBoundary_eq_zero
    (h0 : hX.signedMorseBoundary 𝔬 hf R = 0) (n : ℕ) :
    hX.signedMorseBoundaryAt 𝔬 hf R n = 0 :=
  LinearMap.ext fun c ↦ Finsupp.mapDomain_injective Subtype.val_injective <| by
    simp [mapDomain_signedMorseBoundaryAt, h0]

/-- **`∂² = 0` in dimension at most one.** On a manifold of dimension at most one the integral
Morse boundary squares to zero, with coefficients in any ring and whatever the orientations and the
pseudo-gradient: a composite of two graded boundaries starts at critical points of index at least
`2`, and there are none. -/
theorem signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one
    (hdim : finrank ℝ E ≤ 1) :
    hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 := by
  refine (signedMorseBoundaryAt_comp_signedMorseBoundaryAt_eq_zero_iff hf).1 fun n ↦ ?_
  have : IsEmpty {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1 + 1} :=
    ⟨fun p ↦ by
      have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := p.val)
      omega⟩
  exact LinearMap.ext fun c ↦ by simp [Subsingleton.elim c 0]

/-- **`∂² = 0` over `ℤ` gives `∂² = 0` with any coefficients.** If the integral Morse boundary
squares to zero, so does the Morse boundary with coefficients in any ring `R'`: the boundary with
coefficients in `R'` is the integral boundary with its coefficients cast into `R'`
(`TauCeti.IsAdaptedPseudoGradient.mapRange_signedMorseBoundary`). -/
theorem signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_int
    (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)
    (R' : Type*) [Ring R'] :
    hX.signedMorseBoundary 𝔬 hf R' ∘ₗ hX.signedMorseBoundary 𝔬 hf R' = 0 := by
  refine Finsupp.lhom_ext fun p a ↦ ?_
  have hc : Finsupp.single p a =
      a • Finsupp.mapRange (Int.castAddHom R') (map_zero _) (Finsupp.single p 1) := by
    simp
  rw [hc, map_smul, LinearMap.comp_apply, ← mapRange_signedMorseBoundary,
    ← mapRange_signedMorseBoundary, ← LinearMap.comp_apply, hsq]
  simp

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

variable (𝔬 hf R) in
/-- **The integral Morse chain complex.** For a Morse–Smale adapted pseudo-gradient, the graded
boundaries `signedMorseBoundaryAt` are the differentials of a chain complex of `R`-modules indexed
by `ℕ`, since the integral Morse boundary squares to zero
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary`). Its
term in degree `n` is the free `R`-module on the critical points of index `n`, and its differential
from degree `n + 1` to degree `n` sends a critical point `p` to the critical points `q` of index
`n`, each weighted by the signed count of the trajectories from `p` to `q`. -/
-- The body is exposed so that the terms of the complex compute to the free modules on the
-- critical points of each index, which the statements of `signedMorseComplex_X` and
-- `signedMorseComplex_d` need.
@[expose]
noncomputable def signedMorseComplex : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of
    (fun n ↦ ModuleCat.of R
      ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R))
    (fun n ↦ ModuleCat.ofHom (hX.signedMorseBoundaryAt 𝔬 hf R n))
    fun n ↦ by
      rw [← ModuleCat.ofHom_comp,
        (signedMorseBoundaryAt_comp_signedMorseBoundaryAt_eq_zero_iff hf).2
          (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) n,
        ModuleCat.ofHom_zero]

/-- The term of the integral Morse chain complex in degree `n` is the free `R`-module on the
critical points of index `n`. -/
@[simp]
theorem signedMorseComplex_X (n : ℕ) :
    (h.signedMorseComplex 𝔬 hf R).X n = ModuleCat.of R
      ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :=
  (rfl)

/-- The differential of the integral Morse chain complex from degree `n + 1` to degree `n` is the
graded integral Morse boundary. -/
theorem signedMorseComplex_d (n : ℕ) :
    (h.signedMorseComplex 𝔬 hf R).d (n + 1) n =
      ModuleCat.ofHom (hX.signedMorseBoundaryAt 𝔬 hf R n) := by
  simp [signedMorseComplex]

/-- The differential of the integral Morse chain complex from degree `n + 1` to degree `n`,
applied to a chain, is the graded integral Morse boundary of that chain. -/
@[simp]
theorem signedMorseComplex_d_apply (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) :
    (h.signedMorseComplex 𝔬 hf R).d (n + 1) n c = hX.signedMorseBoundaryAt 𝔬 hf R n c := by
  rw [signedMorseComplex_d]
  -- Neither `rw [ModuleCat.hom_ofHom]` nor `simp` fires here: the morphism is still typed between
  -- the terms `(signedMorseComplex _).X _`, which are the chain modules only by definition.
  exact ModuleCat.ofHom_apply _ c

/-- The integral Morse chain complex vanishes above the dimension of `M`. -/
theorem isZero_signedMorseComplex_X_of_finrank_lt {n : ℕ} (hn : finrank ℝ E < n) :
    IsZero ((h.signedMorseComplex 𝔬 hf R).X n) := by
  rw [signedMorseComplex_X, ModuleCat.isZero_iff_subsingleton]
  have : IsEmpty {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} :=
    ⟨fun p ↦ (manifoldMorseIndex_le_finrank.trans_lt hn).ne p.property⟩
  infer_instance

/-- The integral Morse homology vanishes above the dimension of `M`. -/
theorem isZero_homology_signedMorseComplex_of_finrank_lt {n : ℕ} (hn : finrank ℝ E < n) :
    IsZero ((h.signedMorseComplex 𝔬 hf R).homology n) :=
  (HomologicalComplex.ExactAt.of_isZero
    (h.isZero_signedMorseComplex_X_of_finrank_lt hn)).isZero_homology

/-- The differential of the integral Morse chain complex from degree `n + 1` to degree `n`
vanishes when the graded boundary from degree `n + 1` to degree `n` does. -/
theorem signedMorseComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero (n : ℕ)
    (h0 : hX.signedMorseBoundaryAt 𝔬 hf R n = 0) :
    (h.signedMorseComplex 𝔬 hf R).d (n + 1) n = 0 := by
  rw [signedMorseComplex_d, h0, ModuleCat.ofHom_zero]
  -- Both sides are the zero morphism; they differ only in how the terms are written.
  rfl

/-- If the total integral Morse boundary vanishes, every differential of the integral Morse chain
complex is zero. -/
theorem signedMorseComplex_d_eq_zero_of_signedMorseBoundary_eq_zero
    (h0 : hX.signedMorseBoundary 𝔬 hf R = 0) (i j : ℕ) :
    (h.signedMorseComplex 𝔬 hf R).d i j = 0 := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · obtain rfl : j + 1 = i := hij
    exact h.signedMorseComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero j
      (signedMorseBoundaryAt_eq_zero_of_signedMorseBoundary_eq_zero h0 j)
  · exact (h.signedMorseComplex 𝔬 hf R).shape i j hij

variable {h} in
/-- The terms of the integral Morse chain complex are free `R`-modules, on the critical points of
each index. -/
instance free_signedMorseComplex_X (n : ℕ) :
    Module.Free R ((h.signedMorseComplex 𝔬 hf R).X n) := by
  rw [signedMorseComplex_X]
  exact Module.Free.finsupp R R _

/-- **Integral Morse homology with zero boundary is free.** If the integral Morse boundary
vanishes, the Morse homology in each degree is a free `R`-module. -/
theorem free_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero
    (h0 : hX.signedMorseBoundary 𝔬 hf R = 0) (n : ℕ) :
    Module.Free R ((h.signedMorseComplex 𝔬 hf R).homology n) :=
  Module.Free.of_equiv ((h.signedMorseComplex 𝔬 hf R).XIsoHomologyOfDEqZero n
    (h.signedMorseComplex_d_eq_zero_of_signedMorseBoundary_eq_zero h0 _ _)
    (h.signedMorseComplex_d_eq_zero_of_signedMorseBoundary_eq_zero h0 _ _)).toLinearEquiv

/-- **The rank of integral Morse homology with zero boundary.** If the integral Morse boundary
vanishes, the Morse homology in degree `n` has rank the number of critical points of index
`n`. -/
theorem finrank_homology_signedMorseComplex_of_signedMorseBoundary_eq_zero
    [StrongRankCondition R] (h0 : hX.signedMorseBoundary 𝔬 hf R = 0) (n : ℕ) :
    finrank R ((h.signedMorseComplex 𝔬 hf R).homology n) =
      (criticalCount 𝓘(ℝ, E) f n).toNat := by
  have := hf.finite_criticalPoints.to_subtype
  let _ := Fintype.ofFinite
    {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}
  rw [(h.signedMorseComplex 𝔬 hf R).finrank_homology_eq_finrank_X_of_d_eq_zero n
      (h.signedMorseComplex_d_eq_zero_of_signedMorseBoundary_eq_zero h0 _ _)
      (h.signedMorseComplex_d_eq_zero_of_signedMorseBoundary_eq_zero h0 _ _),
    signedMorseComplex_X]
  -- The carrier of `ModuleCat.of R A` is `A` itself; rewriting it with `ModuleCat.coe_of` is
  -- blocked by the module instance depending on it.
  refine (finrank_finsupp_self (R := R)).trans ?_
  rw [← Nat.card_eq_fintype_card, natCard_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount]

/-- **Integral Morse homology in degree `0` with a unique minimum.** If `f` has exactly one
critical point of index `0` and the graded integral boundary into degree `0` vanishes, the integral
Morse homology in degree `0` is `R`: every chain of index `0` is a cycle and none but zero is a
boundary. -/
theorem nonempty_linearEquiv_homology_zero_signedMorseComplex
    (h0 : hX.signedMorseBoundaryAt 𝔬 hf R 0 = 0)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0})
    (hp : ∀ q : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0}, q = p) :
    Nonempty ((h.signedMorseComplex 𝔬 hf R).homology 0 ≃ₗ[R] R) :=
  haveI : Subsingleton {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0} :=
    ⟨fun q r ↦ (hp q).trans (hp r).symm⟩
  ⟨((h.signedMorseComplex 𝔬 hf R).XIsoHomologyOfDEqZero 0
    (by
      rw [ChainComplex.prev]
      exact h.signedMorseComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero 0 h0)
    ((h.signedMorseComplex 𝔬 hf R).shape _ _ (by simp))).toLinearEquiv.symm.trans
    (Finsupp.uniqueLinearEquiv R R p)⟩

/-- **The integral Morse complex modulo two is the mod-two Morse complex.** The integral Morse
chain complex with coefficients in `ZMod 2` is the mod-two Morse chain complex, whatever the
orientations of the unstable manifolds. -/
theorem signedMorseComplex_zmod_two :
    h.signedMorseComplex 𝔬 hf (ZMod 2) = h.morseComplex hf := by
  unfold signedMorseComplex morseComplex
  congr 1
  funext n
  rw [h.signedMorseBoundaryAt_eq_morseBoundaryAt]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
