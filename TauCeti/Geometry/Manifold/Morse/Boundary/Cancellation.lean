/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.ChainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex

/-!
# Cancelling a pair of critical points joined by a single trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f`, and `𝔬` orientations of the unstable manifolds. Suppose that two
critical points `p` and `q` of consecutive index, `ind p = ind q + 1`, are joined by a boundary
coefficient `u = ⟨∂ p, q⟩` that is a unit of the coefficient ring `R`. This holds for every `R`
when exactly one trajectory joins them, since then `u = ±1`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_one_or_eq_neg_one_of_ncard_eq_one`).
Then the pair can be cancelled from the integral Morse complex by Gaussian elimination: the
integral Morse complex with coefficients in `R` is homotopy equivalent to the complex `C'` on the
remaining critical points
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCancellationHomotopyEquiv`), whose term
in degree `n` is the free module on the critical points of index `n` other than `p` and `q`. When
a single trajectory joins `p` and `q`, the boundary coefficient of `C'` from `i` to `j` is the
integer

`⟨∂ i, j⟩ - ⟨∂ i, q⟩ u ⟨∂ p, j⟩`

(`IsMorseSmale.gaussianElimination_signedMorseBoundary_single_apply` in the namespace
`TauCeti.IsAdaptedPseudoGradient`): the direct coefficient corrected by the broken path
`i → q ⇝ p → j` running backwards along the cancelled trajectory. In particular the Morse homology
of `(f, X)` is the homology of `C'` in each degree (`HomotopyEquiv.toHomologyIso`).

This is the algebraic form of the chain change at a death of two critical points in a generic
one-parameter family of Morse functions: just before the death the two critical points are joined
by a single trajectory, and just after it the Morse complex is `C'`, up to an isomorphism which is
triangular for the critical values. This is proved in
`TauCeti.Geometry.Manifold.Morse.Boundary.BirthDeath`, for a change of the function on a set mapped
into a band of values containing no other critical value, and pseudo-gradients forming a
Morse–Smale pair; read in the other direction, the same complex describes a birth.

The integral Morse complex is identified with the chain complex of the graded free differential
module `(crit f →₀ R, ∂)`, graded by the Morse index
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexFinsuppIso`), and the homotopy
equivalence is that of Gaussian elimination, `LinearMap.gaussianEliminationHomotopyEquiv`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexFinsuppIso`: the integral Morse
  complex is the chain complex of the integral Morse boundary graded by the index.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCancellationComplex`: the Morse complex
  with a pair of critical points joined by a unit boundary coefficient cancelled.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCancellationHomotopyEquiv`: the
  homotopy equivalence from the integral Morse complex to it.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.isUnit_signedMorseBoundary_single_apply_of_ncard_eq_one`: a single trajectory
  gives a unit boundary coefficient.
* `IsMorseSmale.gaussianElimination_signedMorseBoundary_single_apply`: the boundary coefficients
  of the complex with the pair cancelled, for a single trajectory.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §5
  (the first cancellation theorem).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (births and deaths in generic one-parameter families).
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  Lemma 4.2 (Gaussian elimination).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {R : Type*} [Ring R]

variable (hf R) in
/-- The graded integral Morse boundary is the component of the total integral Morse boundary from
index `n + 1` to index `n`. -/
theorem signedMorseBoundaryAt_eq_finsuppComponent (n : ℕ) :
    hX.signedMorseBoundaryAt 𝔬 hf R n =
      LinearMap.finsuppComponent (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
        (hX.signedMorseBoundary 𝔬 hf R) (n + 1) n :=
  LinearMap.ext fun c ↦ Finsupp.ext fun q ↦ by
    rw [LinearMap.finsuppComponent_apply, ← mapDomain_signedMorseBoundaryAt]
    exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ q).symm

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)

variable (hf 𝔬 R) in
/-- **The integral Morse complex is the chain complex of its graded boundary.** The integral Morse
complex is the chain complex of the integral Morse boundary on all critical points, graded by the
Morse index (`LinearMap.finsuppChainComplex`). -/
noncomputable def signedMorseComplexFinsuppIso :
    h.signedMorseComplex 𝔬 hf R ≅
      LinearMap.finsuppChainComplex (hX.signedMorseBoundary 𝔬 hf R)
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
        (fun _ _ _ ↦ morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero)
        (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j hij ↦ by
    obtain rfl : j + 1 = i := hij
    rw [signedMorseComplex_d]
    exact (Category.id_comp _).trans <|
      (congrArg ModuleCat.ofHom (signedMorseBoundaryAt_eq_finsuppComponent hf R j).symm).trans
        (Category.comp_id _).symm

/-- The isomorphism of the integral Morse complex with the chain complex of its graded boundary is
the identity in each degree. -/
@[simp]
theorem signedMorseComplexFinsuppIso_hom_f (n : ℕ) :
    (h.signedMorseComplexFinsuppIso 𝔬 hf R).hom.f n = 𝟙 _ :=
  (rfl)

/-- The inverse of the isomorphism of the integral Morse complex with the chain complex of its
graded boundary is the identity in each degree. -/
@[simp]
theorem signedMorseComplexFinsuppIso_inv_f (n : ℕ) :
    (h.signedMorseComplexFinsuppIso 𝔬 hf R).inv.f n = 𝟙 _ :=
  (rfl)

variable {p q : criticalPoints 𝓘(ℝ, E) f}
  (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) (hne : p ≠ q)
  (hu : IsUnit (hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p 1) q))

include h hpq in
/-- If a single trajectory joins critical points `p` and `q` of consecutive index, the coefficient
of `q` in the integral boundary of `p` is a unit of every coefficient ring. -/
theorem isUnit_signedMorseBoundary_single_apply_of_ncard_eq_one
    (h1 : (hX.morseTrajectorySlice p q).ncard = 1) :
    IsUnit (hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p 1) q) := by
  rw [signedMorseBoundary_single_apply, one_mul]
  rcases signedMorseBoundaryCoeff_eq_one_or_eq_neg_one_of_ncard_eq_one (𝔬 := 𝔬) h hf hpq h1
    with h' | h' <;> simp [h']

variable (hf 𝔬 R) in
/-- **The Morse complex with a cancelled pair.** If distinct critical points `p` and `q` are joined
by a boundary coefficient `⟨∂ p, q⟩` that is a unit of `R` (over a nontrivial ring, this forces
`ind p = ind q + 1`), for instance because a single trajectory joins them
(`isUnit_signedMorseBoundary_single_apply_of_ncard_eq_one`), this is the chain complex of the
reduced boundary of Gaussian elimination (`LinearMap.gaussianElimination`) at `p` and `q`: its term
in degree `n` is the free module on the critical points of index `n` other than `p` and `q`. For a
single trajectory, its boundary coefficients are computed by
`gaussianElimination_signedMorseBoundary_single_apply`. -/
-- The body is exposed so that the terms of the complex compute to the free modules on the
-- remaining critical points of each index.
@[expose]
noncomputable def signedMorseCancellationComplex : ChainComplex (ModuleCat R) ℕ :=
  LinearMap.finsuppChainComplex ((hX.signedMorseBoundary 𝔬 hf R).gaussianElimination p q)
    (fun i ↦ manifoldMorseIndex 𝓘(ℝ, E) f (i : criticalPoints 𝓘(ℝ, E) f))
    (fun _ _ _ h ↦ LinearMap.eq_add_of_gaussianElimination_single_apply_ne_zero
      (fun _ _ _ ↦ morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero)
      (haveI : Nontrivial R := ⟨⟨_, 0, h⟩⟩; hu.ne_zero) h)
    (LinearMap.gaussianElimination_comp_self (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬)
      hne hu)

/-- The term of degree `n` of the Morse complex with a cancelled pair `p`, `q` is the free module
on the critical points of index `n` other than `p` and `q`. -/
@[simp]
theorem signedMorseCancellationComplex_X (n : ℕ) :
    (h.signedMorseCancellationComplex 𝔬 hf R hne hu).X n =
      ModuleCat.of R ({i : ({p, q}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)) //
        manifoldMorseIndex 𝓘(ℝ, E) f (i : criticalPoints 𝓘(ℝ, E) f) = n} →₀ R) :=
  (rfl)

/-- The differentials of the Morse complex with a cancelled pair are the components of the reduced
boundary of Gaussian elimination. -/
theorem signedMorseCancellationComplex_d (i j : ℕ) :
    (h.signedMorseCancellationComplex 𝔬 hf R hne hu).d i j =
      ModuleCat.ofHom (LinearMap.finsuppComponent
        (fun i : ({p, q}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)) ↦
          manifoldMorseIndex 𝓘(ℝ, E) f (i : criticalPoints 𝓘(ℝ, E) f))
        (fun i : ({p, q}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)) ↦
          manifoldMorseIndex 𝓘(ℝ, E) f (i : criticalPoints 𝓘(ℝ, E) f))
        ((hX.signedMorseBoundary 𝔬 hf R).gaussianElimination p q) i j) :=
  (rfl)

include h hpq in
/-- **The boundary of the Morse complex with a cancelled pair.** If a single trajectory joins
critical points `p` and `q` of consecutive index, with boundary coefficient `u = ⟨∂ p, q⟩ = ±1`,
then the reduced boundary of Gaussian elimination at `p` and `q`, the boundary of
`signedMorseCancellationComplex`, has as coefficient of `j` in the boundary of `i`, for critical
points `i` and `j` other than `p` and `q`, the integer `⟨∂ i, j⟩ - ⟨∂ i, q⟩ u ⟨∂ p, j⟩`. -/
theorem gaussianElimination_signedMorseBoundary_single_apply
    (h1 : (hX.morseTrajectorySlice p q).ncard = 1)
    (i j : ({p, q}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f))) :
    (hX.signedMorseBoundary 𝔬 hf R).gaussianElimination p q (Finsupp.single i 1) j =
      ((hX.signedMorseBoundaryCoeff 𝔬 i j -
        hX.signedMorseBoundaryCoeff 𝔬 i q * hX.signedMorseBoundaryCoeff 𝔬 p q *
          hX.signedMorseBoundaryCoeff 𝔬 p j : ℤ) : R) := by
  simp only [LinearMap.gaussianElimination_single_apply, signedMorseBoundary_single_apply, one_mul]
  have hinv : Ring.inverse (-1 : R) = -1 := by simpa using Ring.inverse_unit (-1 : Rˣ)
  rcases signedMorseBoundaryCoeff_eq_one_or_eq_neg_one_of_ncard_eq_one (𝔬 := 𝔬) h hf hpq h1
    with h' | h' <;> simp [h', hinv]

variable (hf 𝔬 R) in
/-- **Cancelling a pair of critical points.** If distinct critical points `p` and `q` of a
Morse–Smale pair are joined by a boundary coefficient `⟨∂ p, q⟩` that is a unit of `R`, for
instance because a single trajectory joins them
(`isUnit_signedMorseBoundary_single_apply_of_ncard_eq_one`), the integral Morse complex with
coefficients in `R` is homotopy equivalent to the complex `signedMorseCancellationComplex` on the
other critical points. In particular they have the same homology in each degree. The homotopy
equivalence is the projection of Gaussian elimination at `p` and `q`. -/
noncomputable def signedMorseCancellationHomotopyEquiv :
    HomotopyEquiv (h.signedMorseComplex 𝔬 hf R) (h.signedMorseCancellationComplex 𝔬 hf R hne hu) :=
  (HomotopyEquiv.ofIso (h.signedMorseComplexFinsuppIso 𝔬 hf R)).trans
    ((hX.signedMorseBoundary 𝔬 hf R).gaussianEliminationHomotopyEquiv p q
      (deg := fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
      (fun _ _ _ ↦ morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero)
      (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) hne hu)

/-- The homotopy equivalence cancelling `p` and `q` is the projection of Gaussian elimination at
`p` and `q` in each degree. -/
@[simp]
theorem signedMorseCancellationHomotopyEquiv_hom_f (n : ℕ) :
    (h.signedMorseCancellationHomotopyEquiv 𝔬 hf R hne hu).hom.f n =
      ModuleCat.ofHom (LinearMap.finsuppComponent
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
        (fun i : ({p, q}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)) ↦
          manifoldMorseIndex 𝓘(ℝ, E) f (i : criticalPoints 𝓘(ℝ, E) f))
        ((hX.signedMorseBoundary 𝔬 hf R).gaussianEliminationContraction p q
          (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) hne hu).proj
        n n) :=
  -- The isomorphism with the chain complex of the graded boundary is the identity in each degree
  -- (`signedMorseComplexFinsuppIso_hom_f`).
  (Category.id_comp _).trans <| LinearMap.gaussianEliminationHomotopyEquiv_hom_f _ p q
    (fun _ _ _ ↦ morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero)
    (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) hne hu n

/-- The homotopy inverse of the homotopy equivalence cancelling `p` and `q` is the inclusion of
Gaussian elimination at `p` and `q` in each degree. -/
@[simp]
theorem signedMorseCancellationHomotopyEquiv_inv_f (n : ℕ) :
    (h.signedMorseCancellationHomotopyEquiv 𝔬 hf R hne hu).inv.f n =
      ModuleCat.ofHom (LinearMap.finsuppComponent
        (fun i : ({p, q}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f)) ↦
          manifoldMorseIndex 𝓘(ℝ, E) f (i : criticalPoints 𝓘(ℝ, E) f))
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p)
        ((hX.signedMorseBoundary 𝔬 hf R).gaussianEliminationContraction p q
          (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) hne hu).incl
        n n) :=
  -- The isomorphism with the chain complex of the graded boundary is the identity in each degree
  -- (`signedMorseComplexFinsuppIso_inv_f`).
  (Category.comp_id _).trans <| LinearMap.gaussianEliminationHomotopyEquiv_inv_f _ p q
    (fun _ _ _ ↦ morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero)
    (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) hne hu n

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
