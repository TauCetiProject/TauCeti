/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Cancellation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Refl
import TauCeti.Geometry.Manifold.Morse.Bott.Flow
import TauCeti.LinearAlgebra.Finsupp.Unitriangular

/-!
# The chain change at a birth or a death of two critical points

In a generic one-parameter family of functions a pair of critical points of adjacent index is born
or dies at isolated parameters. This file compares the integral Morse complexes on the two sides of
such an event: the complex without the pair is the complex with the pair, cancelled by Gaussian
elimination.

**The situation.** Let `f₀` and `f₁` be functions on a compact boundaryless manifold `M`, the
function without the pair and the function with it. We assume (`TauCeti.IsLocalBirth`) that they
agree outside a closed set `K`, that both map `K` into a band `(a, b)`, that `f₀` has no critical
value in this band, and that the critical points of `f₁` with value in it are two points `r` and
`s`. So `K` is a neighbourhood in which the event takes place, at a level away from the other
critical values. The critical points of `f₀` are then those of `f₁` other than `r` and `s`, with the
same values and indices (`TauCeti.IsLocalBirth.criticalPointsEquiv`).

**The matrix of the continuation map.** Let `X₀` and `X₁` be pseudo-gradients adapted to `f₀` and
`f₁` forming a Morse–Smale pair. The continuation map along the identity of `M` counts the points
`y` of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with signs. For such a point `f₀ y ≤ f₀ p` and `f₁ q ≤ f₁ y`,
strictly unless `y = p` or `y = q`. If `y ∉ K`, then `f₀ y = f₁ y`, so `f₁ q < f₀ p` unless
`p = y = q`. If `y ∈ K`, then `a < f₀ p` and `f₁ q < b`, and for `p` and `q` other than `r` and `s`
this forces `f₁ q ≤ a < b ≤ f₀ p`. So on the surviving critical points the matrix is triangular for
the critical values (`TauCeti.IsLocalBirth.value_lt_of_signedPairCoeff_birth_ne_zero`), with
diagonal entries `±1` (`TauCeti.IsLocalBirth.signedPairCoeff_birth_eq_one_or_eq_neg_one`). A
critical point whose image involves `r` or `s` lies above the band.

**The chain change.** Suppose that the boundary coefficient `u = ⟨∂ r, s⟩` is a unit of the
coefficient ring `R`, as when a single trajectory joins `r` to `s`
(`isUnit_signedMorseBoundary_single_apply_of_ncard_eq_one` in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`). Cancelling the pair subtracts from the coefficient
from `p` to `q` the product of the coefficient from `p` to `s`, of `u⁻¹` and of `⟨∂ r, q⟩`, which
vanishes unless `p` lies above the band and `q` below it. The matrix of the continuation map
followed by the cancellation is therefore still triangular with diagonal entries `±1`, and this
composite is an isomorphism from the Morse complex of `f₀` to that of `f₁` with the pair cancelled
(`TauCeti.IsLocalBirth.signedMorseComplexIsoCancellation`). In particular the continuation map
across a birth is a chain homotopy equivalence
(`TauCeti.IsLocalBirth.homotopyEquivalences_signedContinuationHom_birth`). For a death, from `f₁` to
`f₀`, the same argument applies to the inclusion of the cancelled complex followed by the
continuation map (`TauCeti.IsLocalBirth.signedMorseCancellationComplexIso`,
`TauCeti.IsLocalBirth.homotopyEquivalences_signedContinuationHom_death`).

The isomorphism need not be diagonal: `X₀` and `X₁` may also differ by handle slides away from `K`,
where they are not assumed to agree. The existence of a Morse–Smale pair `(X₀, X₁)` for a given
local birth is not treated here.

## Main definitions

* `TauCeti.IsLocalBirth`: two functions which differ only in a closed set where a pair of critical
  points is born.
* `TauCeti.IsLocalBirth.criticalPointsEquiv`: the critical points surviving the event.
* `TauCeti.IsLocalBirth.signedMorseComplexIsoCancellation`,
  `TauCeti.IsLocalBirth.signedMorseCancellationComplexIso`: the chain changes at a birth and at a
  death.

## Main results

* `TauCeti.IsLocalBirth.value_lt_of_signedPairCoeff_birth_ne_zero`,
  `TauCeti.IsLocalBirth.value_lt_of_signedPairCoeff_death_ne_zero`: the continuation maps are
  triangular on the surviving critical points.
* `TauCeti.IsLocalBirth.homotopyEquivalences_signedContinuationHom_birth`,
  `TauCeti.IsLocalBirth.homotopyEquivalences_signedContinuationHom_death`: the continuation maps
  are chain homotopy equivalences.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173 (births and deaths of
  critical points in generic one-parameter families).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps, and the bifurcations of generic
  one-parameter families).
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §5
  (cancellation of two critical points joined by a single trajectory).
-/

public section

open CategoryTheory Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-- A map between free modules which is triangular for a real function on the finite set of
generators of its source, with units on the diagonal, is bijective. -/
private theorem bijective_of_value_lt {ι κ R : Type*} [Ring R] [Finite ι]
    (v : ι → ℝ) (J : ι ≃ κ)
    {T : (ι →₀ R) →ₗ[R] (κ →₀ R)}
    (hunit : ∀ i, IsUnit (T (Finsupp.single i 1) (J i)))
    (hlt : ∀ i j, i ≠ j → T (Finsupp.single i 1) (J j) ≠ 0 → v j < v i) : Bijective T :=
  haveI : IsTrans ι (InvImage (· > ·) v) := ⟨fun _ _ _ h h' ↦ lt_trans h' h⟩
  haveI : Std.Irrefl (InvImage (· > ·) v) := ⟨fun _ h ↦ lt_irrefl _ h⟩
  Finsupp.bijective_of_isUnit_of_lt (r := InvImage (· > ·) v) J hunit hlt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f₀ f₁ : M → ℝ} {K : Set M} {a b : ℝ} {r s : criticalPoints 𝓘(ℝ, E) f₁}

/-- **A local birth of a pair of critical points.** The functions `f₀` and `f₁` agree outside the
closed set `K` and map `K` into the band `(a, b)`. In this band `f₀` has no critical value, and `f₁`
has exactly the two critical points `r` and `s`. Read from `f₁` to `f₀`, this is the death of the
pair. -/
structure IsLocalBirth (f₀ f₁ : M → ℝ) (K : Set M) (a b : ℝ)
    (r s : criticalPoints 𝓘(ℝ, E) f₁) : Prop where
  /-- The set in which the functions differ is closed. -/
  isClosed : IsClosed K
  /-- The functions agree outside `K`. -/
  eqOn_compl : EqOn f₀ f₁ Kᶜ
  /-- The values of the first function on `K` lie in the band. -/
  mapsTo_left : MapsTo f₀ K (Ioo a b)
  /-- The values of the second function on `K` lie in the band. -/
  mapsTo_right : MapsTo f₁ K (Ioo a b)
  /-- The first function has no critical value in the band. -/
  apply_notMem_Ioo : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ p ∉ Ioo a b
  /-- The critical points of the second function with value in the band are `r` and `s`. -/
  apply_mem_Ioo_iff : ∀ q : criticalPoints 𝓘(ℝ, E) f₁, f₁ q ∈ Ioo a b ↔ q = r ∨ q = s
  /-- The two critical points `r` and `s` are distinct. -/
  ne : r ≠ s

namespace IsLocalBirth

/-! ### The critical points on either side of a birth -/

section CriticalPoints

variable (hB : IsLocalBirth f₀ f₁ K a b r s)
include hB

/-- The two functions have the same germ at every point outside `K`. -/
theorem eventuallyEq {x : M} (hx : x ∉ K) : f₀ =ᶠ[𝓝 x] f₁ :=
  hB.eqOn_compl.eventuallyEq_of_mem (hB.isClosed.isOpen_compl.mem_nhds hx)

/-- The critical points of the function before the birth lie outside `K`. -/
theorem notMem_of_mem_criticalPoints {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) : p ∉ K :=
  fun hpK ↦ hB.apply_notMem_Ioo p hp (hB.mapsTo_left hpK)

/-- A critical point of the function after the birth, other than `r` and `s`, has its value outside
the band. -/
theorem apply_notMem_Ioo_of_mem_compl {q : criticalPoints 𝓘(ℝ, E) f₁}
    (hq : q ∈ ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁))) : f₁ q ∉ Ioo a b :=
  fun h ↦ hq ((hB.apply_mem_Ioo_iff q).1 h)

/-- The value of `r` lies in the band. -/
theorem apply_left_mem_Ioo : f₁ r ∈ Ioo a b := (hB.apply_mem_Ioo_iff r).2 (.inl rfl)

/-- The value of `s` lies in the band. -/
theorem apply_right_mem_Ioo : f₁ s ∈ Ioo a b := (hB.apply_mem_Ioo_iff s).2 (.inr rfl)

/-- **The critical points on either side of a birth.** The critical points of the function before
the birth are those of the function after it other than the pair `r`, `s`. -/
noncomputable def criticalPointsEquiv :
    criticalPoints 𝓘(ℝ, E) f₀ ≃ ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁)) where
  toFun p :=
    have hp := hB.notMem_of_mem_criticalPoints p.property
    ⟨⟨p, ((hB.eventuallyEq hp).mem_criticalPoints_iff).1 p.property⟩, fun h ↦
      hB.apply_notMem_Ioo p p.property (hB.eqOn_compl hp ▸ (hB.apply_mem_Ioo_iff _).2 h)⟩
  invFun q :=
    have hq : (q : criticalPoints 𝓘(ℝ, E) f₁).val ∉ K := fun h ↦
      hB.apply_notMem_Ioo_of_mem_compl q.property (hB.mapsTo_right h)
    ⟨q.val.val, ((hB.eventuallyEq hq).mem_criticalPoints_iff).2 q.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence `criticalPointsEquiv` is the identity on the underlying points of `M`. -/
@[simp]
theorem coe_criticalPointsEquiv (p : criticalPoints 𝓘(ℝ, E) f₀) :
    ((hB.criticalPointsEquiv p : criticalPoints 𝓘(ℝ, E) f₁) : M) = p := (rfl)

/-- The inverse of `criticalPointsEquiv` is the identity on the underlying points of `M`. -/
@[simp]
theorem coe_criticalPointsEquiv_symm (q : ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁))) :
    (hB.criticalPointsEquiv.symm q : M) = (q : criticalPoints 𝓘(ℝ, E) f₁) := (rfl)

/-- The critical points surviving a birth keep their values. -/
theorem apply_criticalPointsEquiv (p : criticalPoints 𝓘(ℝ, E) f₀) :
    f₁ (hB.criticalPointsEquiv p : criticalPoints 𝓘(ℝ, E) f₁) = f₀ p :=
  (hB.eqOn_compl (hB.notMem_of_mem_criticalPoints p.property)).symm

/-- The critical points surviving a birth keep their indices. -/
theorem manifoldMorseIndex_criticalPointsEquiv (p : criticalPoints 𝓘(ℝ, E) f₀) :
    manifoldMorseIndex 𝓘(ℝ, E) f₁ (hB.criticalPointsEquiv p : criticalPoints 𝓘(ℝ, E) f₁) =
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p :=
  (manifoldMorseIndex_congr_of_eventuallyEq
    (hB.eventuallyEq (hB.notMem_of_mem_criticalPoints p.property))).symm

/-- A critical value of the function before the birth lies below or above the band. -/
private theorem apply_le_or_le (p : criticalPoints 𝓘(ℝ, E) f₀) : f₀ p ≤ a ∨ b ≤ f₀ p := by
  have := hB.apply_notMem_Ioo p p.property
  grind

/-- The equivalence `criticalPointsEquiv` between the critical points of index `n`. -/
private noncomputable def criticalPointsEquivAt (n : ℕ) :
    {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} ≃
      {q : ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁)) //
        manifoldMorseIndex 𝓘(ℝ, E) f₁ (q : criticalPoints 𝓘(ℝ, E) f₁) = n} :=
  hB.criticalPointsEquiv.subtypeEquiv fun p ↦ by rw [hB.manifoldMorseIndex_criticalPointsEquiv]

end CriticalPoints
end IsLocalBirth

/-! ### Trajectories crossing the region where two functions differ -/

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

section Crossing

/-! In this section `f` and `g` agree outside `K` and map `K` into the band `(a, b)`, and `y` lies
in the intersection of the unstable manifold of `p` for a pseudo-gradient of `f` with the stable
manifold of `q` for a pseudo-gradient of `g`. -/

variable {f g : M → ℝ} {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX : IsAdaptedPseudoGradient f X) (hY : IsAdaptedPseudoGradient g Y) {p q y : M}

/-- Either `y = p = q`, or the value drops from `p` to `q`, or, when `y` lies in `K`, the value at
`p` exceeds `a` and the value at `q` is below `b`. -/
private theorem crossing (hfg : EqOn f g Kᶜ) (hf : MapsTo f K (Ioo a b)) (hg : MapsTo g K (Ioo a b))
    (hy : y ∈ hX.flow.unstableSet p ∩ hY.flow.stableSet q) :
    (y = p ∧ y = q) ∨ g q < f p ∨ (a < f p ∧ g q < b ∧ a < b) := by
  have h₀ (h : y ≠ p) : f y < f p :=
    hX.isBottAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_of_ne
      (hX.isBottAdaptedPseudoGradient_flow ▸ hy.1) h
  have h₁ (h : y ≠ q) : g q < g y :=
    hY.isBottAdaptedPseudoGradient.lt_apply_of_mem_stableSet_of_ne
      (hY.isBottAdaptedPseudoGradient_flow ▸ hy.2) h
  have h₀' : f y ≤ f p := by
    by_cases h : y = p
    · rw [h]
    · exact (h₀ h).le
  have h₁' : g q ≤ g y := by
    by_cases h : y = q
    · rw [h]
    · exact (h₁ h).le
  by_cases hyK : y ∈ K
  · exact .inr (.inr ⟨(hf hyK).1.trans_le h₀', h₁'.trans_lt (hg hyK).2,
      (hf hyK).1.trans (hf hyK).2⟩)
  · have := hfg hyK
    by_cases hp : y = p
    · by_cases hq : y = q
      · exact .inl ⟨hp, hq⟩
      · exact .inr (.inl (by linarith [h₁ hq]))
    · exact .inr (.inl (by linarith [h₀ hp]))

variable {hX hY} {𝔬 : MorseOrientation f X} {𝔬' : MorseOrientation g Y}
  {p : criticalPoints 𝓘(ℝ, E) f} {q : criticalPoints 𝓘(ℝ, E) g}

/-- A nonzero coefficient of the pair map comes from a point of the intersection. -/
private theorem crossing_of_signedPairCoeff_ne_zero (hfg : EqOn f g Kᶜ) (hf : MapsTo f K (Ioo a b))
    (hg : MapsTo g K (Ioo a b)) (h : hX.signedPairCoeff hY 𝔬 𝔬' p q ≠ 0) :
    (p : M) = q ∨ g q < f p ∨ (a < f p ∧ g q < b ∧ a < b) := by
  have hind := IsAdaptedPseudoGradient.morseIndex_eq_of_signedPairCoeff_ne_zero h
  rw [IsAdaptedPseudoGradient.signedPairCoeff_of_morseIndex_eq hind,
    IsAdaptedPseudoGradient.signedPairCount_def] at h
  obtain ⟨y, hy, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero h
  exact (crossing hX hY hfg hf hg hy).imp_left fun h ↦ h.1.symm.trans h.2

/-- At a critical point common to both functions, with value outside the band, the pair map has
coefficient `±1`, since the unstable manifold and the stable manifold only meet there. -/
private theorem signedPairCoeff_eq_one_or_neg_one (hfg : EqOn f g Kᶜ) (hf : MapsTo f K (Ioo a b))
    (hg : MapsTo g K (Ioo a b)) (h : IsAdaptedPseudoGradient.IsMorseSmalePair hX hY)
    (hfm : IsMorse 𝓘(ℝ, E) f) (hpq : (p : M) = q)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) g q)
    (hval : f p = g q) (hp : f p ∉ Ioo a b) :
    hX.signedPairCoeff hY 𝔬 𝔬' p q = 1 ∨ hX.signedPairCoeff hY 𝔬 𝔬' p q = -1 := by
  have hmem : (p : M) ∈ hX.flow.unstableSet p ∩ hY.flow.stableSet q :=
    ⟨(hX.mem_unstableSet_inter_stableSet_self
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)).1,
      hpq ▸ (hY.mem_unstableSet_inter_stableSet_self
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property)).2⟩
  have hsing : hX.flow.unstableSet p ∩ hY.flow.stableSet q = {(p : M)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy ↦ ?_⟩
    rcases crossing hX hY hfg hf hg hy with h | h | h
    · exact h.1
    · exact absurd h (by rw [hval]; exact lt_irrefl _)
    · exact absurd ⟨h.1, hval ▸ h.2.1⟩ hp
  rw [IsAdaptedPseudoGradient.signedPairCoeff_of_morseIndex_eq hind,
    IsAdaptedPseudoGradient.signedPairCount_def, hsing, finsum_mem_singleton]
  exact IsAdaptedPseudoGradient.pairSign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart p)
    (𝔬'.coord_mfderiv_chart q) h hfm hmem

end Crossing

namespace IsLocalBirth

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁}
  (hB : IsLocalBirth f₀ f₁ K a b r s)
include hB

/-! ### The matrix of the continuation map across a birth -/

section Coeff

variable {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₀}

/-- **The continuation map across a birth is triangular on the surviving critical points**: a
nonzero coefficient between distinct surviving critical points strictly lowers the value. -/
theorem value_lt_of_signedPairCoeff_birth_ne_zero (hpq : p ≠ q)
    (h : hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p (hB.criticalPointsEquiv q) ≠ 0) : f₀ q < f₀ p := by
  have hc := crossing_of_signedPairCoeff_ne_zero hB.eqOn_compl hB.mapsTo_left hB.mapsTo_right h
  rw [hB.apply_criticalPointsEquiv, coe_criticalPointsEquiv, Subtype.coe_inj] at hc
  grind [hB.apply_le_or_le p, hB.apply_le_or_le q]

/-- **The continuation map across a death is triangular on the surviving critical points.** -/
theorem value_lt_of_signedPairCoeff_death_ne_zero (hpq : p ≠ q)
    (h : hX₁.signedPairCoeff hX₀ 𝔬₁ 𝔬₀ (hB.criticalPointsEquiv p) q ≠ 0) : f₀ q < f₀ p := by
  have hc := crossing_of_signedPairCoeff_ne_zero hB.eqOn_compl.symm hB.mapsTo_right hB.mapsTo_left h
  rw [hB.apply_criticalPointsEquiv, coe_criticalPointsEquiv, Subtype.coe_inj] at hc
  grind [hB.apply_le_or_le p, hB.apply_le_or_le q]

/-- A critical point whose image across a birth involves a critical point with value in the band
lies above the band. -/
theorem le_value_of_signedPairCoeff_birth_ne_zero {t : criticalPoints 𝓘(ℝ, E) f₁}
    (ht : f₁ t ∈ Ioo a b) (h : hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p t ≠ 0) : b ≤ f₀ p := by
  rcases crossing_of_signedPairCoeff_ne_zero hB.eqOn_compl hB.mapsTo_left hB.mapsTo_right h
    with hc | hc
  · have := hB.eqOn_compl (hB.notMem_of_mem_criticalPoints p.property)
    exact absurd (by rwa [this, hc]) (hB.apply_notMem_Ioo p p.property)
  · grind [hB.apply_le_or_le p]

/-- A critical point involved in the image across a death of a critical point with value in the band
lies below the band. -/
theorem value_le_of_signedPairCoeff_death_ne_zero {t : criticalPoints 𝓘(ℝ, E) f₁}
    (ht : f₁ t ∈ Ioo a b) (h : hX₁.signedPairCoeff hX₀ 𝔬₁ 𝔬₀ t q ≠ 0) : f₀ q ≤ a := by
  rcases crossing_of_signedPairCoeff_ne_zero hB.eqOn_compl.symm hB.mapsTo_right hB.mapsTo_left h
    with hc | hc
  · have := hB.eqOn_compl (hB.notMem_of_mem_criticalPoints q.property)
    exact absurd (by rwa [this, ← hc]) (hB.apply_notMem_Ioo q q.property)
  · grind [hB.apply_le_or_le q]

/-- **The diagonal of the continuation map across a birth**: a surviving critical point has
coefficient `±1` in its own image. -/
theorem signedPairCoeff_birth_eq_one_or_eq_neg_one
    (h : IsAdaptedPseudoGradient.IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p (hB.criticalPointsEquiv p) = 1 ∨
      hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ p (hB.criticalPointsEquiv p) = -1 :=
  signedPairCoeff_eq_one_or_neg_one hB.eqOn_compl hB.mapsTo_left hB.mapsTo_right h hf₀
    (hB.coe_criticalPointsEquiv p).symm (hB.manifoldMorseIndex_criticalPointsEquiv p).symm
    (hB.apply_criticalPointsEquiv p).symm (hB.apply_notMem_Ioo p p.property)

/-- **The diagonal of the continuation map across a death**: a surviving critical point has
coefficient `±1` in its own image. -/
theorem signedPairCoeff_death_eq_one_or_eq_neg_one
    (h : IsAdaptedPseudoGradient.IsMorseSmalePair hX₁ hX₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (p : criticalPoints 𝓘(ℝ, E) f₀) :
    hX₁.signedPairCoeff hX₀ 𝔬₁ 𝔬₀ (hB.criticalPointsEquiv p) p = 1 ∨
      hX₁.signedPairCoeff hX₀ 𝔬₁ 𝔬₀ (hB.criticalPointsEquiv p) p = -1 :=
  signedPairCoeff_eq_one_or_neg_one hB.eqOn_compl.symm hB.mapsTo_right hB.mapsTo_left h hf₁
    (hB.coe_criticalPointsEquiv p) (hB.manifoldMorseIndex_criticalPointsEquiv p)
    (hB.apply_criticalPointsEquiv p)
    (by rw [hB.apply_criticalPointsEquiv]; exact hB.apply_notMem_Ioo p p.property)

end Coeff

/-! ### The chain change -/

section ChainChange

open IsAdaptedPseudoGradient

variable {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {R : Type*} [Ring R]
  (h₁ : hX₁.IsMorseSmale)
  (hu : IsUnit (hX₁.signedMorseBoundary 𝔬₁ hf₁ R (Finsupp.single r 1) s))

/-- **The matrix of continuation across a birth followed by cancellation of the newborn pair.** The
coefficient from `i` to `j` is `Fᵢⱼ - Fᵢₛ u⁻¹ ⟨∂ r, j⟩`, for the coefficients `F` of the pair map
and `u = ⟨∂ r, s⟩`. The second term vanishes unless `i` lies above and `j` below the band. -/
private theorem birth_coeff (i j : criticalPoints 𝓘(ℝ, E) f₀) :
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).gaussianEliminationContraction r s
        (h₁.signedMorseBoundary_comp_signedMorseBoundary hf₁ 𝔬₁) hB.ne hu).proj
          (hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R (Finsupp.single i 1)) (hB.criticalPointsEquiv j) =
        (hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ i (hB.criticalPointsEquiv j) : R) ∨ f₀ j < f₀ i := by
  simp only [LinearMap.gaussianEliminationContraction_proj_apply, sub_apply,
    Finsupp.subtypeDomain_apply, smul_apply, smul_eq_mul, signedPairMap_single_apply,
    signedMorseBoundary_single_apply, one_mul]
  by_cases hs : hX₀.signedPairCoeff hX₁ 𝔬₀ 𝔬₁ i s = 0
  · simp [hs]
  by_cases hr : hX₁.signedMorseBoundaryCoeff 𝔬₁ r (hB.criticalPointsEquiv j) = 0
  · simp [hr]
  have hi := hB.le_value_of_signedPairCoeff_birth_ne_zero hB.apply_right_mem_Ioo hs
  have hj := value_lt_of_signedMorseBoundaryCoeff_ne_zero hr
  rw [hB.apply_criticalPointsEquiv] at hj
  exact .inr (hj.trans (hB.apply_left_mem_Ioo.2.trans_le hi))

/-- **The matrix of continuation across a death from the chains corrected by cancellation.** The
coefficient from `i` to `j` is `Gᵢⱼ - ⟨∂ i, s⟩ u⁻¹ Gᵣⱼ`, for the coefficients `G` of the pair map
and `u = ⟨∂ r, s⟩`. The second term vanishes unless `i` lies above and `j` below the band. -/
private theorem death_coeff (i j : criticalPoints 𝓘(ℝ, E) f₀) :
    hX₁.signedPairMap hX₀ 𝔬₁ 𝔬₀ hf₀ R
        (((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).gaussianEliminationContraction r s
          (h₁.signedMorseBoundary_comp_signedMorseBoundary hf₁ 𝔬₁) hB.ne hu).incl
            (Finsupp.single (hB.criticalPointsEquiv i) 1)) j =
        (hX₁.signedPairCoeff hX₀ 𝔬₁ 𝔬₀ (hB.criticalPointsEquiv i) j : R) ∨ f₀ j < f₀ i := by
  simp only [LinearMap.gaussianEliminationContraction_incl_apply, Finsupp.mapDomain_single, map_sub,
    map_smul, sub_apply, smul_apply, smul_eq_mul, signedPairMap_single_apply,
    signedMorseBoundary_single_apply, one_mul]
  by_cases hs : hX₁.signedMorseBoundaryCoeff 𝔬₁ (hB.criticalPointsEquiv i) s = 0
  · simp [hs]
  by_cases hr : hX₁.signedPairCoeff hX₀ 𝔬₁ 𝔬₀ r j = 0
  · simp [hr]
  have hi := value_lt_of_signedMorseBoundaryCoeff_ne_zero hs
  have hj := hB.value_le_of_signedPairCoeff_death_ne_zero hB.apply_left_mem_Ioo hr
  rw [hB.apply_criticalPointsEquiv] at hi
  exact .inr (hj.trans_lt (hB.apply_right_mem_Ioo.1.trans hi))

/-- **Across a birth, continuation followed by cancellation of the newborn pair is bijective** in
each degree: its matrix is triangular for the critical values, with diagonal entries `±1`. -/
private theorem bijective_birth (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (h : IsMorseSmalePair hX₀ hX₁) (n : ℕ) :
    Bijective (LinearMap.finsuppComponent
        (fun p : criticalPoints 𝓘(ℝ, E) f₁ ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ p)
        (fun i : ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁)) ↦
          manifoldMorseIndex 𝓘(ℝ, E) f₁ (i : criticalPoints 𝓘(ℝ, E) f₁))
        ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).gaussianEliminationContraction r s
          (h₁.signedMorseBoundary_comp_signedMorseBoundary hf₁ 𝔬₁) hB.ne hu).proj n n ∘ₗ
      hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₁ R n) := by
  have := hf₀.finite_criticalPoints.to_subtype
  refine bijective_of_value_lt (fun p ↦ f₀ p.val) (hB.criticalPointsEquivAt n) (fun i ↦ ?_)
    fun i j hij hne ↦ ?_
  · rw [LinearMap.comp_apply, LinearMap.finsuppComponent_apply, mapDomain_signedContinuationMapAt,
      Finsupp.mapDomain_single, signedContinuationMap_refl]
    rw [show (hB.criticalPointsEquivAt n i).val = hB.criticalPointsEquiv i.val from rfl,
      (hB.birth_coeff h₁ hu i.val i.val).resolve_right (lt_irrefl _)]
    rcases hB.signedPairCoeff_birth_eq_one_or_eq_neg_one (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) h hf₀ i.val
      with h' | h' <;> simp [h']
  · rw [LinearMap.comp_apply, LinearMap.finsuppComponent_apply, mapDomain_signedContinuationMapAt,
      Finsupp.mapDomain_single, signedContinuationMap_refl,
      show (hB.criticalPointsEquivAt n j).val = hB.criticalPointsEquiv j.val from rfl] at hne
    rcases hB.birth_coeff (𝔬₀ := 𝔬₀) h₁ hu i.val j.val with h' | h'
    · rw [h'] at hne
      exact hB.value_lt_of_signedPairCoeff_birth_ne_zero (Subtype.coe_injective.ne hij)
        fun h0 ↦ hne (by rw [h0, Int.cast_zero])
    · exact h'

/-- The matrix of graded continuation across a death from the chains corrected by cancellation is
that of the total maps. -/
private theorem comp_incl_apply {n : ℕ}
    (i j : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n}) :
    (hX₁.signedContinuationMapAt hX₀ 𝔬₁ 𝔬₀ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₀ R n ∘ₗ
      LinearMap.finsuppComponent
        (fun i : ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁)) ↦
          manifoldMorseIndex 𝓘(ℝ, E) f₁ (i : criticalPoints 𝓘(ℝ, E) f₁))
        (fun p : criticalPoints 𝓘(ℝ, E) f₁ ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ p)
        ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).gaussianEliminationContraction r s
          (h₁.signedMorseBoundary_comp_signedMorseBoundary hf₁ 𝔬₁) hB.ne hu).incl n n)
        (Finsupp.single (hB.criticalPointsEquivAt n i) 1) j =
      hX₁.signedPairMap hX₀ 𝔬₁ 𝔬₀ hf₀ R
        (((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).gaussianEliminationContraction r s
          (h₁.signedMorseBoundary_comp_signedMorseBoundary hf₁ 𝔬₁) hB.ne hu).incl
            (Finsupp.single (hB.criticalPointsEquiv i.val) 1)) j := by
  rw [LinearMap.comp_apply, ← Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ j,
    mapDomain_signedContinuationMapAt, signedContinuationMap_refl,
    LinearMap.mapDomain_finsuppComponent _ fun i j a hi h ↦
      (LinearMap.deg_eq_of_gaussianEliminationContraction_incl_single_apply_ne_zero
        (deg := fun p : criticalPoints 𝓘(ℝ, E) f₁ ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ p)
        (fun _ _ _ ↦ morseIndex_eq_add_one_of_signedMorseBoundary_single_apply_ne_zero)
        _ hB.ne hu h).trans hi,
    Finsupp.mapDomain_single]
  rfl

/-- **Across a death, continuation of the chains corrected by cancellation of the dying pair is
bijective** in each degree: its matrix is triangular for the critical values, with diagonal entries
`±1`. -/
private theorem bijective_death (h : IsMorseSmalePair hX₁ hX₀) (n : ℕ) :
    Bijective (hX₁.signedContinuationMapAt hX₀ 𝔬₁ 𝔬₀ (Diffeomorph.refl 𝓘(ℝ, E) M ∞) hf₀ R n ∘ₗ
      LinearMap.finsuppComponent
        (fun i : ({r, s}ᶜ : Set (criticalPoints 𝓘(ℝ, E) f₁)) ↦
          manifoldMorseIndex 𝓘(ℝ, E) f₁ (i : criticalPoints 𝓘(ℝ, E) f₁))
        (fun p : criticalPoints 𝓘(ℝ, E) f₁ ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ p)
        ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).gaussianEliminationContraction r s
          (h₁.signedMorseBoundary_comp_signedMorseBoundary hf₁ 𝔬₁) hB.ne hu).incl n n) := by
  have := hf₁.finite_criticalPoints.to_subtype
  refine bijective_of_value_lt (fun q ↦ f₁ q.val.val) (hB.criticalPointsEquivAt n).symm (fun k ↦ ?_)
    fun k l hkl hne ↦ ?_
  · obtain ⟨i, rfl⟩ := (hB.criticalPointsEquivAt n).surjective k
    rw [Equiv.symm_apply_apply, hB.comp_incl_apply h₁ hu]
    rw [(hB.death_coeff h₁ hu i.val i.val).resolve_right (lt_irrefl _)]
    rcases hB.signedPairCoeff_death_eq_one_or_eq_neg_one (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) h hf₁ i.val
      with h' | h' <;> simp [h']
  · obtain ⟨i, rfl⟩ := (hB.criticalPointsEquivAt n).surjective k
    obtain ⟨j, rfl⟩ := (hB.criticalPointsEquivAt n).surjective l
    rw [Equiv.symm_apply_apply, hB.comp_incl_apply h₁ hu] at hne
    change f₁ (hB.criticalPointsEquiv j.val).val < f₁ (hB.criticalPointsEquiv i.val).val
    rw [hB.apply_criticalPointsEquiv, hB.apply_criticalPointsEquiv]
    rcases hB.death_coeff (𝔬₀ := 𝔬₀) (hf₀ := hf₀) h₁ hu i.val j.val with h' | h'
    · rw [h'] at hne
      exact hB.value_lt_of_signedPairCoeff_death_ne_zero
        (fun h ↦ hkl (congrArg _ (Subtype.ext h))) fun h0 ↦ hne (by rw [h0, Int.cast_zero])
    · exact h'

variable (h₀ : hX₀.IsMorseSmale)

private theorem isIso_signedContinuationHom_comp_signedMorseCancellation
    (h : IsMorseSmalePair hX₀ hX₁) :
    IsIso (signedContinuationHom h₀ h₁
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf₀)
          (hf₁ := hf₁) (R := R) h₀ h₁) ≫
      (h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).hom) := by
  have (n : ℕ) : IsIso ((signedContinuationHom h₀ h₁
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf₀)
          (hf₁ := hf₁) (R := R) h₀ h₁) ≫
      (h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).hom).f n) := by
    rw [HomologicalComplex.comp_f, signedContinuationHom_f,
      IsMorseSmale.signedMorseCancellationHomotopyEquiv_hom_f]
    exact (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom _)).2
      (hB.bijective_birth h₁ hu hf₀ h n)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem isIso_signedMorseCancellation_inv_comp_signedContinuationHom
    (h : IsMorseSmalePair hX₁ hX₀) :
    IsIso ((h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).inv ≫
      signedContinuationHom h₁ h₀
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₁) (𝔬₁ := 𝔬₀) (hf₀ := hf₁)
          (hf₁ := hf₀) (R := R) h₁ h₀)) := by
  have (n : ℕ) : IsIso (((h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).inv ≫
      signedContinuationHom h₁ h₀
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₁) (𝔬₁ := 𝔬₀) (hf₀ := hf₁)
          (hf₁ := hf₀) (R := R) h₁ h₀)).f n) := by
    rw [HomologicalComplex.comp_f, signedContinuationHom_f,
      IsMorseSmale.signedMorseCancellationHomotopyEquiv_inv_f]
    exact (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom _)).2
      (hB.bijective_death h₁ hu h n)
  exact HomologicalComplex.Hom.isIso_of_components _

variable (hf₀ hf₁ 𝔬₀ 𝔬₁) in
/-- **The chain change at a birth.** Let the pair `r`, `s` be born between `f₀` and `f₁`, with a
boundary coefficient `⟨∂ r, s⟩` that is a unit of `R`, and let `(X₀, X₁)` be a Morse–Smale pair of
Morse–Smale pseudo-gradients. The continuation morphism along the identity of `M`, followed by the
cancellation of `r` and `s`, is an isomorphism from the integral Morse complex of `(f₀, X₀)` to that
of `(f₁, X₁)` with the pair `r`, `s` cancelled. -/
noncomputable def signedMorseComplexIsoCancellation (h : IsMorseSmalePair hX₀ hX₁) :
    h₀.signedMorseComplex 𝔬₀ hf₀ R ≅ h₁.signedMorseCancellationComplex 𝔬₁ hf₁ R hB.ne hu :=
  haveI := hB.isIso_signedContinuationHom_comp_signedMorseCancellation (𝔬₀ := 𝔬₀) (hf₀ := hf₀) h₁ hu
    h₀ h
  asIso (signedContinuationHom h₀ h₁
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf₀)
          (hf₁ := hf₁) (R := R) h₀ h₁) ≫
      (h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).hom)

/-- The isomorphism at a birth is the continuation morphism followed by the cancellation. -/
@[simp]
theorem signedMorseComplexIsoCancellation_hom (h : IsMorseSmalePair hX₀ hX₁) :
    (hB.signedMorseComplexIsoCancellation 𝔬₀ 𝔬₁ hf₀ hf₁ h₁ hu h₀ h).hom =
      signedContinuationHom h₀ h₁
        (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf₀)
          (hf₁ := hf₁) (R := R) h₀ h₁) ≫
      (h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).hom :=
  (rfl)

variable (hf₀ hf₁ 𝔬₀ 𝔬₁) in
/-- **The chain change at a death.** Let the pair `r`, `s` die between `f₁` and `f₀`, with a
boundary coefficient `⟨∂ r, s⟩` that is a unit of `R`, and let `(X₁, X₀)` be a Morse–Smale pair of
Morse–Smale pseudo-gradients. The inclusion of the integral Morse complex of `(f₁, X₁)` with the
pair `r`, `s` cancelled into the whole complex, followed by the continuation morphism along the
identity of `M`, is an isomorphism onto the integral Morse complex of `(f₀, X₀)`. -/
noncomputable def signedMorseCancellationComplexIso (h : IsMorseSmalePair hX₁ hX₀) :
    h₁.signedMorseCancellationComplex 𝔬₁ hf₁ R hB.ne hu ≅ h₀.signedMorseComplex 𝔬₀ hf₀ R :=
  haveI := hB.isIso_signedMorseCancellation_inv_comp_signedContinuationHom (𝔬₀ := 𝔬₀)
    (hf₀ := hf₀) h₁ hu h₀ h
  asIso ((h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).inv ≫
    signedContinuationHom h₁ h₀
      (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₁) (𝔬₁ := 𝔬₀) (hf₀ := hf₁)
        (hf₁ := hf₀) (R := R) h₁ h₀))

/-- The isomorphism at a death is the inclusion followed by the continuation morphism. -/
@[simp]
theorem signedMorseCancellationComplexIso_hom (h : IsMorseSmalePair hX₁ hX₀) :
    (hB.signedMorseCancellationComplexIso 𝔬₀ 𝔬₁ hf₀ hf₁ h₁ hu h₀ h).hom =
      (h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).inv ≫
        signedContinuationHom h₁ h₀
          (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₁) (𝔬₁ := 𝔬₀)
            (hf₀ := hf₁) (hf₁ := hf₀) (R := R) h₁ h₀) :=
  (rfl)

include hu in
/-- **The continuation morphism across a birth is a chain homotopy equivalence**, when the newborn
pair has a boundary coefficient `⟨∂ r, s⟩` that is a unit of `R`. So it induces isomorphisms on
Morse homology with coefficients in `R`. -/
theorem homotopyEquivalences_signedContinuationHom_birth (h : IsMorseSmalePair hX₀ hX₁) :
    HomologicalComplex.homotopyEquivalences _ _ (signedContinuationHom h₀ h₁
      (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (hf₀ := hf₀)
        (hf₁ := hf₁) (R := R) h₀ h₁)) :=
  MorphismProperty.of_postcomp _ _
    (h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).hom
    (HomotopyEquiv.homotopyEquivalences_hom _)
    (.of_isIso (hB.signedMorseComplexIsoCancellation 𝔬₀ 𝔬₁ hf₀ hf₁ h₁ hu h₀ h).hom)

include hu in
/-- **The continuation morphism across a death is a chain homotopy equivalence**, when the dying
pair has a boundary coefficient `⟨∂ r, s⟩` that is a unit of `R`. So it induces isomorphisms on
Morse homology with coefficients in `R`. -/
theorem homotopyEquivalences_signedContinuationHom_death (h : IsMorseSmalePair hX₁ hX₀) :
    HomologicalComplex.homotopyEquivalences _ _ (signedContinuationHom h₁ h₀
      (h.signedMorseBoundary_comp_signedContinuationMap_refl (𝔬₀ := 𝔬₁) (𝔬₁ := 𝔬₀) (hf₀ := hf₁)
        (hf₁ := hf₀) (R := R) h₁ h₀)) :=
  MorphismProperty.of_precomp _
    (h₁.signedMorseCancellationHomotopyEquiv 𝔬₁ hf₁ R hB.ne hu).inv _
    (HomotopyEquiv.homotopyEquivalences_inv _)
    (.of_isIso (hB.signedMorseCancellationComplexIso 𝔬₀ 𝔬₁ hf₀ hf₁ h₁ hu h₀ h).hom)

end ChainChange

end IsLocalBirth
end TauCeti
