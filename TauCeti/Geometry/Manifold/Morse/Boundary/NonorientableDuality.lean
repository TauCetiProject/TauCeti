/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.Offset
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationSystem
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import TauCeti.Algebra.Ring.Parity

/-!
# Poincaré duality for Morse homology with coefficients in the orientation system

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, not assumed
orientable, `X` a Morse–Smale pseudo-gradient adapted to `f` and `𝔬` orientations of its unstable
manifolds. Choose orientations `o'` of the unstable manifolds of `-X`, giving orientation data
`𝔬.neg hf o'` for `-f`, and let `o(TM)` be the orientation local system of `M` with coefficients
in a ring `R` (`TauCeti.VectorBundleOrientationCover.signLocalSystem`). The component from `q` to
`p` of the Morse boundary of `-f` with coefficients in `o(TM)` is, read at the orientations given
by `𝔬` and `o'`, the coefficient of `q` in the integral Morse boundary of `p` for `f` times
`(-1) ^ ind_f p` (`IsMorseSmale.signLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg` in the
namespace `TauCeti.IsAdaptedPseudoGradient`).
This file turns that identity of boundary maps into an identification of (co)homology, the
Morse-theoretic form of Poincaré duality on a manifold that need not be orientable.

As in the oriented case, the integral Morse cochain complex of `f` and every statement below
are built under the hypothesis `hsq` that the integral Morse boundary of `f` squares to zero.

* **Fibres at the critical points.** Evaluation at the orientation of `T_p M` given by
  `𝔬.orientation p` followed by `o' p` identifies the fibre of `o(TM)` at each critical point `p`
  with `R` (`TauCeti.IsAdaptedPseudoGradient.criticalSignFiberEquiv`). Read through these
  identifications, the Morse boundary of `-f` with coefficients in `o(TM)` is the signed
  transpose of the integral Morse boundary of `f`
  (`IsMorseSmale.criticalSignFiberEquiv_twistedMorseBoundary_neg_apply`).
* **`∂² = 0` for `-f`.** Hence the Morse boundary of `-f` with coefficients in `o(TM)` squares to
  zero whenever the integral Morse boundary of `f` does
  (`IsMorseSmale.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int`), and the
  Morse complex of `-f` with coefficients in `o(TM)`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`) is defined.
* **Cochains of `f` are twisted chains of `-f`.** Reading an additive map `a` from the integral
  chains of `f` of index `i` to `R` as the chain of `-f` with coefficients in `o(TM)` whose value
  at `q` corresponds to `a q * (-1) ^ ((i + 1).choose 2)`
  (`TauCeti.IsAdaptedPseudoGradient.signedCochainToSignLocalSystemChain`) carries the Morse
  coboundary `a ↦ a ∘ ∂` of `f` to the Morse boundary of `-f`
  (`IsMorseSmale.twistedMorseBoundary_neg_signedCochainToSignLocalSystemChain`), and is an
  isomorphism onto the chains supported on the critical points of index `n - i` for `-f`.
* **Poincaré duality.** Hence the Morse cohomology of `f` with coefficients in `R`, the cohomology
  of `Hom_ℤ(CM_*(f; ℤ), R)`, is isomorphic in degree `i` to the Morse homology of `-f` with
  coefficients in `o(TM)` in degree `k`, for `i + k = n`
  (`IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology`). The Morse complex with
  local coefficients is written in the cohomological grading `C^{-k} = C_k`, so the homology of
  degree `k` is its cohomology in degree `-k`; the homological algebra is
  `CochainComplex.homologyIsoOfOffset`. The coefficient ring is taken in the universe of `M` and
  its model space, where both complexes are complexes of `R`-modules in one category. The oriented
  form, with untwisted coefficients and orientation data compatible with an orientation of `M`, is
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyEquivNegHomology`. On a
  nonorientable manifold the twist cannot be dropped: on `ℝℙ²` the twisted top homology is `R`
  (`nonempty_linearEquiv_homology_neg_two_twistedMorseComplex_neg_projectiveMomentFunction_real`
  in `TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane`), while the untwisted top
  homology vanishes over `ℤ`.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `criticalSignFiberEquiv`: the fibre of `o(TM)` at a critical point read as `R`.
* `IsMorseSmale.criticalSignFiberEquiv_twistedMorseBoundary_neg_apply`: the Morse boundary of `-f`
  with coefficients in `o(TM)` is the signed transpose of the integral Morse boundary of `f`.
* `IsMorseSmale.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int`: it squares
  to zero whenever the integral Morse boundary of `f` does.
* `signedCochainToSignLocalSystemChain`: an integral cochain of `f` read as a chain of `-f` with
  coefficients in `o(TM)`.
* `IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology`: the Morse cohomology of `f`
  in degree `i` is the Morse homology of `-f` with coefficients in `o(TM)` in degree `k`, for
  `i + k = n`; `IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology_homologyπ`
  computes it on the class of a cocycle.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` is the dual complex,
  and Poincaré duality).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (Poincaré duality with
  coefficients in the orientation system).
-/

public section

open CategoryTheory Limits Module
open scoped ContDiff Manifold

universe uE uM

namespace TauCeti

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
  (o' : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) (-f) p)))

/-! ### The fibres of the orientation system at the critical points -/

section Fiber

variable {R : Type*} [Ring R]

variable (hX) in
/-- **The fibre of the orientation system at a critical point, read as `R`.** At a critical point
`p` of `-f`, evaluation at the orientation of `T_p M` given by `𝔬.orientation p`, an orientation of
the unstable manifold of `X`, followed by `o' p`, one of the unstable manifold of `-X`
(`TauCeti.IsAdaptedPseudoGradient.criticalOrientation`), identifies the fibre of the orientation
local system `o(TM)` with coefficients in `R` with `R`. -/
noncomputable def criticalSignFiberEquiv (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
      (Fintype.card_fin (finrank ℝ E))).obj (FundamentalGroupoid.mk (p : M)) ≃ₗ[R] R :=
  VectorBundleOrientationCover.signLocalSystemFiberEquiv (Fintype.card_fin _)
    (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)
      (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))

variable (hX) in
/-- `criticalSignFiberEquiv` is evaluation at the orientation `criticalOrientation` given by
`𝔬.orientation p` followed by `o' p`. -/
theorem criticalSignFiberEquiv_def (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    hX.criticalSignFiberEquiv (R := R) 𝔬 hf o' p =
      VectorBundleOrientationCover.signLocalSystemFiberEquiv (Fintype.card_fin _)
        (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
          (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
            (Set.equivOfEq criticalPoints_neg p).property)
          (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p)) :=
  (rfl)

/-- **The Morse boundary of `-f` with coefficients in the orientation system is the signed
transpose.** Reading the fibres of `o(TM)` at the critical points as `R`
(`criticalSignFiberEquiv`), the `p`-component of the Morse boundary of `-f` of a chain `c`, for the
orientation data `𝔬.neg hf o'` and with coefficients in `o(TM)`, is the sum over the critical
points `q` of the values `c q` weighted by `(-1) ^ ind_f p` times the coefficient of `q` in the
integral Morse boundary of `p` for `f`. -/
theorem IsMorseSmale.criticalSignFiberEquiv_twistedMorseBoundary_neg_apply
    (hMS : hX.IsMorseSmale)
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) →
      (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
        (Fintype.card_fin (finrank ℝ E))).obj (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    hX.criticalSignFiberEquiv 𝔬 hf o' p
        ((hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
          (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
            (Fintype.card_fin _)) hf.neg c p) =
      ∑ᶠ q, ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
          hX.signedMorseBoundaryCoeff 𝔬 (Set.equivOfEq criticalPoints_neg p)
            (Set.equivOfEq criticalPoints_neg q) : ℤ) •
        hX.criticalSignFiberEquiv 𝔬 hf o' q (c q) := by
  have := hf.neg.finite_criticalPoints.to_subtype
  rw [twistedMorseBoundary_apply]
  exact (map_finsum _ (Set.toFinite _)).trans (finsum_congr fun q ↦
    hMS.signLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg 𝔬 hf o' q p (c q))

/-- **`∂² = 0` over `ℤ` for `f` gives `∂² = 0` for `-f` with coefficients in the orientation
system.** If the integral Morse boundary of `f` squares to zero, so does the Morse boundary of `-f`,
for the orientation data `𝔬.neg hf o'`, with coefficients in the orientation local system `o(TM)`
over any ring `R`. No orientation of `M` is assumed. -/
theorem IsMorseSmale.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int
    (hMS : hX.IsMorseSmale)
    (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0) :
    (hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))) hf.neg ∘ₗ
      (hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))) hf.neg = 0 := by
  have := hf.finite_criticalPoints.to_subtype
  have := hf.neg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) (-f))
  refine LinearMap.ext fun c ↦ funext fun r ↦ (hX.criticalSignFiberEquiv 𝔬 hf o' r).injective ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, map_zero,
    hMS.criticalSignFiberEquiv_twistedMorseBoundary_neg_apply, finsum_eq_sum_of_fintype]
  simp_rw [hMS.criticalSignFiberEquiv_twistedMorseBoundary_neg_apply 𝔬 hf o',
    finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [← Finset.sum_smul]
  refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
  -- The sum of the products of the signed coefficients is minus the coefficient of `q` in `∂ ∂ r`.
  have hsum := finsum_signedMorseBoundaryCoeff_mul_eq_zero hf hsq
    (Set.equivOfEq criticalPoints_neg r) (Set.equivOfEq criticalPoints_neg q)
  rw [finsum_eq_sum_of_fintype, ← neg_eq_zero, ← Finset.sum_neg_distrib] at hsum
  refine Eq.trans ?_ hsum
  refine Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun p ↦ ?_
  by_cases hrp : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f p + 1
  · simp only [Set.equivOfEq_apply, hrp, pow_succ]
    rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f p) with h | h <;> rw [h] <;> ring
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (p := Set.equivOfEq _ r)
      (q := Set.equivOfEq _ p) (by simpa using hrp)]
    simp

end Fiber

/-! ### Cochains of `f` as chains of `-f` with coefficients in the orientation system -/

section Cochain

variable {R : Type*} [Ring R]

variable (hX) in
/-- **An integral cochain of `f` read as a chain of `-f` with coefficients in the orientation
system.** The value at a critical point `q` of the chain associated with an additive map `a` from
the integral chains of `f` of index `i` to `R` is the element of the fibre of `o(TM)` at `q`
corresponding to `a q * (-1) ^ ((i + 1).choose 2)` under `criticalSignFiberEquiv` when `q` has index
`i` for `f`, and `0` otherwise. It carries the Morse coboundary of `f` to the Morse boundary of
`-f` (`IsMorseSmale.twistedMorseBoundary_neg_signedCochainToSignLocalSystemChain`). -/
noncomputable def signedCochainToSignLocalSystemChain (i : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      ((q : criticalPoints 𝓘(ℝ, E) (-f)) →
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))).obj (FundamentalGroupoid.mk (q : M))) where
  toFun a q :=
    if hq : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) = i then
      (hX.criticalSignFiberEquiv 𝔬 hf o' q).symm
        (a (Finsupp.single ⟨Set.equivOfEq criticalPoints_neg q, hq⟩ 1) *
          (((-1 : ℤ) ^ (i + 1).choose 2 : ℤ) : R))
    else 0
  map_add' a b := by
    ext q
    simp only [Pi.add_apply]
    split_ifs <;> simp [add_mul]
  map_smul' r a := by
    ext q
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← smul_eq_mul, map_smul]
    · rw [smul_zero]

/-- Under `criticalSignFiberEquiv`, the value at `q` of the chain of `-f` associated with a
cochain `a` of `f` of index `i` is `a q * (-1) ^ ((i + 1).choose 2)` if `q` has index `i` for
`f`, and `0` otherwise. -/
@[simp]
theorem criticalSignFiberEquiv_signedCochainToSignLocalSystemChain_apply {i : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (q : criticalPoints 𝓘(ℝ, E) (-f)) :
    hX.criticalSignFiberEquiv 𝔬 hf o' q (hX.signedCochainToSignLocalSystemChain 𝔬 hf o' i a q) =
      if hq : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) = i then
        a (Finsupp.single ⟨Set.equivOfEq criticalPoints_neg q, hq⟩ 1) *
          (((-1 : ℤ) ^ (i + 1).choose 2 : ℤ) : R)
      else 0 := by
  rw [signedCochainToSignLocalSystemChain, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp

/-- **The coboundary of `f` is the boundary of `-f` with coefficients in the orientation
system.** Reading integral cochains of `f` as chains of `-f` with coefficients in `o(TM)`
(`signedCochainToSignLocalSystemChain`) carries the Morse coboundary `a ↦ a ∘ ∂` of `f` from index
`i` to index `i + 1` to the Morse boundary of `-f`, for the orientation data `𝔬.neg hf o'`. Both
count the trajectories of `X` between critical points of index `i + 1` and `i` for `f` with their
signs: the sign `(-1) ^ ind_f p` of the transposition is absorbed by the change of the sign
`(-1) ^ ((i + 1).choose 2)` from `i` to `i + 1`. -/
theorem IsMorseSmale.twistedMorseBoundary_neg_signedCochainToSignLocalSystemChain
    (hMS : hX.IsMorseSmale) (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    (hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))) hf.neg
        (hX.signedCochainToSignLocalSystemChain 𝔬 hf o' i a) =
      hX.signedCochainToSignLocalSystemChain 𝔬 hf o' (i + 1)
        (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i) := by
  have := hf.finite_criticalPoints.to_subtype
  have := hf.neg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) (-f))
  funext p
  refine (hX.criticalSignFiberEquiv 𝔬 hf o' p).injective ?_
  rw [hMS.criticalSignFiberEquiv_twistedMorseBoundary_neg_apply, finsum_eq_sum_of_fintype,
    criticalSignFiberEquiv_signedCochainToSignLocalSystemChain_apply]
  simp_rw [criticalSignFiberEquiv_signedCochainToSignLocalSystemChain_apply 𝔬 hf o']
  -- Reindex by the critical points of `f`, and keep only those of index `i`.
  rw [Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _
      (fun q : criticalPoints 𝓘(ℝ, E) f ↦ ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
          hX.signedMorseBoundaryCoeff 𝔬 (Set.equivOfEq criticalPoints_neg p) q : ℤ) •
        if hq : manifoldMorseIndex 𝓘(ℝ, E) f q = i then
          a (Finsupp.single ⟨q, hq⟩ 1) * (((-1 : ℤ) ^ (i + 1).choose 2 : ℤ) : R)
        else 0) fun _ ↦ rfl,
    ← Fintype.sum_subtype_add_sum_subtype
      (fun q : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f q = i),
    Finset.sum_eq_zero fun (q : {q : criticalPoints 𝓘(ℝ, E) f //
      ¬manifoldMorseIndex 𝓘(ℝ, E) f q = i}) _ ↦ by rw [dite_eq_right q.property, smul_zero],
    add_zero]
  split_ifs with hp
  · -- The value of `a` on the boundary of `p` is the sum of its values at the critical points `q`
    -- of index `i` weighted by the boundary coefficients from `p` to `q`.
    rw [LinearMap.comp_apply, apply_signedMorseBoundaryAt_single, finsum_eq_sum_of_fintype,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hp' : manifoldMorseIndex 𝓘(ℝ, E) f (p : M) = i + 1 := hp
    -- Integers commute with the values of `a`, so both sides are such a value times an integer.
    have key (z w : ℤ) (x : R) : z • (x * (w : R)) = x * ((z * w : ℤ) : R) := by
      rw [zsmul_eq_mul, ← mul_assoc, (Int.cast_commute z x).eq, mul_assoc, ← Int.cast_mul]
    rw [dite_eq_left q.property, key, mul_assoc (a (Finsupp.single q 1)), ← Int.cast_mul]
    refine congrArg (_ * ·) (congrArg Int.cast ?_)
    -- What remains is an identity of integers.
    rw [hp', Nat.choose_succ_succ' (i + 1), Nat.choose_one_right, pow_add]
    ring
  · -- No critical point of index `i` is joined to `p`, whose index is not `i + 1`.
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by rw [q.property]; exact hp),
      mul_zero, zero_smul]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A critical point of `-f` has index `i` for `f` exactly when it has index `-j` for `-f`, where
`i + (-n) = j`: the two indices add up to `n`. -/
private theorem manifoldMorseIndex_eq_iff_neg_eq (hf : IsMorse 𝓘(ℝ, E) f) {i : ℕ} {j : ℤ}
    (hij : i + -(finrank ℝ E : ℤ) = j) (q : criticalPoints 𝓘(ℝ, E) (-f)) :
    manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) = i ↔
      (manifoldMorseIndex 𝓘(ℝ, E) (-f) q : ℤ) = -j := by
  have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (Set.equivOfEq criticalPoints_neg q).property
    ).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  simp only [Set.equivOfEq_apply] at this ⊢
  omega

/-- A cochain of `f` of index `i` gives a chain of `-f` supported on the critical points of index
`k` for `-f` when `i + k = n`. -/
theorem signedCochainToSignLocalSystemChain_mem_twistedMorseGrading {i : ℕ} {j : ℤ}
    (hij : i + -(finrank ℝ E : ℤ) = j)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    hX.signedCochainToSignLocalSystemChain 𝔬 hf o' i a ∈ twistedMorseGrading (-f)
      (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
        (Fintype.card_fin (finrank ℝ E))) j := by
  refine mem_twistedMorseGrading_iff.2 fun q hq ↦ ?_
  rw [signedCochainToSignLocalSystemChain, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right]
  exact fun hqi ↦ hq ((manifoldMorseIndex_eq_iff_neg_eq hf hij q).1 hqi)

variable (hX) in
/-- Reading integral cochains of `f` of index `i` as chains of `-f` with coefficients in the
orientation system is injective. -/
theorem injective_signedCochainToSignLocalSystemChain (i : ℕ) :
    Function.Injective (hX.signedCochainToSignLocalSystemChain (R := R) 𝔬 hf o' i) := by
  intro a b hab
  refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
  -- The values of `a` and `b` at `P` are read off at `P`, as a critical point of `-f`, since the
  -- sign squares to `1`.
  have h := congrArg (hX.criticalSignFiberEquiv 𝔬 hf o' ((Set.equivOfEq criticalPoints_neg).symm P))
    (congrFun hab ((Set.equivOfEq criticalPoints_neg).symm P))
  rw [criticalSignFiberEquiv_signedCochainToSignLocalSystemChain_apply,
    criticalSignFiberEquiv_signedCochainToSignLocalSystemChain_apply, Equiv.apply_symm_apply,
    dite_eq_left P.property, dite_eq_left P.property] at h
  simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_assoc, ← Int.cast_mul,
    neg_one_pow_mul_neg_one_pow, Int.cast_one, mul_one] using
    congrArg (· * (((-1 : ℤ) ^ (i + 1).choose 2 : ℤ) : R)) h

variable (hX) in
/-- **Every chain of `-f` of index `k` with coefficients in the orientation system comes from a
cochain of `f` of index `i`**, when `i + k = n`. -/
theorem exists_signedCochainToSignLocalSystemChain_eq {i : ℕ} {j : ℤ}
    (hij : i + -(finrank ℝ E : ℤ) = j)
    {c : (q : criticalPoints 𝓘(ℝ, E) (-f)) →
      (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
        (Fintype.card_fin (finrank ℝ E))).obj (FundamentalGroupoid.mk (q : M))}
    (hc : c ∈ twistedMorseGrading (-f)
      (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
        (Fintype.card_fin (finrank ℝ E))) j) :
    ∃ a, hX.signedCochainToSignLocalSystemChain 𝔬 hf o' i a = c := by
  -- The cochain whose value at `P` is the value of `c` at `P` times the sign.
  refine ⟨Finsupp.linearCombination ℤ fun P ↦
    hX.criticalSignFiberEquiv 𝔬 hf o' ((Set.equivOfEq criticalPoints_neg).symm P)
      (c ((Set.equivOfEq criticalPoints_neg).symm P)) * (((-1 : ℤ) ^ (i + 1).choose 2 : ℤ) : R),
    funext fun q ↦ (hX.criticalSignFiberEquiv 𝔬 hf o' q).injective ?_⟩
  rw [criticalSignFiberEquiv_signedCochainToSignLocalSystemChain_apply]
  split_ifs with hq
  · rw [Finsupp.linearCombination_single, one_smul, Equiv.symm_apply_apply, mul_assoc,
      ← Int.cast_mul, neg_one_pow_mul_neg_one_pow, Int.cast_one, mul_one]
  · -- A critical point of index other than `i` for `f` has index other than `-j` for `-f`.
    rw [mem_twistedMorseGrading_iff.1 hc q (mt (manifoldMorseIndex_eq_iff_neg_eq hf hij q).2 hq),
      map_zero]

end Cochain

/-! ### Poincaré duality -/

section Complex

-- The coefficient ring lies in the universe of the fibres of `o(TM)`, so that the Morse cochain
-- complex of `f` and the Morse complex of `-f` with local coefficients are complexes in the same
-- category of `R`-modules.
variable {R : Type (max uM uE)} [Ring R]
  (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)

/-- **Cochains of `f` as chains of `-f` with coefficients in the orientation system, degreewise.**
The map from the term of degree `i` of the integral Morse cochain complex of `f` with coefficients
in `R` to the term of degree `j` of the Morse complex of `-f` with coefficients in `o(TM)`: when
`i + (-n) = j` it is `signedCochainToSignLocalSystemChain`, whose values are supported on the
critical points of index `n - i = -j` for `-f`; otherwise it is zero. -/
noncomputable def IsMorseSmale.signedCochainToSignLocalSystemChainHom (hMS : hX.IsMorseSmale)
    (i : ℕ) (j : ℤ) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).X i ⟶
      ((hX.neg hf).twistedMorseComplex (𝔬.neg hf o')
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))) hf.neg
        (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int 𝔬 hf o'
          hsq)).X j :=
  ModuleCat.ofHom <| if hij : i + -(finrank ℝ E : ℤ) = j then
      (twistedMorseComplexXEquiv hf.neg _ j).symm.toLinearMap ∘ₗ
        (hX.signedCochainToSignLocalSystemChain 𝔬 hf o' i).codRestrict _
          (signedCochainToSignLocalSystemChain_mem_twistedMorseGrading 𝔬 hf o' hij)
    else 0

variable (hMS : hX.IsMorseSmale)

/-- When `i + (-n) = j`, the degreewise map `signedCochainToSignLocalSystemChainHom` is
`signedCochainToSignLocalSystemChain`, read through `twistedMorseComplexXEquiv`. -/
theorem IsMorseSmale.twistedMorseComplexXEquiv_signedCochainToSignLocalSystemChainHom {i : ℕ}
    {j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j)
    (a : (hX.signedMorseCochainComplex 𝔬 hf R hsq).X i) :
    (twistedMorseComplexXEquiv hf.neg _ j
        ((hMS.signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq i j).hom a) :
        (q : criticalPoints 𝓘(ℝ, E) (-f)) →
          (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
            (Fintype.card_fin (finrank ℝ E))).obj (FundamentalGroupoid.mk (q : M))) =
      hX.signedCochainToSignLocalSystemChain 𝔬 hf o' i a := by
  simp only [signedCochainToSignLocalSystemChainHom, dite_eq_left hij]
  -- The morphism is `ModuleCat.ofHom` of the composite of the inverse of
  -- `twistedMorseComplexXEquiv` with the corestriction of `signedCochainToSignLocalSystemChain`.
  exact congrArg Subtype.val ((twistedMorseComplexXEquiv hf.neg _ j).apply_symm_apply _)

/-- Outside the degrees `i + (-n) = j`, the degreewise map `signedCochainToSignLocalSystemChainHom`
is zero. -/
theorem IsMorseSmale.signedCochainToSignLocalSystemChainHom_eq_zero {i : ℕ} {j : ℤ}
    (hij : i + -(finrank ℝ E : ℤ) ≠ j) :
    hMS.signedCochainToSignLocalSystemChainHom (R := R) 𝔬 hf o' hsq i j = 0 := by
  rw [signedCochainToSignLocalSystemChainHom, dite_eq_right hij]
  exact ModuleCat.ofHom_zero

/-- **Reading cochains of `f` as chains of `-f` commutes with the differentials.** The degreewise
maps `signedCochainToSignLocalSystemChainHom` intertwine the coboundary of the integral Morse
cochain complex of `f` from degree `i` to degree `i + 1` with the differential of the Morse complex
of `-f` with coefficients in `o(TM)` from degree `j` to degree `j + 1`. -/
theorem IsMorseSmale.signedMorseCochainComplex_d_comp_signedCochainToSignLocalSystemChainHom
    (i : ℕ) (j j' : ℤ) (hj : j + 1 = j') :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).d i (i + 1) ≫
        hMS.signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq (i + 1) j' =
      hMS.signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq i j ≫
        ((hX.neg hf).twistedMorseComplex (𝔬.neg hf o')
          (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
            (Fintype.card_fin (finrank ℝ E))) hf.neg
          (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int 𝔬 hf o'
            hsq)).d j j' := by
  by_cases hij : i + -(finrank ℝ E : ℤ) = j
  · have hij' : ((i + 1 : ℕ) : ℤ) + -(finrank ℝ E : ℤ) = j' := by omega
    ext a : 2
    refine (twistedMorseComplexXEquiv hf.neg _ j').injective (Subtype.ext ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      twistedMorseComplexXEquiv_d_of_add_one_eq _ _ hj,
      hMS.twistedMorseComplexXEquiv_signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq hij,
      hMS.twistedMorseComplexXEquiv_signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq hij']
    exact (congrArg _ (signedMorseCochainComplex_d_apply hsq i a)).trans
      (hMS.twistedMorseBoundary_neg_signedCochainToSignLocalSystemChain 𝔬 hf o' i a).symm
  · rw [hMS.signedCochainToSignLocalSystemChainHom_eq_zero 𝔬 hf o' hsq hij,
      hMS.signedCochainToSignLocalSystemChainHom_eq_zero 𝔬 hf o' hsq (by omega), comp_zero,
      zero_comp]

/-- **Cochains of `f` and chains of `-f` with coefficients in the orientation system agree in
complementary degrees.** When `i + (-n) = j`, the degreewise map
`signedCochainToSignLocalSystemChainHom` is an isomorphism. -/
theorem IsMorseSmale.isIso_signedCochainToSignLocalSystemChainHom {i : ℕ} {j : ℤ}
    (hij : i + -(finrank ℝ E : ℤ) = j) :
    IsIso (hMS.signedCochainToSignLocalSystemChainHom (R := R) 𝔬 hf o' hsq i j) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · refine hX.injective_signedCochainToSignLocalSystemChain 𝔬 hf o' i ?_
    rw [← hMS.twistedMorseComplexXEquiv_signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq hij,
      ← hMS.twistedMorseComplexXEquiv_signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq hij]
    exact congrArg (fun x ↦ (twistedMorseComplexXEquiv hf.neg _ j x :
      (q : criticalPoints 𝓘(ℝ, E) (-f)) →
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))).obj (FundamentalGroupoid.mk (q : M)))) hab
  · obtain ⟨a, ha⟩ := hX.exists_signedCochainToSignLocalSystemChain_eq 𝔬 hf o' hij
      (twistedMorseComplexXEquiv hf.neg _ j y).property
    refine ⟨a, (twistedMorseComplexXEquiv hf.neg _ j).injective (Subtype.ext ?_)⟩
    exact (hMS.twistedMorseComplexXEquiv_signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq hij
      a).trans ha

/-- **Poincaré duality for Morse (co)homology with coefficients in the orientation system.** On a
compact manifold of dimension `n`, not assumed orientable, for `i + k = n`, reading integral
cochains of `f` as chains of `-f` with coefficients in the orientation local system `o(TM)`
identifies the Morse cohomology of `f` with coefficients in `R` in degree `i` with the Morse
homology of `-f`, for the pseudo-gradient `-X` and the orientation data `𝔬.neg hf o'`, with
coefficients in `o(TM)` in degree `k`, which is the cohomology of the Morse complex with local
coefficients in degree `-k`. This is conditional on the hypothesis `hsq` that the integral Morse
boundary of `f` squares to zero. -/
noncomputable def IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology {i k : ℕ}
    (hik : i + k = finrank ℝ E) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology i ≃ₗ[R]
      ((hX.neg hf).twistedMorseComplex (𝔬.neg hf o')
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))) hf.neg
        (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int 𝔬 hf o'
          hsq)).homology (-k : ℤ) :=
  (CochainComplex.homologyIsoOfOffset _ _ (hMS.signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq)
    (hMS.signedMorseCochainComplex_d_comp_signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq)
    (fun _ _ hij ↦ hMS.isIso_signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq hij)
    -- The Morse complex of `-f` vanishes in degree `-(n + 1)`.
    (isZero_twistedMorseComplex_X_of_lt_neg_finrank hf.neg _ (by omega)) (by omega)).toLinearEquiv

/-- **Poincaré duality with coefficients in the orientation system on classes.** For `i + k = n`,
the identification of the Morse cohomology of `f` with the Morse homology of `-f` with coefficients
in `o(TM)` sends the class of a cocycle of `f` to the class of the same cocycle read as a cycle of
`-f`. -/
theorem IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology_homologyπ {i k : ℕ}
    (hik : i + k = finrank ℝ E) (x : (hX.signedMorseCochainComplex 𝔬 hf R hsq).cycles i) :
    hMS.signedMorseCohomologyEquivNegSignLocalSystemHomology 𝔬 hf o' hsq hik
        ((hX.signedMorseCochainComplex 𝔬 hf R hsq).homologyπ i x) =
      ((hX.neg hf).twistedMorseComplex (𝔬.neg hf o')
        (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
          (Fintype.card_fin (finrank ℝ E))) hf.neg
        (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int 𝔬 hf o'
          hsq)).homologyπ (-k : ℤ)
        (((hX.neg hf).twistedMorseComplex (𝔬.neg hf o')
          (VectorBundleOrientationCover.signLocalSystem E (TangentSpace 𝓘(ℝ, E) : M → Type _) R
            (Fintype.card_fin (finrank ℝ E))) hf.neg
          (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_int 𝔬 hf o'
            hsq)).liftCycles
          ((hX.signedMorseCochainComplex 𝔬 hf R hsq).iCycles i ≫
            hMS.signedCochainToSignLocalSystemChainHom 𝔬 hf o' hsq i (-k : ℤ))
          (-k + 1 : ℤ) (by simp)
          (CochainComplex.iCycles_comp_comp_d_of_comm_int _ _ _
            (hMS.signedMorseCochainComplex_d_comp_signedCochainToSignLocalSystemChainHom 𝔬 hf o'
              hsq) i (-k : ℤ)) x) := by
  rw [signedMorseCohomologyEquivNegSignLocalSystemHomology, Iso.toLinearEquiv_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfOffset_hom
    _ _ _ _ _ _ _) x

end Complex

end IsAdaptedPseudoGradient

end TauCeti
