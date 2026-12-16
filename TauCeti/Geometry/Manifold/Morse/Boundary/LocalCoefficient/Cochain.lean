/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.Offset
public import TauCeti.AlgebraicTopology.LocalCoefficient.Dual
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Complex
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationSystem
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential

/-!
# Morse cochains with values in a local system

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
Morse–Smale pseudo-gradient adapted to `f` with orientation data `𝔬` for its unstable manifolds,
and `L` a local coefficient system of modules on `M`. This file defines the Morse cochains of `f`
with values in `L` directly, with no dual module, and identifies them with the Morse chains of `-f`
with coefficients in `L ⊗ o(TM)`, where `o(TM)` is the orientation local system of `M`. This is the
Morse-cochain form of Poincaré duality `H^k(M; L) ≅ H_{n-k}(M; L ⊗ o(TM))`: an isomorphism between
the cohomology of these Morse cochains and the Morse homology of `-f` with coefficients in
`L ⊗ o(TM)`, with no orientation of `M` and no finiteness, flatness or reflexivity of the fibres.
The cochain complex itself takes the hypothesis that the coboundary squares to zero (`δ² = 0`);
for coefficient rings and fibres in the universe of `M` and its model space, where the comparison
with `-f` is made, this hypothesis is discharged by `∂² = 0` for `-f`. The identification of these
groups with singular (co)homology with local coefficients is not established here.

* **The coboundary.** A cochain is a family `a` with `a q ∈ L(q)` at each critical point `q`. The
  component `L(q) → L(p)` of the coboundary
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundaryMap`) is, when `ind p = ind q + 1`, the
  sum over the trajectories from `p` to `q` of their signs times the transports along them run
  backwards, from `q` to `p`, and `0` otherwise; the coboundary
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundary`) assembles these components. It raises
  the Morse index by one. The twisted boundary
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`) uses the same trajectories and signs
  with the transports run forwards; for the constant system with fibre `R` both are the integral
  Morse boundary coefficients, and the coboundary is `a ↦ a ∘ ∂`
  (`IsMorseSmale.twistedMorseCoboundary_constant`), which squares to zero
  (`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero`).
* **Comparison with `-f`.** A trajectory of `X` from `p` to `q`, run backwards, is a trajectory of
  `-X` from `q` to `p`, along the reversed path. Reading the fibre of `L ⊗ o(TM)` at each critical
  point as that of `L` by evaluation at an orientation of the tangent space
  (`TauCeti.VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv`), the component from `q`
  to `p` of the Morse boundary of `-f` with coefficients in `L ⊗ o(TM)` is `(-1) ^ ind_f p` times
  the component from `q` to `p` of the coboundary of `f` with values in `L`
  (`IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg`): transport in
  `o(TM)` cancels the twist of the orientations in the sign of the reversed trajectory
  (`trajectorySign_smul_tensorSignLocalSystemFiberEquiv_transport`).
* **The dual system.** The coboundary with values in the dual system `L^∨` is the transpose of the
  Morse boundary with coefficients in `L` (`IsMorseSmale.twistedMorseCoboundaryMap_dual`), so for
  `L^∨` the comparison says that the boundary of `-f` with coefficients in `L^∨ ⊗ o(TM)` is the
  signed transpose of the boundary of `f` with coefficients in `L`
  (`IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual`), the
  identity behind the duality of
  `TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.PoincareDuality`. Pairing a cochain
  `a` with values in `L^∨` with a chain `x` with coefficients in `L` by `⟨a, x⟩ = ∑_q a q (x q)`
  (`TauCeti.twistedMorseDualPairing`), the coboundary is adjoint to the boundary,
  `⟨δ a, x⟩ = ⟨a, ∂ x⟩` (`IsMorseSmale.twistedMorseDualPairing_twistedMorseCoboundary`), so
  `δ² = 0` with values in `L^∨` for coefficient rings and fibres in any universe
  (`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual`). The restrictions of a
  form on the Morse chains of index `i` to the fibres of `L` at the critical points
  (`IsMorseSmale.twistedMorseDualRestriction`) are such a cochain, of degree `i`, and every cochain
  of degree `i` with values in `L^∨` arises from exactly one form.
* **`δ² = 0`.** Hence the coboundary of `f` squares to zero exactly when the boundary of `-f` with
  coefficients in `L ⊗ o(TM)` does
  (`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign`), which
  it does, `-X` being Morse–Smale
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`),
  so `δ² = 0` (`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary`).
* **The cochain complex and duality.** When `δ² = 0`, the coboundary is the differential of the
  Morse cochain complex of `f` with values in `L`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`), whose term of degree `k` is the
  families supported on the critical points of index `k`. Multiplying the value at `p` by
  `(-1) ^ ((ind_f p + 1).choose 2)` makes the comparison with `-f` a cochain isomorphism in
  complementary degrees, so for `k + j = n` the cohomology of this complex in degree `k` is the
  Morse homology of `-f` with coefficients in `L ⊗ o(TM)` in degree `j`
  (`IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology`).

The last two steps only use the shape of the comparison, so they are carried out for any local
system `N` on `M` with identifications `e q` of its fibres at the critical points with those of `L`
under which the boundary of `-f` with coefficients in `N` is the coboundary of `f` with values in
`L`, up to the sign `(-1) ^ ind_f p`
(`twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff` and
`twistedMorseCochainCohomologyEquivNegHomology`).

Unlike the dual complex `Hom_S(C_*(f; L), S)` of
`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.PoincareDuality`, whose duality is with
coefficients in `L^∨ ⊗ o(TM)`, these cochains take their values in `L` itself, which is what the
cohomology `H^*(M; L)` with local coefficients is built from; identifying `L` with `L^∨∨` would
need the fibres to be reflexive. For the constant system with fibre `R` the coboundary is that of
the integral Morse cochains `Hom_ℤ(CM_*(f; ℤ), R)`, and the two cochain complexes are identified in
`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Constant.Cochain`; the duality of the
integral Morse cochains with the Morse homology of `-f` with coefficients in `o(TM)` is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedMorseCoboundaryMap`: the component `L(q) → L(p)` of the coboundary with values in `L`.
* `twistedMorseCoboundary`: the Morse coboundary of `f` with values in `L`.
* `twistedMorseCochainComplex`: the Morse cochain complex of `f` with values in `L`, when the
  coboundary squares to zero; it vanishes in negative degrees
  (`isZero_twistedMorseCochainComplex_X_of_neg`), and so does its cohomology
  (`isZero_homology_twistedMorseCochainComplex_of_neg`).
* `IsMorseSmale.twistedMorseCochainComplexMap`: the cochain map of a morphism of local systems,
  functorial in the morphism (`IsMorseSmale.twistedMorseCochainComplexMap_id`,
  `IsMorseSmale.twistedMorseCochainComplexMap_comp`).
* `IsMorseSmale.twistedMorseDualRestriction`: the restrictions of a form on the Morse chains of
  index `i` to the fibres of `L` at the critical points.

In the namespace `TauCeti`:

* `twistedMorseCochainGrading`: the Morse-index grading of the cochains with values in `L`.
* `twistedMorseDualPairing`: the pairing of cochains with values in `L^∨` with chains with
  coefficients in `L`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.twistedMorseCoboundary_constant`: with constant coefficients the coboundary is
  given by the integral Morse boundary coefficients;
  `IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero`: it squares
  to zero.
* `IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg` and
  `IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_apply`: the Morse boundary
  of `-f` with coefficients in `L ⊗ o(TM)` is the signed coboundary of `f` with values in `L`.
* `IsMorseSmale.twistedMorseCoboundary_piMap`: a morphism of local systems, applied at every
  critical point, commutes with the coboundaries;
  `IsMorseSmale.isIso_twistedMorseCochainComplexMap_iff`: its cochain map is an isomorphism exactly
  when it is bijective at every critical point.
* `IsMorseSmale.twistedMorseCoboundaryMap_dual`: the coboundary with values in `L^∨` is the
  transpose of the boundary with coefficients in `L`;
  `IsMorseSmale.twistedMorseDualPairing_twistedMorseCoboundary`: it is adjoint to the boundary.
* `IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual`: `δ² = 0` with values in
  `L^∨`, for coefficient rings and fibres in any universe.
* `IsMorseSmale.twistedMorseDualRestriction_injective` and
  `IsMorseSmale.exists_twistedMorseDualRestriction_eq`: the cochains of degree `i` with values in
  `L^∨` are exactly the restrictions of the forms on the Morse chains of index `i`.
* `IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual` and
  `IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply`: the Morse
  boundary of `-f` with coefficients in `L^∨ ⊗ o(TM)` is the signed transpose of the Morse
  boundary of `f` with coefficients in `L`.
* `twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff` and
  `twistedMorseCochainCohomologyEquivNegHomology`: `δ² = 0` and duality for a boundary of `-f`
  matching the signed coboundary of `f`.
* `IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign`:
  `δ² = 0` exactly when the boundary of `-f` with coefficients in `L ⊗ o(TM)` squares to zero.
* `IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary`: `δ² = 0` with values in `L`,
  for coefficient rings and fibres in the universe of `M` and its model space.
* `IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology`: Poincaré duality with
  coefficients in `L` and `L ⊗ o(TM)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` and Poincaré
  duality).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (cohomology with local
  coefficients and Poincaré duality with coefficients in the orientation system).
-/

public section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u w uE uM

namespace TauCeti

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The coboundary with values in a local system -/

section Coboundary

variable {R : Type u} [Ring R] (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X)
  (L : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M))

/-- **The component `L(q) → L(p)` of the Morse coboundary with values in `L`.** When
`ind p = ind q + 1`, it is the sum over the trajectories from `p` to `q`, read on the middle-level
slice, of their signs times the parallel transports along them run backwards, from `q` to `p`;
otherwise it is `0`. When `X` is Morse–Smale the sum is finite; otherwise it is a junk value. -/
noncomputable def twistedMorseCoboundaryMap (q p : criticalPoints 𝓘(ℝ, E) f) :
    L.obj (FundamentalGroupoid.mk (q : M)) →ₗ[R] L.obj (FundamentalGroupoid.mk (p : M)) :=
  if hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 then
    ∑ᶠ y : hX.morseTrajectorySlice p q,
      hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
        (LocalCoefficientSystem.transport L (hX.trajectoryPathClass y).symm).toLinearMap
  else 0

variable {hX 𝔬 L}

/-- For critical points whose index rises by one, the component of the coboundary is the sum of
the signed transports along the reversed trajectories. -/
theorem twistedMorseCoboundaryMap_of_morseIndex_eq_add_one {q p : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.twistedMorseCoboundaryMap 𝔬 L q p =
      ∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          (LocalCoefficientSystem.transport L (hX.trajectoryPathClass y).symm).toLinearMap :=
  dite_eq_left hpq

/-- The component of the coboundary vanishes unless the index rises by one. -/
@[simp]
theorem twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one {q p : criticalPoints 𝓘(ℝ, E) f}
    (hpq : ¬manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.twistedMorseCoboundaryMap 𝔬 L q p = 0 :=
  dite_eq_right hpq

variable (hX 𝔬 L) in
/-- **The Morse coboundary with values in a local system `L`.** The `R`-linear map on the families
`a` with `a q ∈ L(q)` at each critical point `q` whose `p`-component is the sum over the critical
points `q` of the components `TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundaryMap` from `q`
to `p` applied to `a q`. When `X` is Morse–Smale, these components are the signed sums of the
transports along the reversed trajectories from `p` to `q`; otherwise they are built from junk
values. -/
noncomputable def twistedMorseCoboundary (hf : IsMorse 𝓘(ℝ, E) f) :
    ((q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) where
  toFun a p := ∑ᶠ q, hX.twistedMorseCoboundaryMap 𝔬 L q p (a q)
  map_add' a b := by
    have := hf.finite_criticalPoints.to_subtype
    funext p
    simp only [Pi.add_apply, map_add]
    exact finsum_add_distrib (toFinite _) (toFinite _)
  map_smul' r a := by
    have := hf.finite_criticalPoints.to_subtype
    funext p
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact (smul_finsum' r (toFinite _)).symm

variable (hf : IsMorse 𝓘(ℝ, E) f)

/-- The `p`-component of the coboundary of a cochain `a` is the sum over the critical points `q` of
the components from `q` to `p` applied to `a q`. -/
theorem twistedMorseCoboundary_apply
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseCoboundary 𝔬 L hf a p = ∑ᶠ q, hX.twistedMorseCoboundaryMap 𝔬 L q p (a q) :=
  (rfl)

/-- The coboundary of a cochain supported at one critical point `q` has `p`-component the
component from `q` to `p`. -/
@[simp]
theorem twistedMorseCoboundary_single_apply [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    (q : criticalPoints 𝓘(ℝ, E) f) (a : L.obj (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseCoboundary 𝔬 L hf (Pi.single q a) p =
      hX.twistedMorseCoboundaryMap 𝔬 L q p a := by
  rw [twistedMorseCoboundary_apply, finsum_eq_single _ q fun q' hq' ↦ by
    rw [Pi.single_eq_of_ne hq', map_zero], Pi.single_eq_same]

/-- **The parity sign anticommutes with the coboundary.** The coboundary raises the Morse index by
one, so multiplying the value of a cochain at each critical point `q` by `(-1) ^ ind q` before
taking the coboundary gives the opposite of doing so after. -/
theorem twistedMorseCoboundary_neg_one_pow_smul
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseCoboundary 𝔬 L hf (fun q ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f q • a q) p =
      -((-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • hX.twistedMorseCoboundary 𝔬 L hf a p) := by
  have := hf.finite_criticalPoints.to_subtype
  rw [twistedMorseCoboundary_apply, twistedMorseCoboundary_apply, smul_finsum' _ (toFinite _),
    ← finsum_neg_distrib]
  refine finsum_congr fun q ↦ ?_
  rw [map_zsmul]
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [hpq, pow_succ, mul_neg_one, neg_smul, neg_neg]
  · rw [twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.zero_apply,
      smul_zero, smul_zero, neg_zero]

namespace IsMorseSmale

variable (h : hX.IsMorseSmale)
include h hf

/-- For critical points whose index rises by one, the component of the coboundary applied to `a`
is the sum of the signed transports of `a` along the reversed trajectories. -/
theorem twistedMorseCoboundaryMap_apply {q p : criticalPoints 𝓘(ℝ, E) f}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (a : L.obj (FundamentalGroupoid.mk (q : M))) :
    hX.twistedMorseCoboundaryMap 𝔬 L q p a =
      ∑ᶠ y : hX.morseTrajectorySlice p q,
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq y •
          LocalCoefficientSystem.transport L (hX.trajectoryPathClass y).symm a := by
  have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
  have := Fintype.ofFinite (hX.morseTrajectorySlice p q)
  rw [twistedMorseCoboundaryMap_of_morseIndex_eq_add_one hpq, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]

/-- **Naturality in the local system.** A morphism of local systems `η : L ⟶ K` commutes with the
components of the coboundaries. -/
theorem twistedMorseCoboundaryMap_naturality
    {K : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M)} (η : L ⟶ K)
    (q p : criticalPoints 𝓘(ℝ, E) f) (a : L.obj (FundamentalGroupoid.mk (q : M))) :
    η.app (FundamentalGroupoid.mk (p : M)) (hX.twistedMorseCoboundaryMap 𝔬 L q p a) =
      hX.twistedMorseCoboundaryMap 𝔬 K q p (η.app (FundamentalGroupoid.mk (q : M)) a) := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
    rw [h.twistedMorseCoboundaryMap_apply hf hpq, h.twistedMorseCoboundaryMap_apply hf hpq,
      map_finsum _ (toFinite _)]
    refine finsum_congr fun y ↦ ?_
    rw [map_zsmul, LocalCoefficientSystem.transport_naturality]
  · simp [hpq]

/-- **Naturality in the local system, on cochains.** A morphism of local systems `η : L ⟶ K`,
applied at every critical point, commutes with the coboundaries. -/
theorem twistedMorseCoboundary_piMap {K : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M)}
    (η : L ⟶ K) (a : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) :
    hX.twistedMorseCoboundary 𝔬 K hf (LinearMap.piMap
        (fun q : criticalPoints 𝓘(ℝ, E) f ↦ (η.app (FundamentalGroupoid.mk (q : M))).hom) a) =
      LinearMap.piMap
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (η.app (FundamentalGroupoid.mk (p : M))).hom)
        (hX.twistedMorseCoboundary 𝔬 L hf a) := by
  have := hf.finite_criticalPoints.to_subtype
  funext p
  rw [twistedMorseCoboundary_apply, LinearMap.coe_piMap, Pi.map_apply,
    twistedMorseCoboundary_apply, map_finsum _ (toFinite _)]
  exact finsum_congr fun q ↦ (h.twistedMorseCoboundaryMap_naturality hf η q p (a q)).symm

/-- **Constant coefficients.** For the constant local system with fibre `N`, transport is the
identity, and the component of the coboundary from `q` to `p` is multiplication by the coefficient
of `q` in the integral Morse boundary of `p`. -/
theorem twistedMorseCoboundaryMap_constant (N : ModuleCat.{w} R)
    (q p : criticalPoints 𝓘(ℝ, E) f) (a : N) :
    hX.twistedMorseCoboundaryMap 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N) q p a =
      hX.signedMorseBoundaryCoeff 𝔬 p q • a := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
    -- The fibres of the constant system are `N` only up to unfolding `constantFunctor`, so the
    -- general formulas are applied to `a : N` in term mode rather than by rewriting.
    refine (h.twistedMorseCoboundaryMap_apply hf hpq
      (L := (LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N) a).trans ?_
    rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def,
      ← finsum_set_coe_eq_finsum_mem, finsum_smul' (toFinite _)]
    simp only [LocalCoefficientSystem.transport_constantFunctor]
    exact finsum_congr fun y ↦ congrArg _ (LinearEquiv.refl_apply a)
  · rw [twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq,
      signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq, zero_smul]
    exact LinearMap.zero_apply a

/-- **Constant coefficients.** For the constant local system with fibre `N`, the coboundary of a
cochain `a` is `a ∘ ∂`: its value at `p` is the sum over the critical points `q` of the
coefficient of `q` in the integral Morse boundary of `p` times `a q`. -/
theorem twistedMorseCoboundary_constant (N : ModuleCat.{w} R) (a : criticalPoints 𝓘(ℝ, E) f → N)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseCoboundary 𝔬 ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N) hf
        a p =
      ∑ᶠ q, hX.signedMorseBoundaryCoeff 𝔬 p q • a q :=
  finsum_congr fun q ↦ h.twistedMorseCoboundaryMap_constant hf N q p (a q)

/-- **`δ² = 0` with constant coefficients.** For the constant local system with fibre `N`, the
coboundary `a ↦ a ∘ ∂` squares to zero, since the integral Morse boundary does
(`IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary`). -/
theorem twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero (N : ModuleCat.{w} R) :
    hX.twistedMorseCoboundary 𝔬 ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N) hf ∘ₗ
      hX.twistedMorseCoboundary 𝔬 ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj N)
        hf = 0 := by
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  -- `∑ q, ∂_{pq} • ∑ r, ∂_{qr} • b r = ∑ r, (∑ q, ∂_{pq} ∂_{qr}) • b r = 0`.
  have key (p : criticalPoints 𝓘(ℝ, E) f) (b : criticalPoints 𝓘(ℝ, E) f → N) :
      ∑ᶠ q, hX.signedMorseBoundaryCoeff 𝔬 p q • ∑ᶠ r, hX.signedMorseBoundaryCoeff 𝔬 q r • b r =
        0 := by
    have hsq (r : criticalPoints 𝓘(ℝ, E) f) :
        ∑ q, hX.signedMorseBoundaryCoeff 𝔬 p q * hX.signedMorseBoundaryCoeff 𝔬 q r = 0 := by
      rw [← finsum_eq_sum_of_fintype]
      exact finsum_signedMorseBoundaryCoeff_mul_eq_zero hf
        (h.signedMorseBoundary_comp_signedMorseBoundary hf 𝔬) p r
    simp only [finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hsq, zero_smul, Finset.sum_const_zero]
  -- The fibres of the constant system are `N` only up to unfolding `constantFunctor`, so the
  -- constant formula is applied by `Eq.trans` rather than `rw`.
  refine LinearMap.ext fun a ↦ funext fun p ↦ ((h.twistedMorseCoboundary_constant hf N _ p).trans
    (finsum_congr fun q ↦ congrArg (_ • ·) (h.twistedMorseCoboundary_constant hf N a q))).trans
      ((key p a).trans ?_)
  rfl

end IsMorseSmale

end Coboundary

/-! ### The dual system -/

section Dual

variable {R : Type u} [CommRing R] {hX : IsAdaptedPseudoGradient f X} (𝔬 : MorseOrientation f X)
  (hf : IsMorse 𝓘(ℝ, E) f) (L : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M))

include hf in
/-- **The coboundary with values in the dual system is the transpose of the boundary.** The
component from `q` to `p` of the coboundary with values in `L^∨` is the dual map of the component
from `p` to `q` of the Morse boundary with coefficients in `L`: transport in `L^∨` along a reversed
trajectory is the dual map of transport in `L` along it
(`TauCeti.LocalCoefficientSystem.transport_dual_symm`). -/
theorem IsMorseSmale.twistedMorseCoboundaryMap_dual (h : hX.IsMorseSmale)
    (q p : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseCoboundaryMap 𝔬 L.dual q p = (hX.twistedMorseBoundaryMap 𝔬 L p q).dualMap := by
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have := (h.finite_morseTrajectorySlice hf hpq).to_subtype
    have := Fintype.ofFinite (hX.morseTrajectorySlice p q)
    rw [twistedMorseCoboundaryMap_of_morseIndex_eq_add_one hpq,
      twistedMorseBoundaryMap_of_morseIndex_eq_add_one hpq, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, LinearMap.dualMap_def, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_zsmul, LocalCoefficientSystem.transport_dual_symm]
    -- The dual map of a linear equivalence is, as a linear map, the dual map of its linear map.
    rfl
  · rw [twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq,
      twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.dualMap_def, map_zero]
    -- The zero maps of `L^∨` and of the dual modules of `L` agree after unfolding `dual`.
    rfl

variable {L}

/-- **The pairing of cochains with values in `L^∨` with chains with coefficients in `L`.** The
pairing of a family `a` of forms `a q` on the fibres of `L` at the critical points `q` of `f` with a
family `x` of elements `x q` of these fibres is the sum over the critical points `q` of
`a q (x q)`. -/
noncomputable def _root_.TauCeti.twistedMorseDualPairing
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M))))
    (x : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) : R :=
  ∑ᶠ q, a q (x q)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The pairing is the sum over the critical points `q` of `a q (x q)`. -/
theorem _root_.TauCeti.twistedMorseDualPairing_def
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M))))
    (x : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) :
    twistedMorseDualPairing a x = ∑ᶠ q, a q (x q) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Pairing with a chain supported at one critical point `q` evaluates the value at `q`. -/
@[simp]
theorem _root_.TauCeti.twistedMorseDualPairing_single [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M))))
    (q : criticalPoints 𝓘(ℝ, E) f) (v : L.obj (FundamentalGroupoid.mk (q : M))) :
    twistedMorseDualPairing a (Pi.single q v) = a q v := by
  rw [twistedMorseDualPairing, finsum_eq_single _ q fun r hr ↦ by
    rw [Pi.single_eq_of_ne hr, map_zero], Pi.single_eq_same]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The pairing is nondegenerate in its first argument: cochains with values in `L^∨` with the same
pairings with all chains with coefficients in `L` are equal. -/
theorem _root_.TauCeti.twistedMorseDualPairing_ext
    {a b : (q : criticalPoints 𝓘(ℝ, E) f) →
      Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M)))}
    (hab : ∀ x, twistedMorseDualPairing a x = twistedMorseDualPairing b x) : a = b := by
  classical
  funext q
  exact LinearMap.ext fun v ↦ (twistedMorseDualPairing_single a q v).symm.trans
    ((hab _).trans (twistedMorseDualPairing_single b q v))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The zero cochain pairs to zero with every chain. -/
@[simp]
theorem _root_.TauCeti.twistedMorseDualPairing_zero_left
    (x : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) :
    twistedMorseDualPairing (0 : (q : criticalPoints 𝓘(ℝ, E) f) →
      Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M)))) x = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ ↦ LinearMap.zero_apply _

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Every cochain pairs to zero with the zero chain. -/
@[simp]
theorem _root_.TauCeti.twistedMorseDualPairing_zero_right
    (a : (q : criticalPoints 𝓘(ℝ, E) f) →
      Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M)))) :
    twistedMorseDualPairing a 0 = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun q ↦ map_zero (a q)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Multiplying the value of a cochain at each critical point `q` by an integer `s q` before pairing
is multiplying the value of the chain at `q` by `s q`. -/
theorem _root_.TauCeti.twistedMorseDualPairing_zsmul_left (s : criticalPoints 𝓘(ℝ, E) f → ℤ)
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M))))
    (x : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) :
    twistedMorseDualPairing (fun q ↦ s q • a q) x =
      twistedMorseDualPairing a fun q ↦ s q • x q :=
  finsum_congr fun q ↦ by rw [LinearMap.smul_apply, map_zsmul]

variable (h : hX.IsMorseSmale)

include h in
/-- The coboundary with values in `L^∨` of a cochain `a`, at a critical point `p`, is the sum over
the critical points `q` of the dual maps of the components `L(p) → L(q)` of the boundary applied to
`a q`. -/
theorem IsMorseSmale.twistedMorseCoboundary_dual_apply
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M))))
    (p : criticalPoints 𝓘(ℝ, E) f) :
    hX.twistedMorseCoboundary 𝔬 L.dual hf a p =
      ∑ᶠ q, (hX.twistedMorseBoundaryMap 𝔬 L p q).dualMap (a q) :=
  (twistedMorseCoboundary_apply (hX := hX) (𝔬 := 𝔬) (L := L.dual) hf a p).trans
    (finsum_congr fun q ↦ LinearMap.congr_fun (h.twistedMorseCoboundaryMap_dual 𝔬 hf L q p) (a q))

include h in
/-- **The coboundary with values in `L^∨` is adjoint to the boundary with coefficients in `L`.**
For a cochain `a` with values in `L^∨` and a chain `x` with coefficients in `L`,
`⟨δ a, x⟩ = ⟨a, ∂ x⟩` for the pairing `TauCeti.twistedMorseDualPairing`. -/
theorem IsMorseSmale.twistedMorseDualPairing_twistedMorseCoboundary
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M))))
    (x : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) :
    twistedMorseDualPairing (hX.twistedMorseCoboundary 𝔬 L.dual hf a) x =
      twistedMorseDualPairing a (hX.twistedMorseBoundary 𝔬 L hf x) := by
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  -- Both sides are the double sum of `a q (∂_{p q} (x p))` over `p` and `q`.
  have key (V : criticalPoints 𝓘(ℝ, E) f → ModuleCat.{w} R)
      (φ : ∀ q, Module.Dual R (V q)) (D : ∀ p q, V p →ₗ[R] V q) (y : ∀ p, V p) :
      ∑ᶠ p, (∑ᶠ q, (D p q).dualMap (φ q)) (y p) = ∑ᶠ q, φ q (∑ᶠ p, D p q (y p)) := by
    simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.dualMap_apply, map_sum]
    exact Finset.sum_comm
  unfold twistedMorseDualPairing
  simp only [twistedMorseBoundary_apply, h.twistedMorseCoboundary_dual_apply 𝔬 hf]
  exact key _ _ _ _

include h in
/-- **`δ² = 0` with values in `L^∨`.** The Morse coboundary with values in the dual `L^∨` of a
local system `L` squares to zero, for coefficient rings and fibres in any universe: it is the
transpose of the Morse boundary with coefficients in `L`, which squares to zero
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`). -/
theorem IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_dual :
    hX.twistedMorseCoboundary 𝔬 L.dual hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L.dual hf = 0 := by
  refine LinearMap.ext fun a ↦ twistedMorseDualPairing_ext fun x ↦ ?_
  -- `⟨δ (δ a), x⟩ = ⟨δ a, ∂ x⟩ = ⟨a, ∂ (∂ x)⟩ = 0`. The cochains with values in `L^∨` are read as
  -- families of dual forms only up to unfolding `LocalCoefficientSystem.dual`, so the steps are
  -- chained by `Eq.trans` rather than `rw`.
  refine ((h.twistedMorseDualPairing_twistedMorseCoboundary 𝔬 hf _ x).trans
    ((h.twistedMorseDualPairing_twistedMorseCoboundary 𝔬 hf a _).trans ?_)).trans
      (twistedMorseDualPairing_zero_left x).symm
  exact (congrArg (twistedMorseDualPairing a)
    (h.twistedMorseBoundary_twistedMorseBoundary hf 𝔬 L x)).trans
      (twistedMorseDualPairing_zero_right a)

end Dual

/-! ### The cochain complex -/

section Complex

variable {R : Type u} [Ring R] {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {L : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M)} (hf : IsMorse 𝓘(ℝ, E) f)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
variable (f L) in
/-- **The Morse-index grading of the cochains with values in `L`.** In degree `k`, the families
`a` with `a p ∈ L(p)` supported on the critical points `p` of Morse index `k`: the grading of the
product by the degree `p ↦ ind p` (`TauCeti.piDegreePiece`). -/
noncomputable def _root_.TauCeti.twistedMorseCochainGrading (k : ℤ) :
    Submodule R ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  piDegreePiece R _ (fun p ↦ (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ)) k

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A family lies in degree `k` of the Morse-index grading of the cochains exactly when it vanishes
at every critical point whose Morse index is not `k`. -/
@[simp]
theorem _root_.TauCeti.mem_twistedMorseCochainGrading_iff {k : ℤ}
    {a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))} :
    a ∈ twistedMorseCochainGrading f L k ↔
      ∀ p : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) ≠ k → a p = 0 :=
  mem_piDegreePiece_iff

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
variable (f L) in
/-- The Morse-index grading of the cochains is the grading of the product by the degree
`p ↦ ind p`. -/
theorem _root_.TauCeti.twistedMorseCochainGrading_eq_piDegreePiece :
    twistedMorseCochainGrading f L =
      piDegreePiece R _ fun p : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) :=
  (rfl)

/-- **The coboundary has degree one.** It raises the Morse index by one. -/
theorem isHomogeneous_twistedMorseCoboundary :
    LinearMap.IsHomogeneous (hX.twistedMorseCoboundary 𝔬 L hf) (twistedMorseCochainGrading f L)
      (twistedMorseCochainGrading f L) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun k a ha ↦ ?_
  rw [mem_twistedMorseCochainGrading_iff] at ha ⊢
  intro p hp
  rw [twistedMorseCoboundary_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun q ↦ ?_
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [ha q (by omega), map_zero]
  · rw [twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.zero_apply]

variable (hX 𝔬 L) in
/-- **The Morse cochain complex with values in a local system `L`**, when its coboundary squares
to zero. Its term of degree `k` is the module of families `a` with `a p ∈ L(p)`, supported on the
critical points `p` of Morse index `k` (`TauCeti.twistedMorseCochainGrading`), and its differential
is the restriction of the coboundary `TauCeti.IsAdaptedPseudoGradient.twistedMorseCoboundary`. Its
cohomology in degree `k` is the Morse cohomology of `(f, X)` in degree `k` with values in `L`. -/
noncomputable def twistedMorseCochainComplex
    (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0) :
    CochainComplex (ModuleCat.{max uM w} R) ℤ :=
  gradedCochainComplex _ (hX.twistedMorseCoboundary 𝔬 L hf)
    (isHomogeneous_twistedMorseCoboundary hf) fun _ a ↦ LinearMap.congr_fun hδ a

variable (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)

/-- The term of degree `k` of the Morse cochain complex with values in `L` is the module of
families supported on the critical points of Morse index `k`. -/
noncomputable def twistedMorseCochainComplexXEquiv (k : ℤ) :
    (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X k ≃ₗ[R] twistedMorseCochainGrading (E := E) f L k :=
  gradedCochainComplexXEquiv k

/-- Under `twistedMorseCochainComplexXEquiv`, the differential of the Morse cochain complex with
values in `L` between any two consecutive degrees is the coboundary. -/
theorem twistedMorseCochainComplexXEquiv_d_of_add_one_eq {k k' : ℤ} (hk : k + 1 = k')
    (a : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X k) :
    (twistedMorseCochainComplexXEquiv hf hδ k'
        (((hX.twistedMorseCochainComplex 𝔬 L hf hδ).d k k').hom a) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      hX.twistedMorseCoboundary 𝔬 L hf (twistedMorseCochainComplexXEquiv hf hδ k a) := by
  unfold twistedMorseCochainComplexXEquiv twistedMorseCochainComplex
  exact gradedCochainComplexXEquiv_d_of_add_one_eq hk a

/-- Two cochain maps into the Morse cochain complex with values in `L` agree when they agree on
families, under `twistedMorseCochainComplexXEquiv`. -/
theorem twistedMorseCochainComplex_hom_ext {C : CochainComplex (ModuleCat.{max uM w} R) ℤ}
    {φ ψ : C ⟶ hX.twistedMorseCochainComplex 𝔬 L hf hδ}
    (hφψ : ∀ k (x : C.X k),
      (twistedMorseCochainComplexXEquiv hf hδ k ((φ.f k).hom x) :
          (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
        twistedMorseCochainComplexXEquiv hf hδ k ((ψ.f k).hom x)) : φ = ψ := by
  ext k x
  exact (twistedMorseCochainComplexXEquiv hf hδ k).injective (Subtype.ext (hφψ k x))

/-- The Morse cochain complex with values in `L` vanishes in negative degrees, since Morse indices
are natural numbers. -/
theorem isZero_twistedMorseCochainComplex_X_of_neg {k : ℤ} (hk : k < 0) :
    IsZero ((hX.twistedMorseCochainComplex 𝔬 L hf hδ).X k) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun a b ↦ (twistedMorseCochainComplexXEquiv hf hδ k).injective
    (Subtype.ext (funext fun p ↦ ?_))⟩
  rw [mem_twistedMorseCochainGrading_iff.1 (twistedMorseCochainComplexXEquiv hf hδ k a).property p
      (by omega),
    mem_twistedMorseCochainGrading_iff.1 (twistedMorseCochainComplexXEquiv hf hδ k b).property p
      (by omega)]

/-- The cohomology of the Morse cochain complex with values in `L` vanishes in negative degrees,
where the complex itself vanishes. -/
theorem isZero_homology_twistedMorseCochainComplex_of_neg {k : ℤ} (hk : k < 0) :
    IsZero ((hX.twistedMorseCochainComplex 𝔬 L hf hδ).homology k) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_twistedMorseCochainComplex_X_of_neg hf hδ hk)

end Complex

/-! ### Functoriality in the local system -/

section Functoriality

variable {R : Type u} [Ring R] {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {L K : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M)}
  (hδL : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)
  (hδK : hX.twistedMorseCoboundary 𝔬 K hf ∘ₗ hX.twistedMorseCoboundary 𝔬 K hf = 0)

/-- **The cochain map of a morphism of local systems.** A morphism `η : L ⟶ K` of local systems,
applied at every critical point, is a map from the Morse cochain complex with values in `L` to the
Morse cochain complex with values in `K`. -/
noncomputable def IsMorseSmale.twistedMorseCochainComplexMap (η : L ⟶ K) :
    hX.twistedMorseCochainComplex 𝔬 L hf hδL ⟶ hX.twistedMorseCochainComplex 𝔬 K hf hδK :=
  gradedCochainComplexHom
    (LinearMap.piMap
      fun q : criticalPoints 𝓘(ℝ, E) f ↦ (η.app (FundamentalGroupoid.mk (q : M))).hom)
    (LinearMap.isHomogeneous_def.2 fun _ _ ha ↦ by
      rw [add_zero]
      exact piMap_mem_piDegreePiece _ ha)
    fun _ a ↦ h.twistedMorseCoboundary_piMap hf η a

/-- Under `twistedMorseCochainComplexXEquiv`, the cochain map of a morphism of local systems applies
the morphism at every critical point. -/
@[simp]
theorem IsMorseSmale.twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexMap_f (η : L ⟶ K)
    (i : ℤ) (a : (hX.twistedMorseCochainComplex 𝔬 L hf hδL).X i) (q : criticalPoints 𝓘(ℝ, E) f) :
    (twistedMorseCochainComplexXEquiv hf hδK i
        (((h.twistedMorseCochainComplexMap hf 𝔬 hδL hδK η).f i).hom a) :
        (p : criticalPoints 𝓘(ℝ, E) f) → K.obj (FundamentalGroupoid.mk (p : M))) q =
      η.app (FundamentalGroupoid.mk (q : M))
        ((twistedMorseCochainComplexXEquiv hf hδL i a :
          (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) q) := by
  unfold twistedMorseCochainComplexXEquiv twistedMorseCochainComplexMap twistedMorseCochainComplex
  -- The component is the restriction of `LinearMap.piMap` to the grading submodules.
  exact congrFun (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ i a) q

/-- The cochain map of the identity of a local system is the identity. -/
@[simp]
theorem IsMorseSmale.twistedMorseCochainComplexMap_id :
    h.twistedMorseCochainComplexMap hf 𝔬 hδL hδL (𝟙 L) = 𝟙 _ :=
  twistedMorseCochainComplex_hom_ext hf hδL fun i a ↦ funext fun q ↦ by
    simp only [twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexMap_f,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, NatTrans.id_app]

/-- The cochain maps of morphisms of local systems compose. -/
@[reassoc]
theorem IsMorseSmale.twistedMorseCochainComplexMap_comp
    {K' : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M)}
    (hδK' : hX.twistedMorseCoboundary 𝔬 K' hf ∘ₗ hX.twistedMorseCoboundary 𝔬 K' hf = 0)
    (η : L ⟶ K) (η' : K ⟶ K') :
    h.twistedMorseCochainComplexMap hf 𝔬 hδL hδK' (η ≫ η') =
      h.twistedMorseCochainComplexMap hf 𝔬 hδL hδK η ≫
        h.twistedMorseCochainComplexMap hf 𝔬 hδK hδK' η' :=
  twistedMorseCochainComplex_hom_ext hf hδK' fun i a ↦ funext fun q ↦ by
    simp only [twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexMap_f,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.comp_app]

/-- **The cochain map of a morphism of local systems is an isomorphism exactly when the morphism is
bijective at the critical points.** A cochain of degree `ind q` supported at a critical point `q`
is an arbitrary element of the fibre at `q` (`TauCeti.bijective_restrict_piMap_piDegreePiece_iff`).
-/
theorem IsMorseSmale.isIso_twistedMorseCochainComplexMap_iff (η : L ⟶ K) :
    IsIso (h.twistedMorseCochainComplexMap hf 𝔬 hδL hδK η) ↔
      ∀ q : criticalPoints 𝓘(ℝ, E) f,
        Function.Bijective (η.app (FundamentalGroupoid.mk (q : M))).hom := by
  have key (i : ℤ) : IsIso ((h.twistedMorseCochainComplexMap hf 𝔬 hδL hδK η).f i) ↔
      ∀ q : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = i →
        Function.Bijective (η.app (FundamentalGroupoid.mk (q : M))).hom := by
    rw [ConcreteCategory.isIso_iff_bijective]
    -- Read through `twistedMorseCochainComplexXEquiv`, the component of degree `i` is the
    -- restriction of `LinearMap.piMap` to the families supported on the critical points of
    -- index `i`.
    have hcomp : ⇑(twistedMorseCochainComplexXEquiv hf hδK i) ∘
          ⇑((h.twistedMorseCochainComplexMap hf 𝔬 hδL hδK η).f i).hom ∘
            ⇑(twistedMorseCochainComplexXEquiv hf hδL i).symm =
        ⇑((LinearMap.piMap fun q : criticalPoints 𝓘(ℝ, E) f ↦
          (η.app (FundamentalGroupoid.mk (q : M))).hom).restrict
            fun _ ↦ piMap_mem_piDegreePiece _) :=
      funext fun a ↦ Subtype.ext <| funext fun q ↦ by
        rw [Function.comp_apply, Function.comp_apply,
          twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexMap_f,
          LinearEquiv.apply_symm_apply]
        -- `twistedMorseCochainGrading` is `piDegreePiece` by definition, but the restriction is
        -- stated on the latter, so `LinearMap.coe_restrict_apply` does not rewrite here.
        rfl
    refine ((twistedMorseCochainComplexXEquiv hf hδK i).bijective.of_comp_iff' _).symm.trans
      ((Function.Bijective.of_comp_iff _
        (twistedMorseCochainComplexXEquiv hf hδL i).symm.bijective).symm.trans ?_)
    rw [Function.comp_assoc, hcomp]
    exact bijective_restrict_piMap_piDegreePiece_iff _
  constructor
  · intro _ q
    exact (key _).1 inferInstance q rfl
  · intro hη
    have (i : ℤ) : IsIso ((h.twistedMorseCochainComplexMap hf 𝔬 hδL hδK η).f i) :=
      (key i).2 fun q _ ↦ hη q
    exact HomologicalComplex.Hom.isIso_of_components _

end Functoriality

/-! ### Restricting forms on the Morse chains to the fibres -/

section DualRestriction

variable {R : Type u} [CommRing R] {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  (L : LocalCoefficientSystem.{u, uM, w} R (TopCat.of M))

open scoped Classical in
/-- **The restrictions of a form on the Morse chains to the fibres.** The value at a critical point
`q` of the family associated with a form `α` on the term of degree `-i` of the Morse complex of `f`
with coefficients in `L`, the chains supported on the critical points of index `i`, is the
restriction `v ↦ α v` of `α` to the fibre of `L` at `q`, where `v` is read as a chain supported at
`q`. It vanishes unless `q` has index `i`
(`IsMorseSmale.twistedMorseDualRestriction_apply_eq_zero`). -/
noncomputable def IsMorseSmale.twistedMorseDualRestriction (i : ℤ) :
    Module.Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i)) →ₗ[R]
      ((q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M)))) :=
  LinearMap.pi fun q ↦ (h.twistedMorseComplexOfChains hf 𝔬 L (-i) ∘ₗ
    LinearMap.single R (fun p : criticalPoints 𝓘(ℝ, E) f ↦ L.obj (FundamentalGroupoid.mk (p : M)))
      q).dualMap

variable {h hf 𝔬 L}

/-- The restriction at `q` of a form `α` on the chains of index `i`, evaluated at an element `v` of
the fibre of `L` at `q`, is `α` evaluated at `v` read as a chain supported at `q`. -/
@[simp]
theorem IsMorseSmale.twistedMorseDualRestriction_apply_apply
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (i : ℤ)
    (α : Module.Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) (q : criticalPoints 𝓘(ℝ, E) f)
    (v : L.obj (FundamentalGroupoid.mk (q : M))) :
    h.twistedMorseDualRestriction hf 𝔬 L i α q v =
      α (h.twistedMorseComplexOfChains hf 𝔬 L (-i) (Pi.single q v)) := by
  -- `twistedMorseDualRestriction` uses the classical `DecidableEq` instance.
  obtain rfl : ‹DecidableEq (criticalPoints 𝓘(ℝ, E) f)› =
      @Subtype.instDecidableEq _ _ fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- Pairing the restrictions of a form `α` on the chains of index `i` with a chain `x` evaluates `α`
on the part of `x` of index `i`. -/
theorem IsMorseSmale.twistedMorseDualPairing_twistedMorseDualRestriction (i : ℤ)
    (α : Module.Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i)))
    (x : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) :
    twistedMorseDualPairing (h.twistedMorseDualRestriction hf 𝔬 L i α) x =
      α (h.twistedMorseComplexOfChains hf 𝔬 L (-i) x) := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  rw [twistedMorseDualPairing_def, finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun q _ ↦
    h.twistedMorseDualRestriction_apply_apply i α q (x q)).trans ?_
  rw [← map_sum, ← map_sum, Finset.univ_sum_single x]

/-- The restriction of a form on the chains of index `i` vanishes at the critical points of other
indices. -/
theorem IsMorseSmale.twistedMorseDualRestriction_apply_eq_zero {i : ℤ}
    (α : Module.Dual R ((h.twistedMorseComplex hf 𝔬 L).X (-i))) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) ≠ i) :
    h.twistedMorseDualRestriction hf 𝔬 L i α q = 0 := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  rw [twistedMorseDualRestriction_apply_apply, h.twistedMorseComplexOfChains_single_of_ne
    (by omega), map_zero, LinearMap.zero_apply]

/-- A form on the chains of index `i` is determined by its restrictions to the fibres. -/
theorem IsMorseSmale.twistedMorseDualRestriction_injective (i : ℤ) :
    Function.Injective (h.twistedMorseDualRestriction hf 𝔬 L i) := by
  intro α β hαβ
  refine LinearMap.ext fun y ↦ ?_
  rw [← h.twistedMorseComplexOfChains_toChains (n := -i) y,
    ← h.twistedMorseDualPairing_twistedMorseDualRestriction,
    ← h.twistedMorseDualPairing_twistedMorseDualRestriction, hαβ]

/-- **Every family of forms supported on the critical points of index `i` is the family of
restrictions of a form on the chains of index `i`.** -/
theorem IsMorseSmale.exists_twistedMorseDualRestriction_eq {i : ℤ}
    {a : (q : criticalPoints 𝓘(ℝ, E) f) → Module.Dual R (L.obj (FundamentalGroupoid.mk (q : M)))}
    (ha : a ∈ twistedMorseCochainGrading f L.dual i) :
    ∃ α, h.twistedMorseDualRestriction hf 𝔬 L i α = a := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  -- The form pairing a chain of index `i` with `a`.
  refine ⟨∑ r : criticalPoints 𝓘(ℝ, E) f,
    a r ∘ₗ (LinearMap.proj r ∘ₗ h.twistedMorseComplexToChains hf 𝔬 L (-i)),
    funext fun q ↦ LinearMap.ext fun v ↦ ?_⟩
  rw [twistedMorseDualRestriction_apply_apply]
  by_cases hq : (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = i
  · -- Only the term of `q` survives.
    rw [LinearMap.sum_apply, Finset.sum_eq_single q]
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply,
        h.twistedMorseComplexToChains_ofChains, homogeneousComponent_twistedMorseGrading_apply,
        hq, neg_neg, ↓reduceIte, Pi.single_eq_same]
    · intro r _ hr
      simp only [LinearMap.comp_apply, LinearMap.proj_apply,
        h.twistedMorseComplexToChains_ofChains, homogeneousComponent_twistedMorseGrading_apply]
      split_ifs <;> simp [Pi.single_eq_of_ne hr]
    · simp
  · -- Both sides vanish: `v` lies off the chains of index `i`, and `a` vanishes at `q`.
    rw [h.twistedMorseComplexOfChains_single_of_ne (by omega), map_zero]
    exact (LinearMap.congr_fun (mem_twistedMorseCochainGrading_iff.1 ha q hq) v).symm

end DualRestriction

/-! ### Duality with a matching boundary of `-f` -/

section Comparison

variable {S : Type u} [Ring S] {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {𝔬' : MorseOrientation (-f) (-X)} (hf : IsMorse 𝓘(ℝ, E) f)
  {L N : LocalCoefficientSystem.{u, uM, w} S (TopCat.of M)}
  -- The local system `N` on `M`, with fibres at the critical points identified with those of `L`
  -- by `e`, and the hypothesis `htr` that under these identifications the boundary of `-f` with
  -- coefficients in `N` is the coboundary of `f` with values in `L`, up to the sign
  -- `(-1) ^ ind_f p`.
  (e : ∀ q : criticalPoints 𝓘(ℝ, E) (-f),
    N.obj (FundamentalGroupoid.mk (q : M)) ≃ₗ[S] L.obj (FundamentalGroupoid.mk (q : M)))
  (htr : ∀ c p, e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, hX.twistedMorseCoboundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg q)
          (Set.equivOfEq criticalPoints_neg p) (e q (c q)))

include htr in
/-- The comparison hypothesis, for a chain `c` of `-f` read through `e` as a cochain `a` of `f`. -/
private theorem apply_twistedMorseBoundary_neg_of_forall_eq
    {c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))}
    {a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (ha : ∀ q, e q (c q) = a (Set.equivOfEq criticalPoints_neg q))
    (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        hX.twistedMorseCoboundary 𝔬 L hf a (Set.equivOfEq criticalPoints_neg p) := by
  rw [htr, twistedMorseCoboundary_apply,
    ← finsum_comp_equiv (Set.equivOfEq (criticalPoints_neg (I := 𝓘(ℝ, E)) (f := f)))]
  exact congrArg _ (finsum_congr fun q ↦ congrArg _ (ha q))

include htr in
/-- **`δ² = 0` exactly when `∂² = 0` for a matching boundary of `-f`.** If, under identifications
`e` of the fibres of `N` at the critical points with those of `L`, the boundary of `-f` with
coefficients in `N` is the coboundary of `f` with values in `L` up to the sign `(-1) ^ ind_f p`,
then the coboundary of `f` squares to zero exactly when the boundary of `-f` does. -/
theorem twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff :
    hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0 ↔
      (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg ∘ₗ
        (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg = 0 := by
  -- The parity sign `σ`, which anticommutes with the coboundary and squares to one.
  let σ : ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
    fun a p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • a p
  -- If `c` reads as `a`, then `∂ c` reads as `σ (δ a)` and `∂ (∂ c)` as `-δ (δ a)`, up to `σ`.
  have key : ∀ c a, (∀ q, e q (c q) = a (Set.equivOfEq criticalPoints_neg q)) → ∀ p,
      e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg
        ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c) p) =
        -hX.twistedMorseCoboundary 𝔬 L hf (hX.twistedMorseCoboundary 𝔬 L hf a)
          (Set.equivOfEq criticalPoints_neg p) := by
    intro c a ha p
    have hb := apply_twistedMorseBoundary_neg_of_forall_eq hf e htr ha
    -- The index of `p` for `f` is the index of the same point read as a critical point of `f`.
    have hp : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg p : M) =
        manifoldMorseIndex 𝓘(ℝ, E) f p := rfl
    rw [apply_twistedMorseBoundary_neg_of_forall_eq hf e htr (a := σ
      (hX.twistedMorseCoboundary 𝔬 L hf a)) hb p, twistedMorseCoboundary_neg_one_pow_smul, hp,
      smul_neg, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  constructor
  · intro hδ
    refine LinearMap.ext fun c ↦ funext fun p ↦ (e p).injective ?_
    -- `c` reads as the cochain whose value at `p` is `e p (c p)`; the fibres at a critical point
    -- of `-f` and at the same point read as a critical point of `f` agree only after unfolding,
    -- so the steps are chained by `Eq.trans` rather than `rw`.
    refine (key c (fun p ↦ e ((Set.equivOfEq criticalPoints_neg).symm p)
      (c ((Set.equivOfEq criticalPoints_neg).symm p))) (fun q ↦ rfl) p).trans ?_
    exact (neg_eq_zero.2 (congrFun (LinearMap.congr_fun hδ _) _)).trans (map_zero (e p)).symm
  · intro hsq
    refine LinearMap.ext fun a ↦ funext fun p ↦ ?_
    obtain ⟨p, rfl⟩ := (Set.equivOfEq (criticalPoints_neg (I := 𝓘(ℝ, E)) (f := f))).surjective p
    have h := key (fun q ↦ (e q).symm (a (Set.equivOfEq criticalPoints_neg q))) a
      (fun q ↦ LinearEquiv.apply_symm_apply _ _) p
    rw [← LinearMap.comp_apply, hsq, LinearMap.zero_apply, Pi.zero_apply, map_zero] at h
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
    exact neg_eq_zero.1 h.symm

/-- **A cochain of `f` read as a chain of `-f`.** The value at a critical point `q` of the chain
associated with a cochain `a` of `f` with values in `L` is the element of the fibre of `N` at `q`
corresponding under `e q` to `(-1) ^ ((ind_f q + 1).choose 2) • a q`. -/
noncomputable def twistedMorseCochainToNegChain :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[S]
      ((q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) :=
  LinearMap.pi fun q ↦ ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) •
    ((e q).symm.toLinearMap ∘ₗ LinearMap.proj (Set.equivOfEq criticalPoints_neg q))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Under `e q`, the value at `q` of the chain of `-f` associated with a cochain `a` of `f` is
`(-1) ^ ((ind_f q + 1).choose 2) • a q`. -/
@[simp]
theorem apply_twistedMorseCochainToNegChain_apply
    (a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    (q : criticalPoints 𝓘(ℝ, E) (-f)) :
    e q (twistedMorseCochainToNegChain e a q) =
      ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) •
        a (Set.equivOfEq criticalPoints_neg q) := by
  simp only [twistedMorseCochainToNegChain, LinearMap.pi_apply, LinearMap.smul_apply, map_zsmul]
  -- The composite with the projection is `(e q).symm (a q)` only after unfolding the fibres.
  exact congrArg _ (LinearEquiv.apply_symm_apply (e q) (a (Set.equivOfEq criticalPoints_neg q)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Reading cochains of `f` as chains of `-f` is injective. -/
theorem twistedMorseCochainToNegChain_injective :
    Function.Injective (twistedMorseCochainToNegChain (f := f) e) := by
  intro a b hab
  funext p
  obtain ⟨q, rfl⟩ := (Set.equivOfEq (criticalPoints_neg (I := 𝓘(ℝ, E)) (f := f))).surjective p
  -- The fibres at `q` and at `q` read as a critical point of `f` agree only after unfolding, so
  -- the steps are chained by `Eq.trans` rather than `rw`.
  have h := congrArg (((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) • ·)
    (((apply_twistedMorseCochainToNegChain_apply e a q).symm.trans
      (congrArg (e q) (congrFun hab q))).trans (apply_twistedMorseCochainToNegChain_apply e b q))
  exact (neg_one_pow_smul_neg_one_pow_smul _ _).symm.trans
    (h.trans (neg_one_pow_smul_neg_one_pow_smul _ _))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Reading cochains of `f` as chains of `-f` is surjective. -/
theorem twistedMorseCochainToNegChain_surjective :
    Function.Surjective (twistedMorseCochainToNegChain (f := f) e) := by
  intro c
  refine ⟨fun p ↦ ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p + 1).choose 2) •
    e ((Set.equivOfEq criticalPoints_neg).symm p) (c ((Set.equivOfEq criticalPoints_neg).symm p)),
    funext fun q ↦ (e q).injective ?_⟩
  exact (apply_twistedMorseCochainToNegChain_apply e _ q).trans
    (neg_one_pow_smul_neg_one_pow_smul _ _)

include hf in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The Morse indices of a critical point of `-f`, for `-f` and for `f`, add up to `n`. -/
private theorem manifoldMorseIndex_neg_add_manifoldMorseIndex_equivOfEq
    (q : criticalPoints 𝓘(ℝ, E) (-f)) :
    manifoldMorseIndex 𝓘(ℝ, E) (-f) (q : M) +
      manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q : M) =
        Module.finrank ℝ E :=
  IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (Set.equivOfEq criticalPoints_neg q).property)

include hf in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A cochain of `f` of degree `k` is read as a chain of `-f` of index `n - k`, which lies in
cohomological degree `k - n` of the Morse complex of `-f`. -/
theorem twistedMorseCochainToNegChain_mem {k j : ℤ} (hkj : k + -(Module.finrank ℝ E : ℤ) = j)
    {a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (ha : a ∈ twistedMorseCochainGrading f L k) :
    twistedMorseCochainToNegChain e a ∈ twistedMorseGrading (-f) N j := by
  rw [mem_twistedMorseGrading_iff]
  intro q hq
  have := manifoldMorseIndex_neg_add_manifoldMorseIndex_equivOfEq hf q
  have hne : (manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q : M) : ℤ) ≠ k := by
    omega
  exact (e q).injective ((apply_twistedMorseCochainToNegChain_apply e a q).trans
    (((congrArg _ ((mem_twistedMorseCochainGrading_iff.1 ha) _ hne)).trans (smul_zero _)).trans
      (map_zero _).symm))

include hf in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Every chain of `-f` of cohomological degree `k - n` is read from a cochain of `f` of degree
`k`. -/
theorem exists_twistedMorseCochainToNegChain_eq {k j : ℤ}
    (hkj : k + -(Module.finrank ℝ E : ℤ) = j)
    {c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))}
    (hc : c ∈ twistedMorseGrading (-f) N j) :
    ∃ a ∈ twistedMorseCochainGrading f L k, twistedMorseCochainToNegChain e a = c := by
  obtain ⟨a, rfl⟩ := twistedMorseCochainToNegChain_surjective e c
  refine ⟨a, ?_, rfl⟩
  rw [mem_twistedMorseCochainGrading_iff]
  intro p hp
  obtain ⟨q, rfl⟩ := (Set.equivOfEq (criticalPoints_neg (I := 𝓘(ℝ, E)) (f := f))).surjective p
  have := manifoldMorseIndex_neg_add_manifoldMorseIndex_equivOfEq hf q
  have h0 : e q (twistedMorseCochainToNegChain e a q) = 0 :=
    (congrArg (e q) ((mem_twistedMorseGrading_iff.1 hc) q (by omega))).trans (map_zero _)
  have h1 : ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2) •
      a (Set.equivOfEq criticalPoints_neg q) = 0 :=
    (apply_twistedMorseCochainToNegChain_apply e a q).symm.trans h0
  exact (neg_one_pow_smul_neg_one_pow_smul _ _).symm.trans ((congrArg _ h1).trans (smul_zero _))

/-- **The sign `(-1) ^ ((ind + 1).choose 2)` against the coboundary.** Multiplying the value of a
cochain at each critical point `q` by `(-1) ^ ((ind q + 1).choose 2)` before taking the coboundary
gives, at `p`, the coboundary multiplied by `(-1) ^ ((ind p + 1).choose 2) * (-1) ^ ind p`. -/
theorem twistedMorseCoboundary_neg_one_pow_choose_smul
    {L : LocalCoefficientSystem.{u, uM, w} S (TopCat.of M)}
    (a : (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) f) :
    ((-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p) • hX.twistedMorseCoboundary 𝔬 L hf
        (fun q ↦ (-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q + 1).choose 2 • a q) p =
      ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p + 1).choose 2) •
        hX.twistedMorseCoboundary 𝔬 L hf a p := by
  have := hf.finite_criticalPoints.to_subtype
  rw [twistedMorseCoboundary_apply, twistedMorseCoboundary_apply, smul_finsum' _ (toFinite _),
    smul_finsum' _ (toFinite _)]
  refine finsum_congr fun q ↦ ?_
  rw [map_zsmul, smul_smul]
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · -- `(-1) ^ C(m + 2, 2) * (-1) ^ (m + 1) = (-1) ^ C(m + 1, 2)` for `m = ind q`.
    rw [hpq, ← Nat.neg_one_pow_succ_choose_two_mul_neg_one_pow (manifoldMorseIndex 𝓘(ℝ, E) f q + 1),
      mul_comm, mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, mul_one]
  · rw [twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one hpq, LinearMap.zero_apply,
      smul_zero, smul_zero]

include htr in
/-- **Reading cochains of `f` as chains of `-f` commutes with the differentials.** The boundary of
`-f` with coefficients in `N` of the chain read from a cochain `a` is the chain read from the
coboundary of `a`. -/
theorem twistedMorseBoundary_neg_twistedMorseCochainToNegChain
    (a : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg (twistedMorseCochainToNegChain e a) =
      twistedMorseCochainToNegChain e (hX.twistedMorseCoboundary 𝔬 L hf a) := by
  funext q
  refine (e q).injective ?_
  rw [apply_twistedMorseBoundary_neg_of_forall_eq hf e htr (a := fun p ↦
      ((-1 : ℤ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p + 1).choose 2) • a p)
      (apply_twistedMorseCochainToNegChain_apply e a) q,
    apply_twistedMorseCochainToNegChain_apply]
  exact twistedMorseCoboundary_neg_one_pow_choose_smul hf a _

section Complex

variable (hδ : hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0)
  (hMS : hX.IsMorseSmale)

/-- A cochain of the term of degree `i` of the Morse cochain complex of `f` is read as a chain of
`-f` of cohomological degree `j`, for `i + (-n) = j`. -/
private theorem twistedMorseCochainToNegChain_comp_mem {i j : ℤ}
    (hij : i + -(Module.finrank ℝ E : ℤ) = j) (x : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X i) :
    (twistedMorseCochainToNegChain e ∘ₗ (twistedMorseCochainGrading f L i).subtype ∘ₗ
      (twistedMorseCochainComplexXEquiv hf hδ i).toLinearMap) x ∈ twistedMorseGrading (-f) N j :=
  twistedMorseCochainToNegChain_mem hf e hij (twistedMorseCochainComplexXEquiv hf hδ i x).property

variable (𝔬') in
/-- **Cochains of `f` as chains of `-f`, degreewise.** The map from the term of degree `i` of the
Morse cochain complex of `f` with values in `L` to the term of degree `j` of the Morse complex of
`-f` with coefficients in `N`: when `i + (-n) = j` it is `twistedMorseCochainToNegChain`, whose
values are supported on the critical points of index `n - i = -j` for `-f`; otherwise it is
zero. -/
noncomputable def twistedMorseCochainNegHom (i j : ℤ) :
    (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X i ⟶
      ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).X j :=
  gradedCochainComplexHomOfMem (fun i ↦ twistedMorseCochainToNegChain e ∘ₗ
      (twistedMorseCochainGrading f L i).subtype ∘ₗ
        (twistedMorseCochainComplexXEquiv hf hδ i).toLinearMap)
    (twistedMorseCochainToNegChain_comp_mem hf e hδ) i j

/-- When `i + (-n) = j`, the degreewise map `twistedMorseCochainNegHom` is
`twistedMorseCochainToNegChain`, read through `twistedMorseCochainComplexXEquiv` and
`twistedMorseComplexXEquiv`. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseCochainNegHom {i j : ℤ}
    (hij : i + -(Module.finrank ℝ E : ℤ) = j) (a : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).X i) :
    ((hMS.neg hf).twistedMorseComplexXEquiv hf.neg 𝔬' N j
        ((twistedMorseCochainNegHom 𝔬' hf e hδ hMS i j).hom a) :
        (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) =
      twistedMorseCochainToNegChain e (twistedMorseCochainComplexXEquiv hf hδ i a) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem _
    (twistedMorseCochainToNegChain_comp_mem hf e hδ) hij a

/-- Outside the degrees `i + (-n) = j`, the degreewise map `twistedMorseCochainNegHom` is zero. -/
theorem twistedMorseCochainNegHom_eq_zero {i j : ℤ} (hij : i + -(Module.finrank ℝ E : ℤ) ≠ j) :
    twistedMorseCochainNegHom 𝔬' hf e hδ hMS i j = 0 :=
  gradedCochainComplexHomOfMem_eq_zero _
    (twistedMorseCochainToNegChain_comp_mem hf e hδ) hij

include htr in
/-- **Reading cochains of `f` as chains of `-f` is a cochain map.** The degreewise maps
`twistedMorseCochainNegHom` intertwine the differential of the Morse cochain complex of `f` with
values in `L` with the differential of the Morse complex of `-f` with coefficients in `N`. -/
theorem d_comp_twistedMorseCochainNegHom {i i' j j' : ℤ} (hi : i + 1 = i') (hj : j + 1 = j') :
    (hX.twistedMorseCochainComplex 𝔬 L hf hδ).d i i' ≫
        twistedMorseCochainNegHom 𝔬' hf e hδ hMS i' j' =
      twistedMorseCochainNegHom 𝔬' hf e hδ hMS i j ≫
        ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).d j j' :=
  d_comp_gradedCochainComplexHomOfMem _ (twistedMorseCochainToNegChain_comp_mem hf e hδ)
    (fun i a ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
      rw [twistedMorseCochainComplexXEquiv_d_of_add_one_eq hf hδ rfl,
        twistedMorseBoundary_neg_twistedMorseCochainToNegChain hf e htr]) hi hj

/-- **Cochains of `f` and chains of `-f` agree in complementary degrees.** When `i + (-n) = j`,
the degreewise map `twistedMorseCochainNegHom` is an isomorphism. -/
theorem isIso_twistedMorseCochainNegHom {i j : ℤ} (hij : i + -(Module.finrank ℝ E : ℤ) = j) :
    IsIso (twistedMorseCochainNegHom 𝔬' hf e hδ hMS i j) :=
  isIso_gradedCochainComplexHomOfMem _ (twistedMorseCochainToNegChain_comp_mem hf e hδ)
    (fun i ↦ (twistedMorseCochainToNegChain_injective e).comp
      (Subtype.val_injective.comp (twistedMorseCochainComplexXEquiv hf hδ i).injective))
    (fun hij c hc ↦ by
      obtain ⟨a, ha, hac⟩ := exists_twistedMorseCochainToNegChain_eq hf e hij hc
      exact ⟨(twistedMorseCochainComplexXEquiv hf hδ _).symm ⟨a, ha⟩, by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          Submodule.subtype_apply, hac]⟩)
    hij

/-- **Duality for a matching boundary of `-f`.** If, under identifications `e` of the fibres of
`N` at the critical points with those of `L`, the boundary of `-f` with coefficients in `N` is the
coboundary of `f` with values in `L` up to the sign `(-1) ^ ind_f p`, then for `i + k = n` the
cohomology in degree `i` of the Morse cochain complex of `f` with values in `L` is isomorphic to the
Morse homology of `-f` with coefficients in `N` in degree `k`, the cohomology of its Morse complex
in degree `-k`. The cochain complex of `f` takes the hypothesis `hδ : δ² = 0`; the Morse complex of
`-f` is the Morse–Smale complex of `-X`, whose boundary squares to zero unconditionally. -/
noncomputable def twistedMorseCochainCohomologyEquivNegHomology {i k : ℤ}
    (hik : i + k = Module.finrank ℝ E) :
    (hX.twistedMorseCochainComplex 𝔬 L hf hδ).homology i ≃ₗ[S]
      ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).homology (-k) :=
  (CochainComplex.homologyIsoOfOffsetInt _ _ (twistedMorseCochainNegHom 𝔬' hf e hδ hMS)
    (d_comp_twistedMorseCochainNegHom hf e htr hδ hMS)
    (fun _ _ ↦ isIso_twistedMorseCochainNegHom hf e hδ hMS) (by omega)).toLinearEquiv

/-- **Duality for a matching boundary of `-f` on classes.** For `i + k = n`, the identification
`twistedMorseCochainCohomologyEquivNegHomology` sends the class of a cocycle `a` to the class of the
cycle of `-f` read off from `a` by `twistedMorseCochainNegHom`. -/
theorem twistedMorseCochainCohomologyEquivNegHomology_homologyπ {i k : ℤ}
    (hik : i + k = Module.finrank ℝ E)
    (x : (hX.twistedMorseCochainComplex 𝔬 L hf hδ).cycles i) :
    twistedMorseCochainCohomologyEquivNegHomology hf e htr hδ hMS hik
        ((hX.twistedMorseCochainComplex 𝔬 L hf hδ).homologyπ i x) =
      ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).homologyπ (-k)
        (((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).liftCycles
          ((hX.twistedMorseCochainComplex 𝔬 L hf hδ).iCycles i ≫
            twistedMorseCochainNegHom 𝔬' hf e hδ hMS i (-k))
          (-k + 1) (by simp)
          (by rw [Category.assoc, ← d_comp_twistedMorseCochainNegHom hf e htr hδ hMS rfl rfl,
            HomologicalComplex.iCycles_d_assoc, zero_comp]) x) := by
  rw [twistedMorseCochainCohomologyEquivNegHomology, Iso.toLinearEquiv_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfOffsetInt_hom
    _ _ _ _ _ _) x

end Complex

end Comparison

/-! ### Duality with coefficients in `L ⊗ o(TM)` -/

section TensorSign

open MonoidalCategory

variable {hX : IsAdaptedPseudoGradient f X} (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
  (o' : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) (-f) p)))
  {S : Type (max uM uE)} [CommRing S]
  (L : LocalCoefficientSystem.{max uM uE, uM, max uM uE} S (TopCat.of M))

/-- **The Morse boundary of `-f` with coefficients in `L ⊗ o(TM)`.** Let `L` be a local system on
`M` and `o(TM)` the orientation local system of `M`. Orient `T_p M`, at each critical point `p`,
by `𝔬.orientation p` followed by `o' p` (`criticalOrientation`), and read the fibre of
`L ⊗ o(TM)` at `p` as the fibre of `L` by evaluation at this orientation
(`TauCeti.VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv`). Then the component from
`q` to `p` of the Morse boundary of `-f`, for the orientation data `𝔬.neg hf o'` and with
coefficients in `L ⊗ o(TM)`, is `(-1) ^ ind_f p` times the component from `q` to `p` of the
coboundary of `f` with values in `L`. No orientation of `M` is assumed: the transport of `o(TM)`
along each trajectory cancels the twist in its sign
(`neg_trajectorySign_eq_ite_orientationTransport`). -/
theorem IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg
    (hMS : hX.IsMorseSmale) (q p : criticalPoints 𝓘(ℝ, E) (-f))
    (c : (L ⊗ VectorBundleOrientationCover.signLocalSystem E
      (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E))).obj
        (FundamentalGroupoid.mk (q : M))) :
    VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L
        (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
          (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
            (Set.equivOfEq criticalPoints_neg p).property)
          (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
        ((hX.neg hf).twistedMorseBoundaryMap (𝔬.neg hf o')
          (L ⊗ VectorBundleOrientationCover.signLocalSystem E
            (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin _)) q p c) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        hX.twistedMorseCoboundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg q)
          (Set.equivOfEq criticalPoints_neg p)
          (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L
            (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q))
              hf (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg q).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c) := by
  have hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p :=
    hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (Set.equivOfEq criticalPoints_neg p).property
  have hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q :=
    hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (Set.equivOfEq criticalPoints_neg q).property
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have hqp := hp.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one hq hpq
    have hpq' : manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg p) =
        manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) + 1 := hpq
    have := (hMS.finite_morseTrajectorySlice hf hpq').to_subtype
    have := Fintype.ofFinite (hX.morseTrajectorySlice (Set.equivOfEq criticalPoints_neg p)
      (Set.equivOfEq criticalPoints_neg q))
    rw [twistedMorseBoundaryMap_neg_eq_sum hf _ hqp,
      twistedMorseCoboundaryMap_of_morseIndex_eq_add_one hpq', finsum_eq_sum_of_fintype,
      LinearMap.sum_apply, LinearMap.sum_apply]
    refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
      Finset.smul_sum.symm)
    -- Along each trajectory, the reversed path of `X` is the path of `-X`, and the twist of
    -- `o(TM)` cancels the twist in the sign.
    have hy := hX.mem_morseTrajectorySlice.1 y.property
    have hP := hX.neg_trajectoryPathClass hf y
      ⟨y, (Set.ext_iff.1 (hX.neg_morseTrajectorySlice hf p q) y).2 y.property⟩ rfl
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap]
    -- The fibres are read at the points `Set.equivOfEq criticalPoints_neg p` of `f` and `p` of
    -- `-f`, equal only after unfolding, so each step is applied by `Eq.trans` rather than `rw`.
    refine (map_zsmul _ _ _).trans ?_
    refine (trajectorySign_smul_tensorSignLocalSystemFiberEquiv_transport 𝔬 hf o' L hMS q p
      hpq' hqp ⟨hy.1, hy.2.1⟩ _ (hP.trans (by
        rw [trajectoryPathClass_def]
        exact (Path.Homotopic.Quotient.mk_symm _).symm)) c).trans ?_
    -- The two sides agree after unfolding the critical points of `-f` as those of `f`.
    rw [hP, mul_smul]
    rfl
  · rw [twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one
        (hp.manifoldMorseIndex_neg_ne_add_one_of_ne_add_one hq hpq),
      twistedMorseCoboundaryMap_of_not_morseIndex_eq_add_one
        (q := Set.equivOfEq criticalPoints_neg q) (p := Set.equivOfEq criticalPoints_neg p) hpq,
      LinearMap.zero_apply, LinearMap.zero_apply]
    exact (map_zero _).trans (smul_zero _).symm

/-- **The Morse boundary of `-f` with coefficients in `L ⊗ o(TM)` is the signed coboundary.**
Reading the fibres of `L ⊗ o(TM)` at the critical points as those of `L` by evaluation at the
orientations given by `𝔬` and `o'`, the `p`-component of the twisted Morse boundary of `-f` of a
chain `c` is `(-1) ^ ind_f p` times the sum over the critical points `q` of the components of the
coboundary of `f` with values in `L` from `q` to `p` applied to `c q`. -/
theorem IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_apply
    (hMS : hX.IsMorseSmale)
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → (L ⊗ VectorBundleOrientationCover.signLocalSystem
      E (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E))).obj
        (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L
        (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
          (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
            (Set.equivOfEq criticalPoints_neg p).property)
          (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
        ((hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
          (L ⊗ VectorBundleOrientationCover.signLocalSystem E
            (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin _)) hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, hX.twistedMorseCoboundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg q)
          (Set.equivOfEq criticalPoints_neg p)
          (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L
            (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q))
              hf (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg q).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) (c q)) := by
  have := hf.neg.finite_criticalPoints.to_subtype
  rw [twistedMorseBoundary_apply]
  exact (map_finsum _ (Set.toFinite _)).trans ((finsum_congr fun q ↦
    hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg 𝔬 hf o' L q p (c q)).trans
      (smul_finsum' _ (Set.toFinite _)).symm)

/-- **The Morse boundary of `-f` with coefficients in `L^∨ ⊗ o(TM)`.** Let `L^∨` be the dual of a
local system `L` on `M`. Reading the fibres of `L^∨ ⊗ o(TM)` at the critical points as those of
`L^∨` as in `IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg`, the
component from `q` to `p` of the Morse boundary of `-f`, for the orientation data `𝔬.neg hf o'` and
with coefficients in `L^∨ ⊗ o(TM)`, is `(-1) ^ ind_f p` times the dual map of the component from
`p` to `q` of the Morse boundary of `f` with coefficients in `L`. No orientation of `M` is assumed.
This is the case `L^∨` of the comparison with the coboundary, since the coboundary with values in
`L^∨` is the transpose of the boundary with coefficients in `L`
(`IsMorseSmale.twistedMorseCoboundaryMap_dual`). -/
theorem IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual
    (hMS : hX.IsMorseSmale) (q p : criticalPoints 𝓘(ℝ, E) (-f))
    (c : (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem E
      (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E))).obj
        (FundamentalGroupoid.mk (q : M))) :
    VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L.dual
        (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
          (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
            (Set.equivOfEq criticalPoints_neg p).property)
          (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
        ((hX.neg hf).twistedMorseBoundaryMap (𝔬.neg hf o')
          (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem E
            (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin _)) q p c) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)).dualMap
          (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L.dual
            (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q))
              hf (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg q).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) c) :=
  (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg 𝔬 hf o' L.dual q p c).trans
    (congrArg (_ • ·) (LinearMap.congr_fun (hMS.twistedMorseCoboundaryMap_dual 𝔬 hf L _ _) _))

/-- **The Morse boundary of `-f` with coefficients in `L^∨ ⊗ o(TM)` is the signed transpose.**
Reading the fibres of `L^∨ ⊗ o(TM)` at the critical points as those of `L^∨` by evaluation at the
orientations given by `𝔬` and `o'`, the `p`-component of the twisted Morse boundary of `-f` of a
chain `c` is `(-1) ^ ind_f p` times the sum over the critical points `q` of the forms `c q`
composed with the components of the twisted Morse boundary of `f` with coefficients in `L` from
`p` to `q`. -/
theorem IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply
    (hMS : hX.IsMorseSmale)
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem
      E (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E))).obj
        (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) (-f)) :
    VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L.dual
        (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg p)) hf
          (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
            (Set.equivOfEq criticalPoints_neg p).property)
          (𝔬.orientation (Set.equivOfEq criticalPoints_neg p)) (o' p))
        ((hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
          (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem E
            (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin _)) hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)).dualMap
          (VectorBundleOrientationCover.tensorSignLocalSystemFiberEquiv (Fintype.card_fin _) L.dual
            (hX.criticalOrientation (𝔬.coord_mfderiv_chart (Set.equivOfEq criticalPoints_neg q))
              hf (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
                (Set.equivOfEq criticalPoints_neg q).property)
              (𝔬.orientation (Set.equivOfEq criticalPoints_neg q)) (o' q)) (c q)) := by
  have := hf.neg.finite_criticalPoints.to_subtype
  rw [twistedMorseBoundary_apply]
  exact (map_finsum _ (Set.toFinite _)).trans ((finsum_congr fun q ↦
    hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundaryMap_neg_dual 𝔬 hf o' L q p (c q)).trans
      (smul_finsum' _ (Set.toFinite _)).symm)

variable (hMS : hX.IsMorseSmale)

include hMS in
/-- **`δ² = 0` with values in `L` exactly when `∂² = 0` for `-f` with coefficients in
`L ⊗ o(TM)`.** No orientation of `M` is assumed. -/
theorem IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign :
    hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0 ↔
      (hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
          (L ⊗ VectorBundleOrientationCover.signLocalSystem E
            (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E))) hf.neg ∘ₗ
        (hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
          (L ⊗ VectorBundleOrientationCover.signLocalSystem E
            (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E)))
            hf.neg = 0 :=
  twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff hf _
    (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_apply 𝔬 hf o' L)

include hMS in
/-- **`δ² = 0` with values in a local system.** The Morse coboundary of `f` with values in `L`
squares to zero. No orientation of `M` is assumed: for any orientations of the negated Morse charts,
it does exactly when the boundary of `-f` with coefficients in `L ⊗ o(TM)` does
(`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign`), which
it does, `-X` being Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`). -/
theorem IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary :
    hX.twistedMorseCoboundary 𝔬 L hf ∘ₗ hX.twistedMorseCoboundary 𝔬 L hf = 0 :=
  (hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary_eq_zero_iff_tensorSign 𝔬 hf
    (fun _ ↦ MorseChart.negativeOrientation _) L).2
    ((hMS.neg hf).twistedMorseBoundary_comp_twistedMorseBoundary hf.neg _ _)

/-- **Poincaré duality with values in a local system.** On a compact manifold of dimension `n`, not
assumed orientable, for `i + k = n`, the cohomology in degree `i` of the Morse cochain complex of
`f` with values in `L` is isomorphic to the Morse homology of `-f`, for the pseudo-gradient `-X`
and the orientation data `𝔬.neg hf o'`, with coefficients in `L ⊗ o(TM)` in degree `k`. The
coboundary of `f` squares to zero
(`IsMorseSmale.twistedMorseCoboundary_comp_twistedMorseCoboundary`). -/
noncomputable def IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology {i k : ℤ}
    (hik : i + k = Module.finrank ℝ E) :
    (hX.twistedMorseCochainComplex 𝔬 L hf
        (hMS.twistedMorseCoboundary_comp_twistedMorseCoboundary 𝔬 hf L)).homology i ≃ₗ[S]
      ((hMS.neg hf).twistedMorseComplex hf.neg (𝔬.neg hf o')
        (L ⊗ VectorBundleOrientationCover.signLocalSystem E
          (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (Module.finrank ℝ E)))).homology
        (-k) :=
  twistedMorseCochainCohomologyEquivNegHomology hf _
    (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_apply 𝔬 hf o' L) _ hMS hik

/-- Poincaré duality with values in `L` is `twistedMorseCochainCohomologyEquivNegHomology` for the
fibre identifications `tensorSignLocalSystemFiberEquiv` of `L ⊗ o(TM)` with `L` at the critical
points; it is computed on classes by `twistedMorseCochainCohomologyEquivNegHomology_homologyπ`. -/
theorem IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology_def {i k : ℤ}
    (hik : i + k = Module.finrank ℝ E) :
    hMS.twistedMorseCochainCohomologyEquivNegTensorSignHomology 𝔬 hf o' L hik =
      twistedMorseCochainCohomologyEquivNegHomology hf _
        (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_apply 𝔬 hf o' L) _ hMS
        hik := by
  rw [IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology]

end TensorSign

end IsAdaptedPseudoGradient

end TauCeti
