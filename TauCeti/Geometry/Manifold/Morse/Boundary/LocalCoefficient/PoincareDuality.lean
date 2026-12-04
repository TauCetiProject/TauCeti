/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.HomologyIsoOfScMap
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationSystem
public import TauCeti.Geometry.Manifold.Morse.Boundary.TwistedDual

/-!
# Poincaré duality for Morse homology with local coefficients

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
Morse–Smale pseudo-gradient adapted to `f` with orientation data `𝔬` for its unstable manifolds,
and `L` a local coefficient system of modules over a commutative ring `S` on `M`. The Morse
complex of `f` with coefficients in `L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`) is
written in the cohomological grading `C^{-k} = C_k`, under the hypothesis `hsq` that its boundary
squares to zero. Its dual `Hom_S(C_*(f; L), S)` (`CochainComplex.linearDual`) has the forms on
`C_i(f; L)` in degree `i`; its cohomology is the Morse cohomology of `f` with coefficients in `L`.
This file identifies it with the Morse homology of `-f`, the Morse-theoretic form of Poincaré
duality with local coefficients.

On the level of boundaries this identification is already on record: for orientation data `𝔬'`
of `-X`, the Morse boundary of `-f` with coefficients in `L^∨ ⊗ o(TM)`, where `o(TM)` is the
orientation local system of `M`, is the signed transpose of the Morse boundary of `f` with
coefficients in `L`
(`IsMorseSmale.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply`), and on an
oriented manifold the same holds for `L^∨` with the dual orientation data
(`IsMorseSmale.twistedMorseBoundary_dual_apply`). Here these identities become isomorphisms of
(co)homology. The argument only uses the shape of these identities, so it is carried out for any
local system `N` with identifications `e q` of its fibres at the critical points with the dual
fibres of `L`, under which the boundary of `-f` with coefficients in `N` is the transpose of the
boundary of `f` with coefficients in `L` up to the sign `(-1) ^ ind_f p`:

* **`∂² = 0` for `-f`.** The boundary of `-f` with coefficients in `N` then squares to zero
  whenever the boundary of `f` with coefficients in `L` does
  (`twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_dual`).
* **Forms as chains of `-f`.** A form `α` on the chains of `f` of index `i` gives the chain of
  `-f` whose value at `q` corresponds under `e q` to the restriction of `α` to the fibre of `L` at
  `q` (`twistedMorseDualToNegChain`). It is supported on the critical points of index `n - i` for
  `-f`, and every such chain arises from exactly one form. The boundary of `-f` corresponds to the
  differential `α ↦ (-1) ^ (i + 1) α ∘ ∂` of the dual complex
  (`twistedMorseBoundary_neg_twistedMorseDualToNegChain`); no further sign is needed, since the
  sign `(-1) ^ ind_f p` of the transposition and the sign of the dual differential agree.
* **Poincaré duality.** Hence for `i + k = n` the cohomology of the dual complex in degree `i` is
  the homology of the Morse complex of `-f` with coefficients in `N` in degree `k`, its cohomology
  in degree `-k` (`twistedMorseCohomologyEquivNegHomology`).

The two instances are, on any compact manifold, `N = L^∨ ⊗ o(TM)`
(`IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology`), and on an oriented one
`N = L^∨` (`IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology`). They are the
local-coefficient counterparts of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyEquivNegSignLocalSystemHomology`
and `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyEquivNegHomology`, which
start from the integral Morse cochains `Hom_ℤ(CM_*(f; ℤ), R)` rather than from the dual of the
Morse complex with coefficients in `L`; the comparison of the two cochain models for constant
coefficients is not treated here. The coefficient ring and the fibres of `L` are taken in the
universe of `M` and its model space, so that both complexes are complexes of `S`-modules in one
category.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_dual`: `∂² = 0` passes to the
  transposed boundary of `-f`.
* `twistedMorseDualToNegChain`: a form on the chains of `f` of index `i` read as a chain of `-f`.
* `twistedMorseLinearDualHom`: the degreewise maps from the dual complex to the Morse complex of
  `-f`; `isIso_twistedMorseLinearDualHom`: they are isomorphisms in complementary degrees.
* `twistedMorseCohomologyEquivNegHomology`: Poincaré duality for a transposed boundary;
  `twistedMorseCohomologyEquivNegHomology_homologyπ` computes it on the class of a cocycle.
* `IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology`: Poincaré duality with
  coefficients in `L` and `L^∨ ⊗ o(TM)`, with no orientation of `M`.
* `IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology`: Poincaré duality with coefficients in
  `L` and `L^∨` on an oriented manifold.

The lemmas `IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology_def` and
`IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology_def` identify the last two with
`twistedMorseCohomologyEquivNegHomology`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` is the dual complex,
  and Poincaré duality).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (Poincaré duality with
  local coefficients).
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

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X} (hf : IsMorse 𝓘(ℝ, E) f)
  {S : Type (max uM uE)} [CommRing S]
  {L : LocalCoefficientSystem.{max uM uE, uM, max uM uE} S (TopCat.of M)}

/-! ### A transposed boundary of `-f` -/

section Transpose

-- The local system `N` on `M`, with fibres at the critical points identified with the dual fibres
-- of `L` by `e`, and the hypothesis `htr` that under these identifications the boundary of `-f`
-- with coefficients in `N` is the signed transpose of the boundary of `f` with coefficients in `L`.
variable {𝔬' : MorseOrientation (-f) (-X)}
  {N : LocalCoefficientSystem.{max uM uE, uM, max uM uE} S (TopCat.of M)}
  (e : ∀ q : criticalPoints 𝓘(ℝ, E) (-f),
    N.obj (FundamentalGroupoid.mk (q : M)) ≃ₗ[S] Dual S (L.obj (FundamentalGroupoid.mk (q : M))))
  (htr : ∀ c p, e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)).dualMap (e q (c q)))

include htr in
/-- The transposition hypothesis, evaluated at an element of the fibre of `L`. -/
private theorem apply_twistedMorseBoundary_neg_apply_of_dual [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))
    (p : criticalPoints 𝓘(ℝ, E) (-f)) (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) a =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ q, e q (c q) (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q) a) := by
  have key (V : ModuleCat.{max uM uE} S) (s : ℤ) (φ : criticalPoints 𝓘(ℝ, E) (-f) → Dual S V)
      (v : V) : (s • ∑ᶠ q, φ q) v = s • ∑ q, φ q v := by
    rw [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [htr]
  exact key _ _ _ _

/-- The pairing of a chain `c` of `-f` with coefficients in `N` with a chain `x` of `f` with
coefficients in `L`: the sum over the critical points `q` of the forms `e q (c q)` evaluated at
`x q`. -/
private noncomputable def chainPairing
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) : S :=
  ∑ᶠ q, e q (c q) (x (Set.equivOfEq criticalPoints_neg q))

include htr in
/-- **The boundary of `-f` is adjoint to the boundary of `f`**, up to the parity sign: pairing
`∂ c` with `x` is pairing `c` with `∂ (σ x)`, where `σ` multiplies the value at `p` by
`(-1) ^ ind_f p`. -/
private theorem chainPairing_twistedMorseBoundary_neg
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    chainPairing e ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c) x =
      chainPairing e c (hX.twistedMorseBoundary 𝔬 L hf
        fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • x p) := by
  have := hf.finite_criticalPoints.to_subtype
  have := hf.neg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) (-f))
  have key (V : criticalPoints 𝓘(ℝ, E) (-f) → ModuleCat.{max uM uE} S) (φ : ∀ q, Dual S (V q))
      (D : ∀ p q, V p →ₗ[S] V q) (y : ∀ p, V p) (s : criticalPoints 𝓘(ℝ, E) (-f) → ℤ) :
      ∑ p, s p • ∑ q, φ q (D p q (y p)) = ∑ q, φ q (∑ p, D p q (s p • y p)) := by
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    exact Finset.sum_comm
  rw [chainPairing, chainPairing, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun p _ ↦
    apply_twistedMorseBoundary_neg_apply_of_dual hf e htr c p _).trans ((key _ _ _ _ _).trans
      (Finset.sum_congr rfl fun q _ ↦ congrArg (e q (c q)) ?_))
  rw [twistedMorseBoundary_apply, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Set.equivOfEq criticalPoints_neg) _ _ fun p ↦ rfl

include hf in
omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The pairing is nondegenerate in its first argument: chains of `-f` with the same pairings with
all chains of `f` are equal. -/
private theorem chainPairing_ext
    {c c' : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))}
    (h : ∀ x, chainPairing e c x = chainPairing e c' x) : c = c' := by
  classical
  have := hf.neg.finite_criticalPoints.to_subtype
  -- Pairing with the chain `a` at the single critical point `q` reads off the form at `q`.
  have key (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))
      (q : criticalPoints 𝓘(ℝ, E) (-f)) (a : L.obj (FundamentalGroupoid.mk (q : M))) :
      chainPairing e c (Pi.single (Set.equivOfEq criticalPoints_neg q) a) = e q (c q) a :=
    (finsum_eq_single _ q fun r hr ↦ (congrArg (e r (c r)) (Pi.single_eq_of_ne
      (M := fun p : criticalPoints 𝓘(ℝ, E) f ↦ L.obj (FundamentalGroupoid.mk (p : M)))
        ((Set.equivOfEq criticalPoints_neg).injective.ne hr) _)).trans (map_zero _)).trans
      (congrArg (e q (c q)) (Pi.single_eq_same
        (M := fun p : criticalPoints 𝓘(ℝ, E) f ↦ L.obj (FundamentalGroupoid.mk (p : M)))
        (Set.equivOfEq criticalPoints_neg q) a :))
  funext q
  exact (e q).injective (LinearMap.ext fun a ↦ (key c q a).symm.trans ((h _).trans (key c' q a)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem chainPairing_zero_right
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) :
    chainPairing e c 0 = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun q ↦ map_zero (e q (c q))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem chainPairing_zero_left
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    chainPairing e 0 x = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun q ↦ LinearMap.congr_fun (map_zero (e q)) _

include htr in
/-- **`∂² = 0` passes to a transposed boundary of `-f`.** If, under identifications `e` of the
fibres of `N` at the critical points with the dual fibres of `L`, the boundary of `-f` with
coefficients in `N` is the transpose of the boundary of `f` with coefficients in `L` up to the sign
`(-1) ^ ind_f p`, then it squares to zero whenever the boundary of `f` does. -/
theorem twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_dual
    (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0) :
    (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg ∘ₗ
      (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg = 0 := by
  classical
  refine LinearMap.ext fun c ↦ chainPairing_ext hf e fun x ↦ ?_
  rw [LinearMap.comp_apply, chainPairing_twistedMorseBoundary_neg hf e htr,
    chainPairing_twistedMorseBoundary_neg hf e htr]
  -- The parity sign anticommutes with the boundary and squares to one.
  have hσ : (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p •
      hX.twistedMorseBoundary 𝔬 L hf
        (fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • x p) p) =
      -hX.twistedMorseBoundary 𝔬 L hf x := by
    funext p
    simp [twistedMorseBoundary_neg_one_pow_smul, smul_smul, ← pow_add]
  rw [hσ, map_neg, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply, neg_zero,
    chainPairing_zero_right, LinearMap.zero_apply, chainPairing_zero_left]

section DualChain

variable (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)

open scoped Classical in
/-- **A form on the chains of `f` of index `i` read as a chain of `-f`.** The value at a critical
point `q` of the chain associated with a form `α` on the term of degree `-i` of the Morse complex of
`f` with coefficients in `L`, the chains supported on the critical points of index `i`, is the
element of the fibre of `N` at `q` corresponding under `e q` to the restriction of `α` to the fibre
of `L` at `q`. It vanishes unless `q` has index `i` for `f`. -/
noncomputable def twistedMorseDualToNegChain (i : ℤ) :
    Dual S ((hX.twistedMorseComplex 𝔬 L hf hsq).X (-i)) →ₗ[S]
      ((q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) :=
  LinearMap.pi fun q ↦ (e q).symm.toLinearMap ∘ₗ
    (twistedMorseComplexOfChains hsq (-i) ∘ₗ
      LinearMap.single S (fun p : criticalPoints 𝓘(ℝ, E) f ↦ L.obj (FundamentalGroupoid.mk (p : M)))
        (Set.equivOfEq criticalPoints_neg q)).dualMap

/-- Under `e q`, the value at `q` of the chain of `-f` associated with a form `α` is the form
`a ↦ α (a)` on the fibre of `L` at `q`, where `a` is read as a chain supported at `q`. -/
@[simp]
theorem apply_twistedMorseDualToNegChain_apply [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (i : ℤ)
    (α : Dual S ((hX.twistedMorseComplex 𝔬 L hf hsq).X (-i))) (q : criticalPoints 𝓘(ℝ, E) (-f))
    (a : L.obj (FundamentalGroupoid.mk (q : M))) :
    e q (twistedMorseDualToNegChain hf e hsq i α q) a =
      α (twistedMorseComplexOfChains hsq (-i)
        (Pi.single (Set.equivOfEq criticalPoints_neg q) a)) := by
  -- `twistedMorseDualToNegChain` uses the classical `DecidableEq` instance.
  obtain rfl : ‹DecidableEq (criticalPoints 𝓘(ℝ, E) f)› =
      @Subtype.instDecidableEq _ _ fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  -- By definition (`LinearMap.pi_apply`, `LinearMap.comp_apply`, `LinearMap.dualMap_apply` and
  -- `LinearMap.coe_single`), the value at `q` is `(e q).symm` applied to `α` composed with the
  -- inclusion of the fibre of `L` at `q`. These rewrites cannot be performed one by one: the
  -- fibre of `L` at `Set.equivOfEq criticalPoints_neg q` agrees with the fibre at `q` only by
  -- unfolding `Set.equivOfEq`, so the intermediate terms are not type correct syntactically.
  exact LinearMap.congr_fun ((e q).apply_symm_apply _) a

/-- Pairing the chain of `-f` associated with a form `α` with a chain `x` of `f` evaluates `α` on
the part of `x` of index `i`. -/
private theorem chainPairing_twistedMorseDualToNegChain (i : ℤ)
    (α : Dual S ((hX.twistedMorseComplex 𝔬 L hf hsq).X (-i)))
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    chainPairing e (twistedMorseDualToNegChain hf e hsq i α) x =
      α (twistedMorseComplexOfChains hsq (-i) x) := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := hf.neg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) (-f))
  rw [chainPairing, finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun q _ ↦
    apply_twistedMorseDualToNegChain_apply hf e hsq i α q _).trans ?_
  rw [← map_sum, ← map_sum]
  refine congrArg (α ∘ twistedMorseComplexOfChains hsq (-i)) ((Fintype.sum_equiv
    (Set.equivOfEq criticalPoints_neg) _ (fun p ↦ Pi.single p (x p)) fun q ↦ rfl).trans ?_)
  exact LinearMap.sum_single_apply _ x

include hf in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A critical point of `-f` has index `i` for `f` exactly when it has index `-j` for `-f`, where
`i + (-n) = j`: the two indices add up to `n`. -/
private theorem morseIndex_eq_iff_neg_eq {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j)
    (q : criticalPoints 𝓘(ℝ, E) (-f)) :
    (manifoldMorseIndex 𝓘(ℝ, E) f (Set.equivOfEq criticalPoints_neg q) : ℤ) = - -i ↔
      (manifoldMorseIndex 𝓘(ℝ, E) (-f) q : ℤ) = -j := by
  have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (Set.equivOfEq criticalPoints_neg q).property
    ).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  simp only [Set.equivOfEq_apply] at this ⊢
  omega

/-- The chain of `-f` associated with a form on the chains of `f` of index `i` is supported on the
critical points of index `-j = n - i` for `-f`, where `i + (-n) = j`. -/
theorem twistedMorseDualToNegChain_mem {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j)
    (α : Dual S ((hX.twistedMorseComplex 𝔬 L hf hsq).X (-i))) :
    twistedMorseDualToNegChain hf e hsq i α ∈ twistedMorseGrading (-f) N j := by
  classical
  refine mem_twistedMorseGrading_iff.2 fun q hq ↦
    (e q).injective (LinearMap.ext fun a ↦ ?_)
  refine (apply_twistedMorseDualToNegChain_apply hf e hsq i α q a).trans ?_
  rw [map_zero, LinearMap.zero_apply]
  exact (congrArg α (twistedMorseComplexOfChains_single_of_ne
    (mt (morseIndex_eq_iff_neg_eq hf hij q).1 hq) a)).trans (map_zero α)

include htr in
/-- **The boundary of `-f` is the dual differential.** Reading forms on the chains of `f` as chains
of `-f` (`twistedMorseDualToNegChain`) carries the differential `α ↦ (-1) ^ (i + 1) α ∘ ∂` of the
dual complex, from forms on the chains of index `i` to forms on the chains of index `i + 1`, to the
boundary of `-f` with coefficients in `N`. -/
theorem twistedMorseBoundary_neg_twistedMorseDualToNegChain (i : ℤ)
    (α : Dual S ((hX.twistedMorseComplex 𝔬 L hf hsq).X (-i))) :
    (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg (twistedMorseDualToNegChain hf e hsq i α) =
      twistedMorseDualToNegChain hf e hsq (i + 1)
        ((i + 1).negOnePow •
          α ∘ₗ ((hX.twistedMorseComplex 𝔬 L hf hsq).d (-(i + 1)) (-i)).hom) := by
  classical
  refine chainPairing_ext hf e fun x ↦ ?_
  rw [chainPairing_twistedMorseBoundary_neg hf e htr, chainPairing_twistedMorseDualToNegChain,
    chainPairing_twistedMorseDualToNegChain, Units.smul_def, LinearMap.smul_apply,
    LinearMap.comp_apply, twistedMorseComplex_d_twistedMorseComplexOfChains (by ring)]
  -- The parity sign anticommutes with the boundary, and is `(-1) ^ i` in degree `-i`.
  have hσ : hX.twistedMorseBoundary 𝔬 L hf
      (fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • x p) =
      -fun p : criticalPoints 𝓘(ℝ, E) f ↦
        (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • hX.twistedMorseBoundary 𝔬 L hf x p :=
    funext fun p ↦ twistedMorseBoundary_neg_one_pow_smul hf x p
  rw [hσ, map_neg, twistedMorseComplexOfChains_neg_one_pow_smul, map_neg]
  -- Both sides carry the sign `-(-1) ^ i`: the boundary contributes `-1` and the parity sign in
  -- degree `-i` contributes `(-1) ^ (-i) = (-1) ^ i`, while `(-1) ^ (i + 1) = -(-1) ^ i`.
  simp [Units.smul_def, Int.negOnePow_succ, Int.negOnePow_neg]

/-- Reading forms on the chains of `f` of index `i` as chains of `-f` is injective. -/
theorem twistedMorseDualToNegChain_injective (i : ℤ) :
    Function.Injective (twistedMorseDualToNegChain hf e hsq i) := by
  intro α β h
  refine LinearMap.ext fun y ↦ ?_
  rw [← twistedMorseComplexOfChains_toChains (n := -i) y,
    ← chainPairing_twistedMorseDualToNegChain, ← chainPairing_twistedMorseDualToNegChain, h]

/-- **Every chain of `-f` of index `n - i` comes from a form on the chains of `f` of index `i`**,
where `i + (-n) = j`. -/
theorem exists_twistedMorseDualToNegChain_eq {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j)
    {c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))}
    (hc : c ∈ twistedMorseGrading (-f) N j) :
    ∃ α, twistedMorseDualToNegChain hf e hsq i α = c := by
  classical
  have := hf.neg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) (-f))
  -- The form pairing a chain of degree `-i` with `c`.
  refine ⟨∑ q, (e q (c q)) ∘ₗ (LinearMap.proj (Set.equivOfEq criticalPoints_neg q) ∘ₗ
    twistedMorseComplexToChains hsq (-i)), chainPairing_ext hf e fun x ↦ ?_⟩
  rw [chainPairing_twistedMorseDualToNegChain, LinearMap.sum_apply, chainPairing,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : (manifoldMorseIndex 𝓘(ℝ, E) (-f) q : ℤ) = -j
  · have h : (LinearMap.proj (Set.equivOfEq criticalPoints_neg q) ∘ₗ
        twistedMorseComplexToChains hsq (-i)) (twistedMorseComplexOfChains hsq (-i) x) =
          x (Set.equivOfEq criticalPoints_neg q) := by
      rw [LinearMap.comp_apply, twistedMorseComplexToChains_ofChains, LinearMap.proj_apply,
        homogeneousComponent_twistedMorseGrading_apply]
      simp only [(morseIndex_eq_iff_neg_eq hf hij q).2 hq, ↓reduceIte]
    exact congrArg (e q (c q)) h
  · have hcq : c q = 0 := mem_twistedMorseGrading_iff.1 hc q hq
    simp only [hcq, map_zero, LinearMap.zero_comp, LinearMap.zero_apply]
    -- `simp` leaves the zero form of `Dual` evaluated at the value of `x`.
    exact (LinearMap.zero_apply _).symm

end DualChain

section Complex

variable (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
  (hsq' : (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg ∘ₗ
    (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg = 0)

/-- **Forms on the chains of `f` as chains of `-f`, degreewise.** The map from the term of degree
`i` of the dual of the Morse complex of `f` with coefficients in `L` to the term of degree `j` of
the Morse complex of `-f` with coefficients in `N`: when `i + (-n) = j` it is
`twistedMorseDualToNegChain`, whose values are supported on the critical points of index
`n - i = -j` for `-f`; otherwise it is zero. -/
noncomputable def twistedMorseLinearDualHom (i j : ℤ) :
    (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).X i ⟶
      ((hX.neg hf).twistedMorseComplex 𝔬' N hf.neg hsq').X j :=
  ModuleCat.ofHom <| if hij : i + -(finrank ℝ E : ℤ) = j then
      (twistedMorseComplexXEquiv hf.neg hsq' j).symm.toLinearMap ∘ₗ
        ((twistedMorseDualToNegChain hf e hsq i ∘ₗ
          (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)).toLinearMap).codRestrict _
            fun _ ↦ twistedMorseDualToNegChain_mem hf e hsq hij _)
    else 0

/-- When `i + (-n) = j`, the degreewise map `twistedMorseLinearDualHom` is
`twistedMorseDualToNegChain`, read through `CochainComplex.linearDualXEquiv` and
`twistedMorseComplexXEquiv`. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseLinearDualHom {i j : ℤ}
    (hij : i + -(finrank ℝ E : ℤ) = j)
    (α : (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).X i) :
    (twistedMorseComplexXEquiv hf.neg hsq' j
        (dsimp% only [CochainComplex.linearHomComplex_X]
          (twistedMorseLinearDualHom hf e hsq hsq' i j).hom α) :
        (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) =
      twistedMorseDualToNegChain hf e hsq i
        (CochainComplex.linearDualXEquiv _ (neg_add_cancel i) α) := by
  simp only [twistedMorseLinearDualHom, dite_eq_left hij]
  exact congrArg Subtype.val ((twistedMorseComplexXEquiv hf.neg hsq' j).apply_symm_apply _)

/-- Outside the degrees `i + (-n) = j`, the degreewise map `twistedMorseLinearDualHom` is zero. -/
theorem twistedMorseLinearDualHom_eq_zero {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) ≠ j) :
    twistedMorseLinearDualHom hf e hsq hsq' i j = 0 := by
  rw [twistedMorseLinearDualHom, dite_eq_right hij]
  exact ModuleCat.ofHom_zero

include htr in
/-- **Reading forms on the chains of `f` as chains of `-f` commutes with the differentials.** The
degreewise maps `twistedMorseLinearDualHom` intertwine the differential of the dual of the Morse
complex of `f` with coefficients in `L` with the differential of the Morse complex of `-f` with
coefficients in `N`. -/
theorem linearDual_d_comp_twistedMorseLinearDualHom {i i' j j' : ℤ} (hi : i + 1 = i')
    (hj : j + 1 = j') :
    (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).d i i' ≫
        twistedMorseLinearDualHom hf e hsq hsq' i' j' =
      twistedMorseLinearDualHom hf e hsq hsq' i j ≫
        ((hX.neg hf).twistedMorseComplex 𝔬' N hf.neg hsq').d j j' := by
  subst hi hj
  by_cases hij : i + -(finrank ℝ E : ℤ) = j
  · ext α : 2
    refine (twistedMorseComplexXEquiv hf.neg hsq' (j + 1)).injective (Subtype.ext ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      twistedMorseComplexXEquiv_d_of_add_one_eq _ _ rfl,
      twistedMorseComplexXEquiv_twistedMorseLinearDualHom hf e hsq hsq' hij,
      twistedMorseComplexXEquiv_twistedMorseLinearDualHom hf e hsq hsq' (by omega),
      twistedMorseBoundary_neg_twistedMorseDualToNegChain hf e htr]
    congr 1
    ext x
    rw [CochainComplex.linearDualXEquiv_d_apply (neg_add_cancel i) (neg_add_cancel (i + 1)),
      LinearMap.smul_apply, LinearMap.comp_apply]
  · rw [twistedMorseLinearDualHom_eq_zero hf e hsq hsq' hij,
      twistedMorseLinearDualHom_eq_zero hf e hsq hsq' (by omega), comp_zero, zero_comp]

/-- **Forms on the chains of `f` and chains of `-f` agree in complementary degrees.** When
`i + (-n) = j`, the degreewise map `twistedMorseLinearDualHom` is an isomorphism. -/
theorem isIso_twistedMorseLinearDualHom {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j) :
    IsIso (twistedMorseLinearDualHom hf e hsq hsq' i j) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun α β h ↦ ?_, fun y ↦ ?_⟩
  · refine (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)).injective
      (twistedMorseDualToNegChain_injective hf e hsq i ?_)
    rw [← twistedMorseComplexXEquiv_twistedMorseLinearDualHom hf e hsq hsq' hij,
      ← twistedMorseComplexXEquiv_twistedMorseLinearDualHom hf e hsq hsq' hij]
    exact congrArg (fun z ↦ (twistedMorseComplexXEquiv hf.neg hsq' j z :
      (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))) h
  · obtain ⟨α, hα⟩ := exists_twistedMorseDualToNegChain_eq hf e hsq hij
      (twistedMorseComplexXEquiv hf.neg hsq' j y).property
    refine ⟨(CochainComplex.linearDualXEquiv _ (neg_add_cancel i)).symm α,
      (twistedMorseComplexXEquiv hf.neg hsq' j).injective (Subtype.ext ?_)⟩
    rw [twistedMorseComplexXEquiv_twistedMorseLinearDualHom hf e hsq hsq' hij,
      LinearEquiv.apply_symm_apply, hα]

/-- The morphism of short complexes, from the differentials of the dual complex into and out of
degree `i` to those of the Morse complex of `-f` into and out of degree `-k`, given by
`twistedMorseLinearDualHom`. -/
private noncomputable def twistedMorseLinearDualScMap (i k : ℤ) :
    (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).sc' (i - 1) i (i + 1) ⟶
      ((hX.neg hf).twistedMorseComplex 𝔬' N hf.neg hsq').sc' (-k - 1) (-k) (-k + 1) where
  τ₁ := twistedMorseLinearDualHom hf e hsq hsq' (i - 1) (-k - 1)
  τ₂ := twistedMorseLinearDualHom hf e hsq hsq' i (-k)
  τ₃ := twistedMorseLinearDualHom hf e hsq hsq' (i + 1) (-k + 1)
  comm₁₂ := (linearDual_d_comp_twistedMorseLinearDualHom hf e htr hsq hsq' (by omega)
    (by omega)).symm
  comm₂₃ := (linearDual_d_comp_twistedMorseLinearDualHom hf e htr hsq hsq' rfl rfl).symm

private theorem isIso_twistedMorseLinearDualScMap {i k : ℤ} (hik : i + k = finrank ℝ E) :
    IsIso (twistedMorseLinearDualScMap hf e htr hsq hsq' i k) := by
  -- The components are the degreewise maps, which are isomorphisms in complementary degrees.
  have : IsIso (twistedMorseLinearDualScMap hf e htr hsq hsq' i k).τ₁ :=
    isIso_twistedMorseLinearDualHom hf e hsq hsq' (by omega)
  have : IsIso (twistedMorseLinearDualScMap hf e htr hsq hsq' i k).τ₂ :=
    isIso_twistedMorseLinearDualHom hf e hsq hsq' (by omega)
  have : IsIso (twistedMorseLinearDualScMap hf e htr hsq hsq' i k).τ₃ :=
    isIso_twistedMorseLinearDualHom hf e hsq hsq' (by omega)
  exact ShortComplex.isIso_of_isIso _

/-- **Poincaré duality for a transposed boundary of `-f`.** If, under identifications `e` of the
fibres of `N` at the critical points with the dual fibres of `L`, the boundary of `-f` with
coefficients in `N` is the transpose of the boundary of `f` with coefficients in `L` up to the sign
`(-1) ^ ind_f p`, then for `i + k = n` the cohomology in degree `i` of the dual
`Hom_S(C_*(f; L), S)` of the Morse complex of `f` with coefficients in `L` is isomorphic to the
Morse homology of `-f` with coefficients in `N` in degree `k`, the cohomology of its Morse complex
in degree `-k`. This is conditional on the hypothesis `hsq` that the boundary of `f` with
coefficients in `L` squares to zero; that of `-f` then squares to zero too
(`twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_dual`). -/
noncomputable def twistedMorseCohomologyEquivNegHomology {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).homology i ≃ₗ[S]
      ((hX.neg hf).twistedMorseComplex 𝔬' N hf.neg hsq').homology (-k) :=
  haveI := isIso_twistedMorseLinearDualScMap hf e htr hsq hsq' hik
  (HomologicalComplex.homologyIsoOfScMap _ _ (by simp) (by simp) (by simp) (by simp)
    (twistedMorseLinearDualScMap hf e htr hsq hsq' i k)).toLinearEquiv

/-- **Poincaré duality for a transposed boundary on classes.** For `i + k = n`, the identification
`twistedMorseCohomologyEquivNegHomology` sends the class of a cocycle `α` of the dual complex to the
class of the cycle of `-f` read off from `α` by `twistedMorseLinearDualHom`. -/
theorem twistedMorseCohomologyEquivNegHomology_homologyπ {i k : ℤ}
    (hik : i + k = finrank ℝ E)
    (x : (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).cycles i) :
    twistedMorseCohomologyEquivNegHomology hf e htr hsq hsq' hik
        ((CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).homologyπ i x) =
      ((hX.neg hf).twistedMorseComplex 𝔬' N hf.neg hsq').homologyπ (-k)
        (((hX.neg hf).twistedMorseComplex 𝔬' N hf.neg hsq').liftCycles
          ((CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).iCycles i ≫
            twistedMorseLinearDualHom hf e hsq hsq' i (-k))
          (-k + 1) (by simp)
          (by rw [Category.assoc, ← linearDual_d_comp_twistedMorseLinearDualHom hf e htr hsq hsq'
            rfl rfl, HomologicalComplex.iCycles_d_assoc, zero_comp]) x) := by
  have := isIso_twistedMorseLinearDualScMap hf e htr hsq hsq' hik
  rw [twistedMorseCohomologyEquivNegHomology, Iso.toLinearEquiv_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_comp_homologyIsoOfScMap_hom
    _ _ _ _ _ _ _) x

end Complex

end Transpose

/-! ### Poincaré duality on oriented manifolds, with coefficients in `L^∨` -/

section Oriented

variable (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E))) (hMS : hX.IsMorseSmale)

include hsq hMS in
/-- **`∂² = 0` for `-f` with coefficients in the dual system.** On a manifold oriented by `oM`, if
the boundary of `f` with coefficients in `L` squares to zero, so does the boundary of `-f`, for the
dual orientation data `𝔬.dual hX hf oM`, with coefficients in `L^∨`. -/
theorem IsMorseSmale.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_dual :
    (hX.neg hf).twistedMorseBoundary (𝔬.dual hX hf oM) L.dual hf.neg ∘ₗ
      (hX.neg hf).twistedMorseBoundary (𝔬.dual hX hf oM) L.dual hf.neg = 0 :=
  twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_dual hf
    (fun _ ↦ LinearEquiv.refl S _) (hMS.twistedMorseBoundary_dual_apply 𝔬 hf oM L) hsq

/-- **Poincaré duality with local coefficients on an oriented manifold.** On a compact manifold of
dimension `n` oriented by `oM`, for `i + k = n`, the Morse cohomology of `f` with coefficients in
`L`, the cohomology of `Hom_S(C_*(f; L), S)`, in degree `i` is isomorphic to the Morse homology of
`-f`, for the pseudo-gradient `-X` and the dual orientation data `𝔬.dual hX hf oM`, with
coefficients in the dual system `L^∨` in degree `k`. This is conditional on the hypothesis `hsq`
that the boundary of `f` with coefficients in `L` squares to zero. -/
noncomputable def IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).homology i ≃ₗ[S]
      ((hX.neg hf).twistedMorseComplex (𝔬.dual hX hf oM) L.dual hf.neg
        (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_dual hf hsq
          oM)).homology (-k) :=
  twistedMorseCohomologyEquivNegHomology hf (fun _ ↦ LinearEquiv.refl S _)
    (hMS.twistedMorseBoundary_dual_apply 𝔬 hf oM L) hsq _ hik

/-- Poincaré duality on an oriented manifold is `twistedMorseCohomologyEquivNegHomology` for the
identity identifications of the fibres of `L^∨`; it is computed on classes by
`twistedMorseCohomologyEquivNegHomology_homologyπ`. -/
theorem IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology_def {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    hMS.twistedMorseCohomologyEquivNegDualHomology hf hsq oM hik =
      twistedMorseCohomologyEquivNegHomology hf (fun _ ↦ LinearEquiv.refl S _)
        (hMS.twistedMorseBoundary_dual_apply 𝔬 hf oM L) hsq
        (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_dual hf hsq oM)
        hik := by
  rw [IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology]

end Oriented

/-! ### Poincaré duality with coefficients in `L^∨ ⊗ o(TM)` -/

section Nonorientable

open MonoidalCategory

variable (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
  (o' : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) (-f) p)))
  (hMS : hX.IsMorseSmale)

include hsq hMS in
/-- **`∂² = 0` for `-f` with coefficients in `L^∨ ⊗ o(TM)`.** If the boundary of `f` with
coefficients in `L` squares to zero, so does the boundary of `-f`, for the orientation data
`𝔬.neg hf o'`, with coefficients in `L^∨ ⊗ o(TM)`. No orientation of `M` is assumed. -/
theorem IsMorseSmale.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_dualTensorSign :
    (hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
        (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem E
          (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (finrank ℝ E))) hf.neg ∘ₗ
      (hX.neg hf).twistedMorseBoundary (𝔬.neg hf o')
        (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem E
          (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (finrank ℝ E))) hf.neg = 0 :=
  twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_of_dual hf _
    (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply 𝔬 hf o' L) hsq

/-- **Poincaré duality with local coefficients.** On a compact manifold of dimension `n`, not
assumed orientable, for `i + k = n`, the Morse cohomology of `f` with coefficients in `L`, the
cohomology of `Hom_S(C_*(f; L), S)`, in degree `i` is isomorphic to the Morse homology of `-f`, for
the pseudo-gradient `-X` and the orientation data `𝔬.neg hf o'`, with coefficients in
`L^∨ ⊗ o(TM)` in degree `k`. This is conditional on the hypothesis `hsq` that the boundary of `f`
with coefficients in `L` squares to zero. -/
noncomputable def IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    (CochainComplex.linearDual S (hX.twistedMorseComplex 𝔬 L hf hsq)).homology i ≃ₗ[S]
      ((hX.neg hf).twistedMorseComplex (𝔬.neg hf o')
        (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem E
          (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (finrank ℝ E))) hf.neg
        (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_dualTensorSign hf hsq
          o')).homology (-k) :=
  twistedMorseCohomologyEquivNegHomology hf _
    (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply 𝔬 hf o' L) hsq _ hik

/-- Poincaré duality with coefficients in `L^∨ ⊗ o(TM)` is `twistedMorseCohomologyEquivNegHomology`
for the fibre identifications `tensorSignLocalSystemFiberEquiv` of `L^∨ ⊗ o(TM)` with `L^∨` at the
critical points; it is computed on classes by `twistedMorseCohomologyEquivNegHomology_homologyπ`. -/
theorem IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology_def {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    hMS.twistedMorseCohomologyEquivNegDualTensorSignHomology hf hsq o' hik =
      twistedMorseCohomologyEquivNegHomology hf _
        (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply 𝔬 hf o' L) hsq
        (hMS.twistedMorseBoundary_neg_comp_twistedMorseBoundary_neg_eq_zero_dualTensorSign hf hsq
          o') hik := by
  rw [IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology]

end Nonorientable

end IsAdaptedPseudoGradient

end TauCeti
