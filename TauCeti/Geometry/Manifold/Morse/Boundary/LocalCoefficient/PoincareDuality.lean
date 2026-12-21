/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.TwistedDual

/-!
# Poincaré duality for Morse homology with local coefficients

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
Morse–Smale pseudo-gradient adapted to `f` with orientation data `𝔬` for its unstable manifolds,
and `L` a local coefficient system of modules over a commutative ring `S` on `M`. The Morse
complex of `f` with coefficients in `L`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplex`) is written in the
cohomological grading `C^{-k} = C_k`. Its dual `Hom_S(C_*(f; L), S)` (`CochainComplex.linearDual`)
has the forms on `C_i(f; L)` in degree `i`; its cohomology is the Morse cohomology of `f` with
coefficients in `L`.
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
coefficients is not treated here. The comparison on families allows the ring and the two
systems of fibres to live in independent universes. The two complexes must live in the same
module category. In the oriented case, the ring lives in the maximum of the universes of `M`
and the fibres of `L`. For the orientation twist, the ring and fibres live in the maximum of the
universes of `M` and its model space.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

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

universe uE uM w v

namespace TauCeti.IsAdaptedPseudoGradient

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### A transposed boundary of `-f` -/

section Transpose

variable {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X} (hf : IsMorse 𝓘(ℝ, E) f)

-- Before passing to the dual complex, the ring and the two fibre universes are independent.
-- The complex of forms lives in the module category at the universe of the ring.
variable {S : Type _} [CommRing S] {L : LocalCoefficientSystem.{_, uM, w} S (TopCat.of M)}

-- The local system `N` on `M`, with fibres at the critical points identified with the dual fibres
-- of `L` by `e`, and the hypothesis `htr` that under these identifications the boundary of `-f`
-- with coefficients in `N` is the signed transpose of the boundary of `f` with coefficients in `L`.
variable {𝔬' : MorseOrientation (-f) (-X)}
  {N : LocalCoefficientSystem.{_, uM, _} S (TopCat.of M)}
  (e : ∀ q : criticalPoints 𝓘(ℝ, E) (-f),
    N.obj (FundamentalGroupoid.mk (q : M)) ≃ₗ[S] Dual S (L.obj (FundamentalGroupoid.mk (q : M))))
  (htr : ∀ c p, e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)).dualMap (e q (c q)))

/-- The pairing of a chain `c` of `-f` with coefficients in `N` with a chain `x` of `f` with
coefficients in `L`: the pairing `TauCeti.twistedMorseDualPairing` of the forms `e q (c q)`, read at
the critical points of `f`, with `x`. -/
private noncomputable def chainPairing
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) : S :=
  twistedMorseDualPairing (fun p ↦ e ((Set.equivOfEq criticalPoints_neg).symm p)
    (c ((Set.equivOfEq criticalPoints_neg).symm p))) x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The pairing is nondegenerate in its first argument: chains of `-f` with the same pairings with
all chains of `f` are equal. -/
private theorem chainPairing_ext
    {c c' : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))}
    (h : ∀ x, chainPairing e c x = chainPairing e c' x) : c = c' := by
  have hcc' := twistedMorseDualPairing_ext h
  funext q
  -- Read at `q` as a critical point of `f`, the forms of `c` and `c'` are `e q (c q)` and
  -- `e q (c' q)`.
  exact (e q).injective (congrFun hcc' (Set.equivOfEq criticalPoints_neg q))

section DualChain

variable (hMS : hX.IsMorseSmale)

include htr in
/-- **The boundary of `-f` is adjoint to the boundary of `f`**, up to the parity sign: pairing
`∂ c` with `x` is pairing `c` with `∂ (σ x)`, where `σ` multiplies the value at `p` by
`(-1) ^ ind_f p`. Read at the critical points of `f`, the forms of `∂ c` are the coboundary with
values in `L^∨` of the forms of `c`, up to the parity sign, and the coboundary is adjoint to the
boundary (`twistedMorseDualPairing_twistedMorseCoboundary`). -/
private theorem chainPairing_twistedMorseBoundary_neg
    (c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M)))
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    chainPairing e ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c) x =
      chainPairing e c (hX.twistedMorseBoundary 𝔬 L hf
        fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • x p) := by
  set a : (p : criticalPoints 𝓘(ℝ, E) f) → Dual S (L.obj (FundamentalGroupoid.mk (p : M))) :=
    fun p ↦ e ((Set.equivOfEq criticalPoints_neg).symm p)
      (c ((Set.equivOfEq criticalPoints_neg).symm p))
  have hc : (fun p ↦ e ((Set.equivOfEq criticalPoints_neg).symm p)
      ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c
        ((Set.equivOfEq criticalPoints_neg).symm p)) :
      (p : criticalPoints 𝓘(ℝ, E) f) → Dual S (L.obj (FundamentalGroupoid.mk (p : M)))) =
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p •
        hX.twistedMorseCoboundary 𝔬 L.dual hf a p :=
    funext fun p ↦ (htr c ((Set.equivOfEq criticalPoints_neg).symm p)).trans
      (congrArg _ ((finsum_comp_equiv (Set.equivOfEq criticalPoints_neg)
        (f := fun r ↦ (hX.twistedMorseBoundaryMap 𝔬 L p r).dualMap (a r))).trans
          (twistedMorseCoboundary_dual_apply (hX := hX) 𝔬 hf a p).symm))
  exact (congrArg (twistedMorseDualPairing · x) hc).trans
    ((twistedMorseDualPairing_zsmul_left _ _ x).trans
      (twistedMorseDualPairing_twistedMorseCoboundary (hX := hX) 𝔬 hf a _))

variable (𝔬) in
/-- **A form on the chains of `f` of index `i` read as a chain of `-f`.** The value at a critical
point `q` of the chain associated with a form `α` on the term of degree `-i` of the Morse complex of
`f` with coefficients in `L`, the chains supported on the critical points of index `i`, is the
element of the fibre of `N` at `q` corresponding under `e q` to the restriction of `α` to the fibre
of `L` at `q` (`IsMorseSmale.twistedMorseDualRestriction`). It vanishes unless `q` has index `i`
for `f`. -/
noncomputable def twistedMorseDualToNegChain (i : ℤ) :
    Dual S ((hMS.twistedMorseComplex hf 𝔬 L).X (-i)) →ₗ[S]
      ((q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) :=
  LinearMap.pi fun q ↦ (e q).symm.toLinearMap ∘ₗ
    LinearMap.proj (φ := fun p : criticalPoints 𝓘(ℝ, E) f ↦
      Dual S (L.obj (FundamentalGroupoid.mk (p : M)))) (Set.equivOfEq criticalPoints_neg q) ∘ₗ
      hMS.twistedMorseDualRestriction hf 𝔬 L i

/-- The value at `q` of the chain of `-f` associated with a form `α` corresponds under `e q` to the
restriction of `α` to the fibre of `L` at `q`. -/
private theorem apply_twistedMorseDualToNegChain (i : ℤ)
    (α : Dual S ((hMS.twistedMorseComplex hf 𝔬 L).X (-i))) (q : criticalPoints 𝓘(ℝ, E) (-f)) :
    e q (twistedMorseDualToNegChain 𝔬 hf e hMS i α q) =
      hMS.twistedMorseDualRestriction hf 𝔬 L i α (Set.equivOfEq criticalPoints_neg q) :=
  (e q).apply_symm_apply _

/-- Under `e q`, the value at `q` of the chain of `-f` associated with a form `α` is the form
`a ↦ α (a)` on the fibre of `L` at `q`, where `a` is read as a chain supported at `q`. -/
@[simp]
theorem apply_twistedMorseDualToNegChain_apply [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (i : ℤ)
    (α : Dual S ((hMS.twistedMorseComplex hf 𝔬 L).X (-i))) (q : criticalPoints 𝓘(ℝ, E) (-f))
    (a : L.obj (FundamentalGroupoid.mk (q : M))) :
    e q (twistedMorseDualToNegChain 𝔬 hf e hMS i α q) a =
      α (hMS.twistedMorseComplexOfChains hf 𝔬 L (-i)
        (Pi.single (Set.equivOfEq criticalPoints_neg q) a)) :=
  (LinearMap.congr_fun (apply_twistedMorseDualToNegChain hf e hMS i α q) a).trans
    (hMS.twistedMorseDualRestriction_apply_apply i α (Set.equivOfEq criticalPoints_neg q) a)

/-- Pairing the chain of `-f` associated with a form `α` with a chain `x` of `f` evaluates `α` on
the part of `x` of index `i`. -/
private theorem chainPairing_twistedMorseDualToNegChain (i : ℤ)
    (α : Dual S ((hMS.twistedMorseComplex hf 𝔬 L).X (-i)))
    (x : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    chainPairing e (twistedMorseDualToNegChain 𝔬 hf e hMS i α) x =
      α (hMS.twistedMorseComplexOfChains hf 𝔬 L (-i) x) := by
  -- Read at the critical points of `f`, the forms of the chain of `α` are the restrictions of `α`.
  have hα : (fun p ↦ e ((Set.equivOfEq criticalPoints_neg).symm p)
      (twistedMorseDualToNegChain 𝔬 hf e hMS i α ((Set.equivOfEq criticalPoints_neg).symm p)) :
      (p : criticalPoints 𝓘(ℝ, E) f) → Dual S (L.obj (FundamentalGroupoid.mk (p : M)))) =
      hMS.twistedMorseDualRestriction hf 𝔬 L i α :=
    funext fun p ↦ apply_twistedMorseDualToNegChain hf e hMS i α _
  exact (congrArg (twistedMorseDualPairing · x) hα).trans
    (hMS.twistedMorseDualPairing_twistedMorseDualRestriction i α x)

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
    (α : Dual S ((hMS.twistedMorseComplex hf 𝔬 L).X (-i))) :
    twistedMorseDualToNegChain 𝔬 hf e hMS i α ∈ twistedMorseGrading (-f) N j := by
  classical
  refine mem_twistedMorseGrading_iff.2 fun q hq ↦
    (e q).injective (LinearMap.ext fun a ↦ ?_)
  refine (apply_twistedMorseDualToNegChain_apply hf e hMS i α q a).trans ?_
  rw [map_zero, LinearMap.zero_apply]
  exact (congrArg α (hMS.twistedMorseComplexOfChains_single_of_ne
    (mt (morseIndex_eq_iff_neg_eq hf hij q).1 hq) a)).trans (map_zero α)

include htr in
/-- **The boundary of `-f` is the dual differential.** Reading forms on the chains of `f` as chains
of `-f` (`twistedMorseDualToNegChain`) carries the differential `α ↦ (-1) ^ (i + 1) α ∘ ∂` of the
dual complex, from forms on the chains of index `i` to forms on the chains of index `i + 1`, to the
boundary of `-f` with coefficients in `N`. -/
theorem twistedMorseBoundary_neg_twistedMorseDualToNegChain (i : ℤ)
    (α : Dual S ((hMS.twistedMorseComplex hf 𝔬 L).X (-i))) :
    (hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg (twistedMorseDualToNegChain 𝔬 hf e hMS i α) =
      twistedMorseDualToNegChain 𝔬 hf e hMS (i + 1)
        ((i + 1).negOnePow •
          α ∘ₗ ((hMS.twistedMorseComplex hf 𝔬 L).d (-(i + 1)) (-i)).hom) := by
  classical
  refine chainPairing_ext e fun x ↦ ?_
  rw [chainPairing_twistedMorseBoundary_neg hf e htr, chainPairing_twistedMorseDualToNegChain,
    chainPairing_twistedMorseDualToNegChain, Units.smul_def, LinearMap.smul_apply,
    LinearMap.comp_apply, hMS.twistedMorseComplex_d_twistedMorseComplexOfChains (by ring)]
  -- The parity sign anticommutes with the boundary, and is `(-1) ^ i` in degree `-i`.
  have hσ : hX.twistedMorseBoundary 𝔬 L hf
      (fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • x p) =
      -fun p : criticalPoints 𝓘(ℝ, E) f ↦
        (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • hX.twistedMorseBoundary 𝔬 L hf x p :=
    funext fun p ↦ twistedMorseBoundary_neg_one_pow_smul hf x p
  rw [hσ, map_neg, hMS.twistedMorseComplexOfChains_neg_one_pow_smul, map_neg]
  -- Both sides carry the sign `-(-1) ^ i`: the boundary contributes `-1` and the parity sign in
  -- degree `-i` contributes `(-1) ^ (-i) = (-1) ^ i`, while `(-1) ^ (i + 1) = -(-1) ^ i`.
  simp [Units.smul_def, Int.negOnePow_succ, Int.negOnePow_neg]

/-- Reading forms on the chains of `f` of index `i` as chains of `-f` is injective. -/
theorem twistedMorseDualToNegChain_injective (i : ℤ) :
    Function.Injective (twistedMorseDualToNegChain 𝔬 hf e hMS i) := fun α β h ↦
  hMS.twistedMorseDualRestriction_injective i (funext fun p ↦
    (apply_twistedMorseDualToNegChain hf e hMS i α _).symm.trans
      ((congrArg (e _) (congrFun h ((Set.equivOfEq criticalPoints_neg).symm p))).trans
        (apply_twistedMorseDualToNegChain hf e hMS i β _)))

/-- **Every chain of `-f` of index `n - i` comes from a form on the chains of `f` of index `i`**,
where `i + (-n) = j`. -/
theorem exists_twistedMorseDualToNegChain_eq {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j)
    {c : (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))}
    (hc : c ∈ twistedMorseGrading (-f) N j) :
    ∃ α, twistedMorseDualToNegChain 𝔬 hf e hMS i α = c := by
  -- The forms `e q (c q)`, read at the critical points of `f`, are supported on index `i`, so they
  -- are the restrictions of a form `α`.
  have ha : (fun p ↦ e ((Set.equivOfEq criticalPoints_neg).symm p)
      (c ((Set.equivOfEq criticalPoints_neg).symm p)) :
      (p : criticalPoints 𝓘(ℝ, E) f) → Dual S (L.obj (FundamentalGroupoid.mk (p : M)))) ∈
      twistedMorseCochainGrading f L.dual i := by
    refine mem_twistedMorseCochainGrading_iff.2 fun p hp ↦ ?_
    have hp' : (manifoldMorseIndex 𝓘(ℝ, E) (-f) ((Set.equivOfEq criticalPoints_neg).symm p) : ℤ) ≠
        -j := fun h' ↦ hp (((morseIndex_eq_iff_neg_eq hf hij _).2 h').trans (neg_neg i))
    exact (congrArg (e _) (mem_twistedMorseGrading_iff.1 hc _ hp')).trans (map_zero _)
  obtain ⟨α, hα⟩ := hMS.exists_twistedMorseDualRestriction_eq (hf := hf) (𝔬 := 𝔬) ha
  refine ⟨α, funext fun q ↦ (e q).injective ?_⟩
  exact (apply_twistedMorseDualToNegChain hf e hMS i α q).trans
    (congrFun hα (Set.equivOfEq criticalPoints_neg q))

end DualChain

end Transpose

/-! ### The transposed boundary on complexes -/

section Complex

-- The universe of the chains is the maximum of the base and fibre universes. Splitting the
-- base universe as `max uM v` allows the fibres of `N` to be larger than those of `L` without
-- changing the category of chains: take `v = 0` for equal universes, or `v = uM` for `N = L^∨`.
variable {M : Type (max uM v)} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X} (hf : IsMorse 𝓘(ℝ, E) f)
  {S : Type (max uM v w)} [CommRing S]
  {L : LocalCoefficientSystem.{max uM v w, max uM v, w} S (TopCat.of M)}
  {𝔬' : MorseOrientation (-f) (-X)}
  {N : LocalCoefficientSystem.{max uM v w, max uM v, max v w} S (TopCat.of M)}
  (e : ∀ q : criticalPoints 𝓘(ℝ, E) (-f),
    N.obj (FundamentalGroupoid.mk (q : M)) ≃ₗ[S] Dual S (L.obj (FundamentalGroupoid.mk (q : M))))
  (htr : ∀ c p, e p ((hX.neg hf).twistedMorseBoundary 𝔬' N hf.neg c p) =
      ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) •
        ∑ᶠ q, (hX.twistedMorseBoundaryMap 𝔬 L (Set.equivOfEq criticalPoints_neg p)
          (Set.equivOfEq criticalPoints_neg q)).dualMap (e q (c q)))

variable (hMS : hX.IsMorseSmale)

/-- A form on the chains of `f` of index `i`, an element of the term of degree `i` of the dual
complex, is read as a chain of `-f` of cohomological degree `j`, for `i + (-n) = j`. -/
private theorem twistedMorseDualToNegChain_comp_mem {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j)
    (α : (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).X i) :
    (twistedMorseDualToNegChain 𝔬 hf e hMS i ∘ₗ
      (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)).toLinearMap) α ∈
        twistedMorseGrading (-f) N j :=
  twistedMorseDualToNegChain_mem hf e hMS hij _

variable (𝔬 𝔬') in
/-- **Forms on the chains of `f` as chains of `-f`, degreewise.** The map from the term of degree
`i` of the dual of the Morse complex of `f` with coefficients in `L` to the term of degree `j` of
the Morse complex of `-f` with coefficients in `N`: when `i + (-n) = j` it is
`twistedMorseDualToNegChain`, whose values are supported on the critical points of index
`n - i = -j` for `-f`; otherwise it is zero. -/
noncomputable def twistedMorseLinearDualHom (i j : ℤ) :
    (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).X i ⟶
      ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).X j :=
  gradedCochainComplexHomOfMem (fun i ↦ twistedMorseDualToNegChain 𝔬 hf e hMS i ∘ₗ
      (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)).toLinearMap)
    (twistedMorseDualToNegChain_comp_mem.{uE, uM, w, v} hf e hMS) i j

/-- When `i + (-n) = j`, the degreewise map `twistedMorseLinearDualHom` is
`twistedMorseDualToNegChain`, read through `CochainComplex.linearDualXEquiv` and
`twistedMorseComplexXEquiv`. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseLinearDualHom {i j : ℤ}
    (hij : i + -(finrank ℝ E : ℤ) = j)
    (α : (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).X i) :
    ((hMS.neg hf).twistedMorseComplexXEquiv hf.neg 𝔬' N j
        (dsimp% only [CochainComplex.linearHomComplex_X]
          (twistedMorseLinearDualHom.{uE, uM, w, v} 𝔬 hf 𝔬' e hMS i j).hom α) :
        (q : criticalPoints 𝓘(ℝ, E) (-f)) → N.obj (FundamentalGroupoid.mk (q : M))) =
      twistedMorseDualToNegChain 𝔬 hf e hMS i
        (CochainComplex.linearDualXEquiv _ (neg_add_cancel i) α) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomOfMem _
    (twistedMorseDualToNegChain_comp_mem.{uE, uM, w, v} hf e hMS) hij α

/-- Outside the degrees `i + (-n) = j`, the degreewise map `twistedMorseLinearDualHom` is zero. -/
theorem twistedMorseLinearDualHom_eq_zero {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) ≠ j) :
    twistedMorseLinearDualHom.{uE, uM, w, v} 𝔬 hf 𝔬' e hMS i j = 0 :=
  gradedCochainComplexHomOfMem_eq_zero _
    (twistedMorseDualToNegChain_comp_mem.{uE, uM, w, v} hf e hMS) hij

include htr in
/-- **Reading forms on the chains of `f` as chains of `-f` commutes with the differentials.** The
degreewise maps `twistedMorseLinearDualHom` intertwine the differential of the dual of the Morse
complex of `f` with coefficients in `L` with the differential of the Morse complex of `-f` with
coefficients in `N`. -/
theorem linearDual_d_comp_twistedMorseLinearDualHom {i i' j j' : ℤ} (hi : i + 1 = i')
    (hj : j + 1 = j') :
    (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).d i i' ≫
        twistedMorseLinearDualHom.{uE, uM, w, v} 𝔬 hf 𝔬' e hMS i' j' =
      twistedMorseLinearDualHom.{uE, uM, w, v} 𝔬 hf 𝔬' e hMS i j ≫
        ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).d j j' :=
  d_comp_gradedCochainComplexHomOfMem _
    (twistedMorseDualToNegChain_comp_mem.{uE, uM, w, v} hf e hMS)
    (fun i α ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        twistedMorseBoundary_neg_twistedMorseDualToNegChain hf e htr]
      congr 1
      ext x
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        CochainComplex.linearDualXEquiv_d_apply (neg_add_cancel i) (neg_add_cancel (i + 1)),
        LinearMap.smul_apply, LinearMap.comp_apply]) hi hj

/-- **Forms on the chains of `f` and chains of `-f` agree in complementary degrees.** When
`i + (-n) = j`, the degreewise map `twistedMorseLinearDualHom` is an isomorphism. -/
theorem isIso_twistedMorseLinearDualHom {i j : ℤ} (hij : i + -(finrank ℝ E : ℤ) = j) :
    IsIso (twistedMorseLinearDualHom.{uE, uM, w, v} 𝔬 hf 𝔬' e hMS i j) :=
  isIso_gradedCochainComplexHomOfMem _ (twistedMorseDualToNegChain_comp_mem.{uE, uM, w, v} hf e hMS)
    (fun i ↦ (twistedMorseDualToNegChain_injective hf e hMS i).comp
      (CochainComplex.linearDualXEquiv _ (neg_add_cancel i)).injective)
    (fun hij c hc ↦ by
      obtain ⟨α, hα⟩ := exists_twistedMorseDualToNegChain_eq hf e hMS hij hc
      exact ⟨(CochainComplex.linearDualXEquiv _ (neg_add_cancel _)).symm α, by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hα]⟩)
    hij

/-- **Poincaré duality for a transposed boundary of `-f`.** If, under identifications `e` of the
fibres of `N` at the critical points with the dual fibres of `L`, the boundary of `-f` with
coefficients in `N` is the transpose of the boundary of `f` with coefficients in `L` up to the sign
`(-1) ^ ind_f p`, then for `i + k = n` the cohomology in degree `i` of the dual
`Hom_S(C_*(f; L), S)` of the Morse complex of `f` with coefficients in `L` is isomorphic to the
Morse homology of `-f` with coefficients in `N` in degree `k`, the cohomology of its Morse complex
in degree `-k`. -/
noncomputable def twistedMorseCohomologyEquivNegHomology {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).homology i ≃ₗ[S]
      ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).homology (-k) :=
  (CochainComplex.homologyIsoOfOffsetInt _ _
    (twistedMorseLinearDualHom.{uE, uM, w, v} 𝔬 hf 𝔬' e hMS)
    (linearDual_d_comp_twistedMorseLinearDualHom.{uE, uM, w, v} hf e htr hMS)
    (fun _ _ ↦ isIso_twistedMorseLinearDualHom.{uE, uM, w, v} hf e hMS) (by omega)).toLinearEquiv

/-- **Poincaré duality for a transposed boundary on classes.** For `i + k = n`, the identification
`twistedMorseCohomologyEquivNegHomology` sends the class of a cocycle `α` of the dual complex to the
class of the cycle of `-f` read off from `α` by `twistedMorseLinearDualHom`. -/
theorem twistedMorseCohomologyEquivNegHomology_homologyπ {i k : ℤ}
    (hik : i + k = finrank ℝ E)
    (x : (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).cycles i) :
    twistedMorseCohomologyEquivNegHomology.{uE, uM, w, v} hf e htr hMS hik
        ((CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).homologyπ i x) =
      ((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).homologyπ (-k)
        (((hMS.neg hf).twistedMorseComplex hf.neg 𝔬' N).liftCycles
          ((CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).iCycles i ≫
            twistedMorseLinearDualHom.{uE, uM, w, v} 𝔬 hf 𝔬' e hMS i (-k))
          (-k + 1) (by simp)
          (by rw [Category.assoc,
            ← linearDual_d_comp_twistedMorseLinearDualHom.{uE, uM, w, v} hf e htr hMS rfl rfl,
            HomologicalComplex.iCycles_d_assoc, zero_comp]) x) := by
  rw [twistedMorseCohomologyEquivNegHomology, Iso.toLinearEquiv_apply,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfOffsetInt_hom
    _ _ _ _ _ _) x

end Complex

variable {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X} (hf : IsMorse 𝓘(ℝ, E) f)

/-! ### Poincaré duality on oriented manifolds, with coefficients in `L^∨` -/

section Oriented

variable {S : Type (max uM w)} [CommRing S]
  {L : LocalCoefficientSystem.{max uM w, uM, w} S (TopCat.of M)}
  (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E))) (hMS : hX.IsMorseSmale)

/-- **Poincaré duality with local coefficients on an oriented manifold.** On a compact manifold of
dimension `n` oriented by `oM`, for `i + k = n`, the Morse cohomology of `f` with coefficients in
`L`, the cohomology of `Hom_S(C_*(f; L), S)`, in degree `i` is isomorphic to the Morse homology of
`-f`, for the pseudo-gradient `-X` and the dual orientation data `𝔬.dual hX hf oM`, with
coefficients in the dual system `L^∨` in degree `k`. -/
noncomputable def IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).homology i ≃ₗ[S]
      ((hMS.neg hf).twistedMorseComplex hf.neg (𝔬.dual hX hf oM) L.dual).homology (-k) :=
  twistedMorseCohomologyEquivNegHomology.{uE, uM, w, uM} hf (fun _ ↦ LinearEquiv.refl S _)
    (hMS.twistedMorseBoundary_dual_apply 𝔬 hf oM L) hMS hik

/-- Poincaré duality on an oriented manifold is `twistedMorseCohomologyEquivNegHomology` for the
identity identifications of the fibres of `L^∨`; it is computed on classes by
`twistedMorseCohomologyEquivNegHomology_homologyπ`. -/
theorem IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology_def {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    hMS.twistedMorseCohomologyEquivNegDualHomology hf oM hik =
      twistedMorseCohomologyEquivNegHomology.{uE, uM, w, uM} hf (fun _ ↦ LinearEquiv.refl S _)
        (hMS.twistedMorseBoundary_dual_apply 𝔬 hf oM L) hMS hik := by
  rw [IsMorseSmale.twistedMorseCohomologyEquivNegDualHomology]

end Oriented

/-! ### Poincaré duality with coefficients in `L^∨ ⊗ o(TM)` -/

section Nonorientable

variable {S : Type (max uM uE)} [CommRing S]
  {L : LocalCoefficientSystem.{max uM uE, uM, max uM uE} S (TopCat.of M)}

open MonoidalCategory

variable (o' : ∀ p : criticalPoints 𝓘(ℝ, E) (-f),
    Orientation ℝ ({i // ((𝔬.chart (Set.equivOfEq criticalPoints_neg p)).neg
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (Set.equivOfEq criticalPoints_neg p).property)).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) (-f) p)))
  (hMS : hX.IsMorseSmale)

/-- **Poincaré duality with local coefficients.** On a compact manifold of dimension `n`, not
assumed orientable, for `i + k = n`, the Morse cohomology of `f` with coefficients in `L`, the
cohomology of `Hom_S(C_*(f; L), S)`, in degree `i` is isomorphic to the Morse homology of `-f`, for
the pseudo-gradient `-X` and the orientation data `𝔬.neg hf o'`, with coefficients in
`L^∨ ⊗ o(TM)` in degree `k`. -/
noncomputable def IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    (CochainComplex.linearDual S (hMS.twistedMorseComplex hf 𝔬 L)).homology i ≃ₗ[S]
      ((hMS.neg hf).twistedMorseComplex hf.neg (𝔬.neg hf o')
        (L.dual ⊗ VectorBundleOrientationCover.signLocalSystem E
          (TangentSpace 𝓘(ℝ, E) : M → Type _) S (Fintype.card_fin (finrank ℝ E)))).homology
        (-k) :=
  twistedMorseCohomologyEquivNegHomology.{uE, uM, max uM uE, 0} hf _
    (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply 𝔬 hf o' L) hMS hik

/-- Poincaré duality with coefficients in `L^∨ ⊗ o(TM)` is `twistedMorseCohomologyEquivNegHomology`
for the fibre identifications `tensorSignLocalSystemFiberEquiv` of `L^∨ ⊗ o(TM)` with `L^∨` at the
critical points; it is computed on classes by `twistedMorseCohomologyEquivNegHomology_homologyπ`. -/
theorem IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology_def {i k : ℤ}
    (hik : i + k = finrank ℝ E) :
    hMS.twistedMorseCohomologyEquivNegDualTensorSignHomology hf o' hik =
      twistedMorseCohomologyEquivNegHomology.{uE, uM, max uM uE, 0} hf _
        (hMS.tensorSignLocalSystemFiberEquiv_twistedMorseBoundary_neg_dual_apply 𝔬 hf o' L) hMS
        hik := by
  rw [IsMorseSmale.twistedMorseCohomologyEquivNegDualTensorSignHomology]

end Nonorientable

end TauCeti.IsAdaptedPseudoGradient
