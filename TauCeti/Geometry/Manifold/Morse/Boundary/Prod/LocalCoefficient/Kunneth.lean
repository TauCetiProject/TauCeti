/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.LocalCoefficient.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.Algebra.Homology.Semisimple
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain
public import TauCeti.Algebra.Homology.PrincipalIdealRing
import TauCeti.Algebra.Homology.ModuleCat.Tensor

/-!
# The Künneth theorem for Morse homology with local coefficients

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X` and orientation data `𝔬`, and likewise `g`, `Y`, `𝔬'` on `N`. For local
coefficient systems `L` on `M` and `K` on `N` of modules over a commutative ring `S` whose
twisted Morse boundaries square to zero, the twisted Morse boundary of the separated sum
`f ∘ Prod.fst + g ∘ Prod.snd` with coefficients in the external tensor product `L ⊠ K` squares to
zero as well (`twistedMorseBoundary_comp_twistedMorseBoundary_prod` in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`), so the three Morse complexes with local
coefficients `𝒦` of `(f, X; L)`, `ℒ` of `(g, Y; K)` and `𝒫` of the product are defined
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`). They are cochain complexes in the
cohomological grading `C^{-n} = C_n`.

This file identifies `𝒫` with the tensor product complex `𝒦 ⊗ ℒ`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexTensorIso`): on the summand
`𝒦^p ⊗ ℒ^q` it is the external product of chains `c ⊗ d ↦ c ⊠ d`
(`TauCeti.twistedMorseChainProd`), whose value at `(x, y)` is `c x ⊗ d y`. That it commutes with
the differentials is the product formula `∂ (c ⊠ d) = ∂ c ⊠ d + ε c ⊠ ∂ d` of the twisted boundary
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_twistedMorseChainProd`): on a
chain `c` of cohomological degree `p` the parity sign `ε` is the Koszul sign `(-1) ^ p` of the
differential of the tensor product of cochain complexes. That it is an isomorphism in each degree
comes from the equivalence of all chains `C(L) ⊗ C(K) ≃ C(L ⊠ K)`
(`TauCeti.twistedMorseChainProdEquiv`) and the decomposition of chains by Morse index: the part of
cohomological degree `n` of `c ⊠ d` is the sum over `p` of the external products of the part of
`c` of degree `p` and the part of `d` of degree `n - p`
(`TauCeti.homogeneousComponent_twistedMorseGrading_twistedMorseChainProd`).

This is the analogue with local coefficients of the Künneth comparison for integral Morse homology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexTensorIso`).

Over a semisimple commutative ring `S`, for instance a field, the algebraic Künneth map is an
isomorphism (`HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`), and
transporting it along `twistedMorseComplexTensorIso` gives the **Künneth isomorphism for Morse
cohomology with local coefficients**

`⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K) ≅ H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)`

(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseHomologyKunnethIso`), whose restriction
to each summand is the homology cross product. Its construction follows the Künneth isomorphism for
mod-two Morse homology (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseHomologyKunnethIso`).

Over a principal ideal ring `S` without zero divisors, for instance `ℤ`, when every fibre of `K` is
a projective `S`-module, the terms of `ℒ` are projective
(`TauCeti.IsAdaptedPseudoGradient.projective_twistedMorseComplex_X`), so the Künneth sequence of
cochain complexes (`CochainComplex.homologyKunnethShortComplex_shortExact`) applies to `𝒦 ⊗ ℒ`.
Transported along `twistedMorseComplexTensorIso`, as for integral Morse homology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseHomologyKunnethShortComplex_shortExact`),
it gives the **Künneth short exact sequence of Morse cohomology with local coefficients**

`0 ⟶ ⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K) ⟶ H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)`
`  ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(f, X; L), H^q(g, Y; K)) ⟶ 0`

(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseHomologyKunnethShortComplex_shortExact`),
which splits when the fibres of `L` are projective as well
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseHomologyKunnethShortComplexSplitting`).
In the homological degrees `H_k = H^{-k}` its last term is
`⨁_{a + b = k - 1} Tor₁(H_a(f, X; L), H_b(g, Y; K))`: the `Tor₁` terms record the homology of the
product created by torsion in the Morse homology of the factors.

The manifolds are taken in `Type` and the fibres of the local systems in the universe of `S`, so
that the chain modules lie in the universe of `S`, where Mathlib's category of `S`-modules is
monoidal.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `twistedMorseComplexTensorIso`: the tensor product of the Morse complexes with coefficients in
  `L` and in `K` is isomorphic to the Morse complex of the product with coefficients in `L ⊠ K`,
  with `twistedMorseComplexTensorIso_hom_f_ιTensorObj_tmul` computing it on `c ⊗ d`.
* `twistedMorseHomologyKunnethIso`: the Künneth isomorphism over a semisimple ring.
* `twistedMorseHomologyToTor`: the map
  `H^n(f ∘ Prod.fst + g ∘ Prod.snd) ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(f; L), H^q(g; K))`.
* `twistedMorseHomologyKunnethShortComplex`,
  `twistedMorseHomologyKunnethShortComplex_shortExact`: the Künneth short exact sequence over a
  principal ideal ring, when the fibres of `K` are projective.
* `twistedMorseHomologyKunnethShortComplexSplitting`: its splitting when the fibres of `L` are
  projective as well.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product is the tensor
  product of the Morse complexes).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3 (the Künneth formula).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped ContDiff Manifold TensorProduct

universe w

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}
  {hX : IsAdaptedPseudoGradient f X} {hY : IsAdaptedPseudoGradient g Y}
  (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hg : IsMorse 𝓘(ℝ, E') g) (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
  {S : Type w} [CommRing S] (L : LocalCoefficientSystem.{w, 0, w} S (TopCat.of M))
  (K : LocalCoefficientSystem.{w, 0, w} S (TopCat.of N))
  (hsqL : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
  (hsqK : hY.twistedMorseBoundary 𝔬' K hg ∘ₗ hY.twistedMorseBoundary 𝔬' K hg = 0)

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- The external product of chains with coefficients in `L` and in `K`. -/
local notation "𝔅" =>
  twistedMorseChainProd f g L K (IsAdaptedPseudoGradient.mdifferentiable hX)
    (IsAdaptedPseudoGradient.mdifferentiable hY)

/-- The Morse complex of `(f, X)` with coefficients in `L`. -/
local notation "𝒦" => twistedMorseComplex hX 𝔬 L hf hsqL

/-- The Morse complex of `(g, Y)` with coefficients in `K`. -/
local notation "ℒ" => twistedMorseComplex hY 𝔬' K hg hsqK

/-- The twisted boundary of the product with coefficients in `L ⊠ K` squares to zero. -/
local notation "hsqP" =>
  twistedMorseBoundary_comp_twistedMorseBoundary_prod hf hg 𝔬 𝔬' L K hXs hYs hsqL hsqK

/-- The Morse complex of the separated sum with the product field, the product orientation data
and coefficients in `L ⊠ K`. -/
local notation "𝒫" =>
  twistedMorseComplex (hX.prod hY) (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (L.externalTensor K) (IsMorse.comp_fst_add_comp_snd_chartedSpaceProd hf hg) hsqP

variable {hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK}

/-! ### The comparison in each degree -/

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison map on the summand `𝒦^p ⊗ ℒ^q`, sending `c ⊗ d` to `c ⊠ d`. -/
private def toProdBilin (p q n : ℤ) (h : p + q = n) :
    (𝒦).X p →ₗ[S] (ℒ).X q →ₗ[S] (𝒫).X n :=
  LinearMap.codRestrict₂
    ((𝔅).compl₁₂ (twistedMorseComplexToChains hsqL p) (twistedMorseComplexToChains hsqK q))
    (twistedMorseComplexToChains hsqP n) (twistedMorseComplexToChains_injective n) fun c d ↦
      ⟨twistedMorseComplexOfChains hsqP n
          (𝔅 (twistedMorseComplexToChains hsqL p c) (twistedMorseComplexToChains hsqK q d)),
        -- Terms mentioning the product field cannot be rewritten, since its tangent spaces are
        -- those of the product model, so the steps are chained with `Eq.trans`.
        (twistedMorseComplexToChains_ofChains n _).trans (homogeneousComponent_apply_of_mem _
          (twistedMorseChainProd_mem_twistedMorseGrading L K (hf.contMDiff.of_le (by norm_num))
            (hg.contMDiff.of_le (by norm_num)) h (twistedMorseComplexToChains_mem p c)
              (twistedMorseComplexToChains_mem q d)))⟩

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison map from the tensor product of the Morse complexes with coefficients in `L` and
in `K` to the Morse complex of the product with coefficients in `L ⊠ K`, in degree `n`. -/
private def toProd (n : ℤ) : (𝒦 ⊗ ℒ).X n ⟶ (𝒫).X n :=
  mapBifunctorDesc fun p q h ↦
    ModuleCat.ofHom (TensorProduct.lift (toProdBilin hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK p q n h))

private theorem toProd_ιTensorObj_apply (p q n : ℤ) (h : p + q = n)
    (z : (𝒦).X p ⊗[S] (ℒ).X q) :
    (toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom ((ιTensorObj 𝒦 ℒ p q n h).hom z) =
      TensorProduct.lift (toProdBilin hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK p q n h) z :=
  congr($(ι_mapBifunctorDesc (K₁ := 𝒦) (K₂ := ℒ) (F := curriedTensor (ModuleCat S))
    (c := ComplexShape.up ℤ) (fun p q h ↦ ModuleCat.ofHom (TensorProduct.lift
      (toProdBilin hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK p q n h))) p q h).hom z)

/-- Read among all chains, the comparison map sends `c ⊗ d` to the external product `c ⊠ d`. -/
private theorem toChains_toProd_ιTensorObj_tmul (p q n : ℤ) (h : p + q = n) (c : (𝒦).X p)
    (d : (ℒ).X q) :
    twistedMorseComplexToChains hsqP n ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d))) =
      𝔅 (twistedMorseComplexToChains hsqL p c) (twistedMorseComplexToChains hsqK q d) := by
  rw [toProd_ιTensorObj_apply, TensorProduct.lift.tmul]
  exact LinearMap.codRestrict₂_apply _ _ _ _ c d

variable (hf) in
/-- The cohomological degrees `-ind x` of the critical points `x` of `f`, a finite set. -/
private def degreeSet : Finset ℤ :=
  (hf.finite_criticalPoints.image fun x : M ↦ -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)).toFinset

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem neg_mem_degreeSet (x : criticalPoints 𝓘(ℝ, E) f) :
    -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) ∈ degreeSet hf := by
  rw [degreeSet, Set.Finite.mem_toFinset]
  exact ⟨x, x.property, rfl⟩

variable (hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The decomposition of a tensor product of chains by Morse index: `c ⊗ d` goes to the sum over
the degrees `p` of the tensor products of the parts of `c` of degree `p` and of `d` of degree
`n - p`. -/
private def fromTensorChains (n : ℤ) :
    (((x : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (x : M))) ⊗[S]
      ((y : criticalPoints 𝓘(ℝ, E') g) → K.obj (FundamentalGroupoid.mk (y : N)))) →ₗ[S]
      (𝒦 ⊗ ℒ).X n :=
  ∑ p ∈ degreeSet hf, (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom ∘ₗ
    TensorProduct.map (twistedMorseComplexOfChains hsqL p)
      (twistedMorseComplexOfChains hsqK (n - p))

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison map from the Morse complex of the product with coefficients in `L ⊠ K` to the
tensor product of the Morse complexes, in degree `n`: a chain of the product is written in
`C(L) ⊗ C(K)` and decomposed by Morse index. -/
private def fromProd (n : ℤ) : (𝒫).X n ⟶ (𝒦 ⊗ ℒ).X n :=
  haveI := hf.finite_criticalPoints.to_subtype
  haveI := hg.finite_criticalPoints.to_subtype
  ModuleCat.ofHom <| fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n ∘ₗ
    (twistedMorseChainProdEquiv f g L K hX.mdifferentiable hY.mdifferentiable).symm.toLinearMap ∘ₗ
      twistedMorseComplexToChains hsqP n

/-! ### The comparison is an isomorphism in each degree -/

/-- Decomposing by Morse index the tensor product of the chains of an element of degree `p` and of
an element of degree `q`, the only part is the summand of degrees `p` and `q`. -/
private theorem ιTensorObj_tmul_fromChains_toChains {p q q' n : ℤ} (h : p + q = n)
    (h' : p + q' = n) (c : (𝒦).X p) (d : (ℒ).X q) :
    (ιTensorObj 𝒦 ℒ p q' n h').hom
        (c ⊗ₜ[S] twistedMorseComplexOfChains hsqK q' (twistedMorseComplexToChains hsqK q d)) =
      (ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d) := by
  obtain rfl : q' = q := by omega
  rw [twistedMorseComplexOfChains_toChains]

/-- Read among all chains, the comparison map sends the decomposition of `w` by Morse index to the
part of index `-n` of the image of `w` among the chains with coefficients in `L ⊠ K`. -/
private theorem toChains_toProd_fromTensorChains (n : ℤ)
    (w : ((x : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (x : M))) ⊗[S]
      ((y : criticalPoints 𝓘(ℝ, E') g) → K.obj (FundamentalGroupoid.mk (y : N)))) :
    twistedMorseComplexToChains hsqP n ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        (fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n w)) =
      DFunLike.coe (homogeneousComponent
        (twistedMorseGrading (E := E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (L.externalTensor K)) n)
        (TensorProduct.lift 𝔅 w) := by
  induction w using TensorProduct.inductionOn with
  | tmul c d =>
    have hsum : fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n (c ⊗ₜ[S] d) =
        ∑ p ∈ degreeSet hf, (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom
          (twistedMorseComplexOfChains hsqL p c ⊗ₜ[S]
            twistedMorseComplexOfChains hsqK (n - p) d) := by
      rw [fromTensorChains, LinearMap.sum_apply]
      -- The summands are maps out of the tensor products of the terms of `𝒦` and `ℒ`, which are
      -- tensor products only up to unfolding, so `TensorProduct.map_tmul` is applied with `exact`.
      exact Finset.sum_congr rfl fun p _ ↦ congrArg _ (TensorProduct.map_tmul _ _ _ _)
    -- Terms mentioning the product field cannot be rewritten, so the steps on the product side
    -- are chained with `Eq.trans`.
    refine (congrArg (fun z ↦ twistedMorseComplexToChains hsqP n
      ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom z)) hsum).trans <|
        (congrArg (twistedMorseComplexToChains hsqP n) (map_sum _ _ _)).trans <|
          (map_sum _ _ _).trans ?_
    refine (Finset.sum_congr rfl fun p _ ↦ (toChains_toProd_ιTensorObj_tmul _ _ _ _ _ _).trans
      (by rw [twistedMorseComplexToChains_ofChains, twistedMorseComplexToChains_ofChains])).trans
        ?_
    exact (homogeneousComponent_twistedMorseGrading_twistedMorseChainProd L K
      (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)) neg_mem_degreeSet n c
        d).symm.trans
        (congrArg _ (TensorProduct.lift.tmul _ _).symm)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (by rw [← map_add, ← map_add]))

/-- The comparison map followed by its inverse is the identity on `c ⊗ d`. -/
private theorem fromProd_toProd_ιTensorObj_tmul (p q n : ℤ) (h : p + q = n) (c : (𝒦).X p)
    (d : (ℒ).X q) :
    (fromProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
          ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d))) =
      (ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d) := by
  have := hf.finite_criticalPoints.to_subtype
  have := hg.finite_criticalPoints.to_subtype
  -- The inverse writes `c ⊠ d` back as `c ⊗ d` among all chains, then decomposes it by degree.
  have hE : (twistedMorseChainProdEquiv f g L K hX.mdifferentiable hY.mdifferentiable).symm
      (twistedMorseComplexToChains hsqP n ((toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom
        ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d)))) =
        twistedMorseComplexToChains hsqL p c ⊗ₜ[S] twistedMorseComplexToChains hsqK q d :=
    (LinearEquiv.symm_apply_eq _).2 ((toChains_toProd_ιTensorObj_tmul p q n h c d).trans
      (twistedMorseChainProdEquiv_tmul _ _ _ _).symm)
  refine (congrArg (fromTensorChains hf hg 𝔬 𝔬' L K hsqL hsqK n) hE).trans ?_
  rw [fromTensorChains, LinearMap.sum_apply, Finset.sum_eq_single p]
  -- The summands are maps out of the tensor products of the terms of `𝒦` and `ℒ`, which are
  -- objects of `ModuleCat` whose underlying modules are tensor products only up to unfolding, so
  -- `LinearMap.comp_apply` does not rewrite them; they are compared with `exact` instead.
  · exact (congrArg (fun x ↦ (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom
      (x ⊗ₜ[S] twistedMorseComplexOfChains hsqK (n - p) (twistedMorseComplexToChains hsqK q d)))
        (twistedMorseComplexOfChains_toChains p c)).trans
          (ιTensorObj_tmul_fromChains_toChains h _ c d)
  · intro p' _ hp'
    exact (congrArg (fun x ↦ (ιTensorObj 𝒦 ℒ p' (n - p') n (by omega)).hom
      (x ⊗ₜ[S] twistedMorseComplexOfChains hsqK (n - p') (twistedMorseComplexToChains hsqK q d)))
        (twistedMorseComplexOfChains_toChains_of_ne hp' c)).trans
          (by rw [TensorProduct.zero_tmul, map_zero])
  · -- If no critical point of `f` has index `-p`, then `c = 0`.
    intro hp
    have hc : twistedMorseComplexToChains hsqL p c = 0 := funext fun x ↦ by
      by_cases hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = -p
      · refine absurd ?_ hp
        rw [show p = -(manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) by omega]
        exact neg_mem_degreeSet x
      · exact mem_twistedMorseGrading_iff.1 (twistedMorseComplexToChains_mem p c) x hx
    exact (congrArg (fun x ↦ (ιTensorObj 𝒦 ℒ p (n - p) n (by omega)).hom
      (twistedMorseComplexOfChains hsqL p x ⊗ₜ[S]
        twistedMorseComplexOfChains hsqK (n - p) (twistedMorseComplexToChains hsqK q d))) hc).trans
          (by rw [map_zero, TensorProduct.zero_tmul, map_zero])

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The comparison in degree `n` is an isomorphism. -/
private def degreeIso (n : ℤ) : (𝒦 ⊗ ℒ).X n ≅ (𝒫).X n where
  hom := toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n
  inv := fromProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n
  -- Applied to `z`, the composite `toProd ≫ fromProd` is `fromProd (toProd z)` and the identity
  -- `(𝟙 _).hom z` is `z`, both by definition.
  hom_inv_id := tensorObj_X_hom_ext fun p q h c d ↦
    fromProd_toProd_ιTensorObj_tmul p q n h c d
  inv_hom_id := by
    have := hf.finite_criticalPoints.to_subtype
    have := hg.finite_criticalPoints.to_subtype
    refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ twistedMorseComplexToChains_injective n ?_
    -- Among all chains, the composite is the part of degree `n` of `x`, which is `x`.
    have hE :
        (twistedMorseChainProdEquiv f g L K hX.mdifferentiable hY.mdifferentiable).toLinearMap =
          TensorProduct.lift 𝔅 :=
      TensorProduct.ext' fun c d ↦ twistedMorseChainProdEquiv_tmul L K c d
    exact (toChains_toProd_fromTensorChains n _).trans <|
      (congrArg (homogeneousComponent
        (twistedMorseGrading (E := E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (L.externalTensor K)) n)
          ((LinearMap.congr_fun hE _).symm.trans (LinearEquiv.apply_symm_apply _ _))).trans
          (homogeneousComponent_apply_of_mem _ (twistedMorseComplexToChains_mem n x))

/-! ### The comparison commutes with the differentials -/

/-- The comparison maps commute with the differentials. -/
private theorem toProd_comm (n : ℤ) :
    toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n ≫ (𝒫).d n (n + 1) =
      (𝒦 ⊗ ℒ).d n (n + 1) ≫ toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK (n + 1) := by
  refine tensorObj_X_hom_ext fun p q h c d ↦ twistedMorseComplexToChains_injective (n + 1) ?_
  -- On the product side, the boundary of `c ⊠ d` is `∂ c ⊠ d + ε c ⊠ ∂ d`, and `ε c = (-1) ^ p c`
  -- for `c` of degree `p`. Terms mentioning the product field cannot be rewritten, since its
  -- tangent spaces are those of the product model, so these steps are chained with `Eq.trans`.
  refine ((twistedMorseComplexToChains_d rfl _).trans <|
    (congrArg _ (toChains_toProd_ιTensorObj_tmul p q n h c d)).trans <|
      hXs.twistedMorseBoundary_twistedMorseChainProd hf hg 𝔬 𝔬' L K hYs _ _).trans ?_
  -- On the tensor product side, the differential on `c ⊗ d` is `d c ⊗ d + (-1) ^ p c ⊗ d d`.
  have hR := congrArg (fun φ ↦ twistedMorseComplexToChains hsqP (n + 1) (φ.hom (c ⊗ₜ[S] d)))
    (ιTensorObj_tensor_d'_assoc 𝒦 ℒ h rfl rfl rfl (toProd hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK (n + 1)))
  refine Eq.trans ?_ hR.symm
  simp only [Preadditive.add_comp, Category.assoc, ModuleCat.hom_add, LinearMap.add_apply,
    Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, map_add, map_zsmul,
    neg_one_pow_morseIndex_smul_of_mem_twistedMorseGrading (twistedMorseComplexToChains_mem p c)]
  -- The two terms are compared separately, again by `Eq.trans` on the product side.
  refine congrArg₂ (· + ·) ?_ (congrArg (_ • ·) ?_)
  · exact ((toChains_toProd_ιTensorObj_tmul _ _ _ _ _ d).trans
      (congrArg (fun x ↦ 𝔅 x _) (twistedMorseComplexToChains_d rfl c))).symm
  · exact ((toChains_toProd_ιTensorObj_tmul _ _ _ _ c _).trans
      (congrArg (𝔅 _) (twistedMorseComplexToChains_d rfl d))).symm

/-! ### The tensor product of the Morse complexes with local coefficients -/

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- **The Morse complex of a product with local coefficients is the tensor product of the Morse
complexes.** For Morse–Smale pseudo-gradients `X` on `M` and `Y` on `N`, adapted to Morse functions
`f` and `g`, with orientation data `𝔬` and `𝔬'`, and local coefficient systems `L` on `M` and `K`
on `N` whose twisted Morse boundaries square to zero, the tensor product of the Morse complexes of
`(f, X)` with coefficients in `L` and of `(g, Y)` with coefficients in `K` is isomorphic to the
Morse complex of the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` with the product field `(X, Y)`,
the product orientation data `𝔬.prod 𝔬'` and coefficients in `L ⊠ K`. On `c ⊗ d` it is the
external product `c ⊠ d` of chains
(`twistedMorseComplexTensorIso_hom_f_ιTensorObj_tmul`). -/
def twistedMorseComplexTensorIso : 𝒦 ⊗ ℒ ≅ 𝒫 :=
  Hom.isoOfComponents (degreeIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) <| by
    rintro n _ rfl
    exact toProd_comm n

/-- `twistedMorseComplexTensorIso` sends `c ⊗ d` to the external product `c ⊠ d` of chains, read
among all chains with coefficients in `L ⊠ K`. -/
theorem twistedMorseComplexTensorIso_hom_f_ιTensorObj_tmul (p q n : ℤ) (h : p + q = n)
    (c : (𝒦).X p) (d : (ℒ).X q) :
    (twistedMorseComplexXEquiv (IsMorse.comp_fst_add_comp_snd_chartedSpaceProd hf hg) hsqP n
        ((((twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK).hom.f n).hom
          ((ιTensorObj 𝒦 ℒ p q n h).hom (c ⊗ₜ[S] d)))) :
        (P : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)) →
          (L.externalTensor K).obj (FundamentalGroupoid.mk (P : M × N))) =
      𝔅 (twistedMorseComplexXEquiv hf hsqL p c) (twistedMorseComplexXEquiv hg hsqK q d) :=
  (twistedMorseComplexToChains_apply n _).symm.trans <|
    (toChains_toProd_ιTensorObj_tmul p q n h c d).trans <| by
      rw [twistedMorseComplexToChains_apply, twistedMorseComplexToChains_apply]

/-! ### The Künneth isomorphism over a semisimple ring -/

section Kunneth

variable [IsSemisimpleRing S]

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- **The Künneth isomorphism for Morse cohomology with local coefficients**
`⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K) ≅ H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)`,
over a semisimple commutative ring `S`, for instance a field. It is the algebraic Künneth map of
the Morse complexes with coefficients in `L` and in `K`, induced by the homology cross product,
which is an isomorphism over `S`, followed by the map induced on cohomology by the isomorphism
`twistedMorseComplexTensorIso` of cochain complexes. -/
def twistedMorseHomologyKunnethIso (n : ℤ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (𝒦).homology p) (fun q ↦ (ℒ).homology q) n ≅
      (𝒫).homology n :=
  asIso (homologyKunneth 𝒦 ℒ n) ≪≫
    (homologyFunctor _ _ n).mapIso (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK)

/-- On the summand `H^p(f, X; L) ⊗ H^q(g, Y; K)`, the Künneth isomorphism is the homology cross
product followed by the map induced by `twistedMorseComplexTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_twistedMorseHomologyKunnethIso_hom (p q n : ℤ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (𝒦).homology p) (fun q ↦ (ℒ).homology q) p q n h ≫
        (twistedMorseHomologyKunnethIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).hom =
      homologyCross 𝒦 ℒ p q n h ≫
        homologyMap (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK).hom n :=
  -- The Künneth isomorphism is by definition the Künneth map followed by the induced map on
  -- cohomology; its defining equation is applied up to unfolding.
  ι_homologyKunneth_assoc 𝒦 ℒ n p q h _

end Kunneth

/-! ### The Künneth theorem over a principal ideal ring -/

section TorKunneth

variable [NoZeroDivisors S] [IsPrincipalIdealRing S] [∀ y, Module.Projective S (K.obj y)]

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The map `H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K) ⟶
⨁_{p + q = n + 1} Tor₁(H^p(f, X; L), H^q(g, Y; K))` of the Künneth sequence of Morse cohomology
with local coefficients: the map induced on cohomology by the inverse of
`twistedMorseComplexTensorIso`, followed by the map to `Tor₁` of the algebraic Künneth sequence of
cochain complexes (`CochainComplex.homologyToTor`). -/
def twistedMorseHomologyToTor (n : ℤ) :
    (𝒫).homology n ⟶ CochainComplex.homologyTor 𝒦 ℒ (n + 1) :=
  homologyMap (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK).inv n ≫
    CochainComplex.homologyToTor 𝒦 ℒ n

/-- The map induced by `twistedMorseComplexTensorIso` followed by the map to `Tor₁` of Morse
cohomology with local coefficients is the map to `Tor₁` of the algebraic Künneth sequence. -/
@[reassoc (attr := simp)]
theorem homologyMap_twistedMorseComplexTensorIso_hom_comp_twistedMorseHomologyToTor (n : ℤ) :
    homologyMap (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK).hom n ≫
        twistedMorseHomologyToTor hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n =
      CochainComplex.homologyToTor 𝒦 ℒ n := by
  rw [twistedMorseHomologyToTor, ← Category.assoc, ← homologyMap_comp, Iso.hom_inv_id,
    homologyMap_id, Category.id_comp]

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The Künneth short complex of Morse cohomology with local coefficients,
`⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K) ⟶ H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)`
`  ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(f, X; L), H^q(g, Y; K))`. Its first map is the homology cross
product (the algebraic Künneth map `HomologicalComplex.homologyKunneth`) followed by the map induced
by `twistedMorseComplexTensorIso`, and its second map is `twistedMorseHomologyToTor`. -/
abbrev twistedMorseHomologyKunnethShortComplex (n : ℤ) : ShortComplex (ModuleCat.{w} S) :=
  ShortComplex.mk
    (homologyKunneth 𝒦 ℒ n ≫
      homologyMap (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK).hom n)
    (twistedMorseHomologyToTor hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n) <| by
      rw [Category.assoc,
        homologyMap_twistedMorseComplexTensorIso_hom_comp_twistedMorseHomologyToTor,
        CochainComplex.homologyKunneth_comp_homologyToTor]

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- The algebraic Künneth short complex of the Morse complexes with local coefficients is that of
Morse cohomology with local coefficients, through the isomorphism induced on cohomology by
`twistedMorseComplexTensorIso`. -/
private def kunnethShortComplexIso (n : ℤ) :
    CochainComplex.homologyKunnethShortComplex 𝒦 ℒ n ≅
      twistedMorseHomologyKunnethShortComplex hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n :=
  ShortComplex.isoMk (Iso.refl _)
    ((homologyFunctor _ _ n).mapIso (twistedMorseComplexTensorIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK))
    (Iso.refl _) (Category.id_comp _)
    ((homologyMap_twistedMorseComplexTensorIso_hom_comp_twistedMorseHomologyToTor n).trans
      (Category.comp_id _).symm)

/-- **The Künneth theorem for Morse cohomology with local coefficients.** For Morse–Smale
pseudo-gradients `X` on `M` and `Y` on `N` with orientation data, over a principal ideal ring `S`
without zero divisors, such as `ℤ`, and local coefficient systems `L` on `M` and `K` on `N` whose
twisted Morse boundaries square to zero, where every fibre of `K` is a projective `S`-module, the
sequence

`0 ⟶ ⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K) ⟶ H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)`
`  ⟶ ⨁_{p + q = n + 1} Tor₁(H^p(f, X; L), H^q(g, Y; K)) ⟶ 0`

of Morse cohomology with local coefficients, with the product field and the product orientation
data on `M × N`, is exact. In the homological degrees `H_k = H^{-k}` of Morse homology with local
coefficients, its last term is `⨁_{a + b = k - 1} Tor₁(H_a(f, X; L), H_b(g, Y; K))`. -/
theorem twistedMorseHomologyKunnethShortComplex_shortExact (n : ℤ) :
    (twistedMorseHomologyKunnethShortComplex hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).ShortExact :=
  ShortComplex.shortExact_of_iso (kunnethShortComplexIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n)
    (CochainComplex.homologyKunnethShortComplex_shortExact 𝒦 ℒ n)

variable [∀ x, Module.Projective S (L.obj x)]

variable (hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK) in
/-- **The Künneth sequence of Morse cohomology with local coefficients splits** when the fibres of
`L` are projective as well, so that `H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); L ⊠ K)` is the direct
sum of `⨁_{p + q = n} H^p(f, X; L) ⊗ H^q(g, Y; K)` and
`⨁_{p + q = n + 1} Tor₁(H^p(f, X; L), H^q(g, Y; K))`.
The splitting is transported from that of the algebraic Künneth sequence
(`CochainComplex.homologyKunnethShortComplexSplitting`), which is built from chosen splittings of
the cycles and is not natural. -/
def twistedMorseHomologyKunnethShortComplexSplitting (n : ℤ) :
    (twistedMorseHomologyKunnethShortComplex hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n).Splitting :=
  (CochainComplex.homologyKunnethShortComplexSplitting 𝒦 ℒ n).ofIso
    (kunnethShortComplexIso hXs hYs hf hg 𝔬 𝔬' L K hsqL hsqK n)

end TorKunneth

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
