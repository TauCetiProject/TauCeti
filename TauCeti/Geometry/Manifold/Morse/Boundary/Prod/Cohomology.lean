/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Prod
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology
import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional

/-!
# The cross product on integral Morse cohomology

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a Morse–Smale
pseudo-gradient adapted to `f`, and likewise `g`, `Y` on `N`, with orientation data `𝔬` and `𝔬'`
of their unstable manifolds, and let `R` be a commutative ring. On `M × N` the separated sum
`f ∘ Prod.fst + g ∘ Prod.snd` carries the product field `(X, Y)` and the product orientation data
`𝔬.prod 𝔬'`, and its integral Morse complex is the tensor product of those of the factors, with
the Koszul sign `∂ (p ⊗ q) = ∂ p ⊗ q + (-1) ^ ind p p ⊗ ∂ q`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseChainProdEquiv_comp_signedMorseBoundary`).
This file dualizes this identification to the graded integral Morse cochain complexes
`C^n_M(f; R) = Hom_ℤ(CM_n(f; ℤ), R)`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplex`) and constructs the cross product

`H^i(f, X; R) × H^j(g, Y; R) → H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); R)`, `i + j = n`,

on integral Morse cohomology.

**Cochains.** The cross product `a × b` of linear forms on the Morse chains of `f` and of `g`
(`TauCeti.morseCrossProduct`) is the linear form `(p, q) ↦ a p * b q` on the Morse chains of the
separated sum. For integral cochains `a` of degree `i` of `f` and `b` of degree `j` of `g`, and
`i + j = n`, the cochain `a × b` of degree `n` of the separated sum
(`TauCeti.signedMorseCochainCrossProduct`) is the cross product of their extensions to linear
forms on all Morse chains (`TauCeti.signedMorseCochainExtension`), restricted to the chains of
index `n` (`TauCeti.signedMorseCochainRestriction`). It takes the value `a p * b q` at a critical
point `(p, q)` with `ind p = i` and `ind q = j` (`TauCeti.signedMorseCochainCrossProduct_single`)
and vanishes at the critical points `(p, q)` of index `n` with `ind p ≠ i`
(`TauCeti.signedMorseCochainCrossProduct_single_of_ne`).

**The Leibniz rule.** Dualizing the Koszul boundary of the product, the cross product of linear
forms satisfies `δ(a × b) = δa × b + (-1) ^ k a × δb` for `a` of degree `k`, where `δa = a ∘ ∂` is
the Morse coboundary (`IsMorseSmale.morseCrossProduct_comp_signedMorseBoundary`; here and below
the names are in the namespace `TauCeti.IsAdaptedPseudoGradient`). For graded cochains this is the
graded Leibniz rule

`δ(a × b) = δa × b + (-1) ^ i a × δb`

(`IsMorseSmale.signedMorseCochainCrossProduct_comp_signedMorseBoundaryAt` and, for the
coboundaries of the cochain complexes,
`IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainCrossProduct`).
Unlike the Leibniz rule of the cup product, it needs no hypothesis beyond the Morse–Smale condition:
the Koszul formula for the boundary of a product is a theorem.

**Cohomology.** When the integral boundaries of the factors square to zero, so does that of the
product (`IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary_prod`), and the cross product
descends to an `R`-bilinear map on cohomology, the **Morse cohomology cross product**
(`IsMorseSmale.signedMorseCohomologyCrossProduct`). It sends the classes of two cocycles to the
class of their cross product (`IsMorseSmale.signedMorseCohomologyCrossProduct_homologyπ`). It is
the instance for the integral Morse cochain complexes of the product on the cohomology of cochain
complexes of modules `TauCeti.CochainComplex.moduleCatHomologyMap₂`.

**Cup products of cross products.** The integral Morse cup product of cross products of linear
forms on the chains of a product is the cross product of the cup products of the factors, with
the Koszul sign of moving the second factor of the first form past the first factor of the second
(`signedMorseCupProduct_morseCrossProduct`). Since the cross and cup products of linear forms of
fixed degrees have the sum of the degrees (`TauCeti.morseCrossProduct_apply_single_eq_zero`,
`signedMorseCupProduct_apply_single_eq_zero`), restricting them to one index and extending back
changes nothing (`TauCeti.signedMorseCochainExtension_signedMorseCochainRestriction`), and the same
formula holds for graded cochains: for `b` of degree `l` and `c` of degree `k'`,

`(a × b) ∪ (c × d) = (-1) ^ (k' * l) (a ∪ c) × (b ∪ d)`

(`signedMorseCochainCupProduct_signedMorseCochainCrossProduct`). When the integral Morse diagonals
of the factors are chain maps for the Koszul differentials, so is that of the product
(`signedMorseDiagonalMap_comp_signedMorseBoundary_prod`), and the formula descends to integral
Morse cohomology (`signedMorseCohomologyCupProduct_signedMorseCohomologyCrossProduct`): the cross
product `H^*(M) ⊗ H^*(N) → H^*(M × N)` is multiplicative for the Koszul sign rule of the tensor
product of graded rings.

## Main definitions

* `TauCeti.signedMorseCochainCrossProduct`: the cross product of integral Morse cochains of
  degrees `i` and `j`, a cochain of degree `i + j` of the separated sum.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCrossProduct`: the cross
  product on integral Morse cohomology.

## Main results

* `TauCeti.signedMorseCochainCrossProduct_single`,
  `TauCeti.signedMorseCochainCrossProduct_single_of_ne`: the values of the cross product of
  cochains.
* `TauCeti.signedMorseCochainExtension_signedMorseCochainCrossProduct`: the extension of a cross
  product of cochains is the cross product of their extensions.
* `TauCeti.signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right`,
  `TauCeti.signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left`: the extension of
  the cross product of a cochain with the unit cocycle, on either side, is the cross product with
  the augmentation.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `morseCrossProduct_comp_signedMorseBoundary`: the Leibniz rule for the cross product of linear
  forms.
* `signedMorseBoundary_morseChainProdEquiv_symm_tmul_signedMorseFundamentalChain`: the cross
  product of the fundamental chains of the factors is a cycle.
* `signedMorseCochainCrossProduct_comp_signedMorseBoundaryAt`,
  `signedMorseCochainComplex_d_signedMorseCochainCrossProduct`: the graded Leibniz rule.
* `signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_of_finrank_le`,
  `signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_of_finrank_le`: the cross
  product of a cochain of top degree with the unit cocycle, on either side, is a cocycle.
* `signedMorseCohomologyCrossProduct_homologyπ`: the cross product of the classes of two cocycles is
  the class of their cross product.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_of_finrank_eq_one`,
  `signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_of_finrank_eq_one`: the
  same on a product of one-dimensional manifolds, for every pair of adapted pseudo-gradients.
* `signedMorseCochainCupProduct_signedMorseCochainCrossProduct`: the cup product of cross products
  of cochains.
* `signedMorseCohomologyCupProduct_signedMorseCohomologyCrossProduct`: the cup product of cross
  products on cohomology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product, and Künneth)
  and §3 (Morse cohomology as the homology of the dual complex).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (the cup product on Morse cohomology induced by Y-shaped flow trees).
-/

public section

noncomputable section

universe u v w

open scoped ContDiff Manifold TensorProduct

namespace TauCeti

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

section

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M : Type u} {N : Type w} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E' N]

/-! ### The cross product of integral Morse cochains -/

section Cochain

variable (f : M → ℝ) (g : N → ℝ) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
  (hg : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g) (R : Type v) [CommRing R]

/-- **The cross product of integral Morse cochains** with coefficients in a commutative ring `R`.
For integral cochains `a` of degree `i` of `f` and `b` of degree `j` of `g`, with `i + j = n`, the
cochain `a × b` of degree `n` of the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` whose value at a
critical point `(p, q)` with `ind p = i` and `ind q = j` is `a p * b q`
(`TauCeti.signedMorseCochainCrossProduct_single`), and which vanishes at the other critical points
of index `n` (`TauCeti.signedMorseCochainCrossProduct_single_of_ne`). It is the cross product
`TauCeti.morseCrossProduct` of the extensions of `a` and `b` to `R`-linear forms on all Morse
chains, restricted to the chains of index `n`
(`TauCeti.signedMorseCochainCrossProduct_apply`). -/
def signedMorseCochainCrossProduct (i j n : ℕ) (_hn : i + j = n) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      (({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
        (({P : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) //
            manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (P : M × N) = n} →₀ ℤ)
          →ₗ[ℤ] R) :=
  ((morseCrossProduct f g R hf hg).compl₁₂ (signedMorseCochainExtension f R i)
      (signedMorseCochainExtension g R j)).compr₂
    (signedMorseCochainRestriction (f ∘ Prod.fst + g ∘ Prod.snd) R n)

variable {f g hf hg R}

/-- The cross product of cochains is the restriction of the cross product of their extensions to
linear forms on all Morse chains. -/
theorem signedMorseCochainCrossProduct_apply {i j n : ℕ} (hn : i + j = n)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainCrossProduct f g hf hg R i j n hn a b =
      signedMorseCochainRestriction (f ∘ Prod.fst + g ∘ Prod.snd) R n
        (morseCrossProduct f g R hf hg (signedMorseCochainExtension f R i a)
          (signedMorseCochainExtension g R j b)) :=
  (rfl)

/-- **The cross product of cochains at a critical point.** At the critical point `(p, q)` of the
separated sum, for `p` of index `i` and `q` of index `j`, the cross product `a × b` takes the value
`a p * b q`. -/
@[simp]
theorem signedMorseCochainCrossProduct_single {i j n : ℕ} (hn : i + j = n)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i})
    (q : {q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j})
    (hP : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)
      ((criticalPointsCompFstAddCompSndEquiv f g hf hg).symm (p.val, q.val) : M × N) = n) :
    signedMorseCochainCrossProduct f g hf hg R i j n hn a b
        (Finsupp.single ⟨(criticalPointsCompFstAddCompSndEquiv f g hf hg).symm (p.val, q.val), hP⟩
          1) =
      a (Finsupp.single p 1) * b (Finsupp.single q 1) := by
  rw [signedMorseCochainCrossProduct_apply, signedMorseCochainRestriction_single, one_smul,
    morseCrossProduct_apply_single, signedMorseCochainExtension_single_of_eq _ _ p.property,
    signedMorseCochainExtension_single_of_eq _ _ q.property, one_mul, one_mul]

/-- The cross product `a × b` of a cochain `a` of degree `i` with any cochain vanishes at the
critical points `(p, q)` of the separated sum with `ind p ≠ i`. -/
theorem signedMorseCochainCrossProduct_single_of_ne {i j n : ℕ} (hn : i + j = n)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j} →₀ ℤ) →ₗ[ℤ] R)
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ i)
    (q : criticalPoints 𝓘(ℝ, E') g)
    (hP : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)
      ((criticalPointsCompFstAddCompSndEquiv f g hf hg).symm (p, q) : M × N) = n) :
    signedMorseCochainCrossProduct f g hf hg R i j n hn a b
        (Finsupp.single ⟨(criticalPointsCompFstAddCompSndEquiv f g hf hg).symm (p, q), hP⟩ 1) =
      0 := by
  rw [signedMorseCochainCrossProduct_apply, signedMorseCochainRestriction_single, one_smul,
    morseCrossProduct_apply_single, signedMorseCochainExtension_single_of_ne _ _ hp, zero_mul]

/-- **The extension of a cross product of cochains.** The extension of the cross product `a × b` of
integral cochains of degrees `i` and `j` is the cross product of the extensions of `a` and `b`: the
latter already vanishes at the critical points of index other than `i + j`
(`TauCeti.morseCrossProduct_apply_single_eq_zero`). -/
theorem signedMorseCochainExtension_signedMorseCochainCrossProduct [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (hf' : IsMorse 𝓘(ℝ, E) f) (hg' : IsMorse 𝓘(ℝ, E') g) {i j n : ℕ}
    (hn : i + j = n)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension (f ∘ Prod.fst + g ∘ Prod.snd) R n
        (signedMorseCochainCrossProduct f g hf hg R i j n hn a b) =
      morseCrossProduct f g R hf hg (signedMorseCochainExtension f R i a)
        (signedMorseCochainExtension g R j b) := by
  rw [signedMorseCochainCrossProduct_apply]
  exact signedMorseCochainExtension_signedMorseCochainRestriction n fun _ hP ↦
    morseCrossProduct_apply_single_eq_zero hf' hg'
      (fun _ hp ↦ signedMorseCochainExtension_single_of_ne _ a hp 1)
      (fun _ hq ↦ signedMorseCochainExtension_single_of_ne _ b hq 1) (hn ▸ hP)

/-- The extension of the cross product `a × ε` of a cochain `a` of degree `i` with the unit cocycle
`ε` of `g` is the cross product of the extension of `a` with the augmentation of `g`. -/
theorem signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}
    (𝔬' : MorseOrientation g Y) (hf' : IsMorse 𝓘(ℝ, E) f) (hg' : IsMorse 𝓘(ℝ, E') g) {i : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension (f ∘ Prod.fst + g ∘ Prod.snd) R i
        (signedMorseCochainCrossProduct f g hf hg R i 0 i (add_zero i) a
          (𝔬'.signedMorseCochainUnit R)) =
      morseCrossProduct f g R hf hg (signedMorseCochainExtension f R i a)
        (𝔬'.signedMorseAugmentation R) := by
  rw [signedMorseCochainExtension_signedMorseCochainCrossProduct hf' hg',
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit]

/-- The extension of the cross product `ε × b` of the unit cocycle `ε` of `f` with a cochain `b` of
degree `j` is the cross product of the augmentation of `f` with the extension of `b`. -/
theorem signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
    (𝔬 : MorseOrientation f X) (hf' : IsMorse 𝓘(ℝ, E) f) (hg' : IsMorse 𝓘(ℝ, E') g) {j : ℕ}
    (b : ({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension (f ∘ Prod.fst + g ∘ Prod.snd) R j
        (signedMorseCochainCrossProduct f g hf hg R 0 j j (zero_add j)
          (𝔬.signedMorseCochainUnit R) b) =
      morseCrossProduct f g R hf hg (𝔬.signedMorseAugmentation R)
        (signedMorseCochainExtension g R j b) := by
  rw [signedMorseCochainExtension_signedMorseCochainCrossProduct hf' hg',
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit]

end Cochain

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g) (𝔬 : MorseOrientation f X)
  (𝔬' : MorseOrientation g Y) {R : Type v} [CommRing R]

/-! ### The Leibniz rule -/

include hXs hYs

/-- **The Leibniz rule for the cross product of linear forms.** For Morse–Smale pseudo-gradients
and the product orientation data, the cross product of a linear form `a` of degree `k` on the
Morse chains of `f`, vanishing on the critical points of index other than `k`, with any linear
form `b` on those of `g` satisfies `δ(a × b) = δa × b + (-1) ^ k a × δb`, where `δa = a ∘ ∂` is the
Morse coboundary. It is the transpose of the Koszul formula
`∂ (p ⊗ q) = ∂ p ⊗ q + (-1) ^ ind p p ⊗ ∂ q` for the boundary of the product. -/
theorem morseCrossProduct_comp_signedMorseBoundary {k : ℕ}
    {a : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (ha : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ k →
      a (Finsupp.single p 1) = 0)
    (b : (criticalPoints 𝓘(ℝ, E') g →₀ R) →ₗ[R] R) :
    morseCrossProduct f g R hX.mdifferentiable hY.mdifferentiable a b ∘ₗ
        (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      morseCrossProduct f g R hX.mdifferentiable hY.mdifferentiable
          (a ∘ₗ hX.signedMorseBoundary 𝔬 hf R) b +
        (-1 : ℤ) ^ k • morseCrossProduct f g R hX.mdifferentiable hY.mdifferentiable a
          (b ∘ₗ hY.signedMorseBoundary 𝔬' hg R) := by
  simp only [morseCrossProduct_def]
  rw [(LinearMap.cupProduct_comp_eq_iff_comp_eq_rTensor_add_map_comp _ _ _ _ _).2
    (hXs.morseChainProdEquiv_comp_signedMorseBoundary hf hg 𝔬 𝔬' hYs R) a b,
    a.comp_signEquiv_neg_one_pow_eq_smul ha,
    LinearMap.map_smul_of_tower, LinearMap.smul_apply]

/-- **The graded Leibniz rule for the cross product of integral Morse cochains.** For Morse–Smale
pseudo-gradients and the product orientation data, the cross product of integral cochains `a` of
degree `i` of `f` and `b` of degree `j` of `g` satisfies `δ(a × b) = δa × b + (-1) ^ i a × δb`,
where `δa = a ∘ ∂` is the Morse coboundary. -/
theorem signedMorseCochainCrossProduct_comp_signedMorseBoundaryAt {i j n : ℕ} (hn : i + j = n)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = j} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R i j n hn a b ∘ₗ
        (hX.prod hY).signedMorseBoundaryAt (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ n =
      signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R (i + 1) j (n + 1)
          ((Nat.succ_add i j).trans (congrArg Nat.succ hn))
          (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i) b +
        (-1 : ℤ) ^ i • signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R
          i (j + 1) (n + 1) ((Nat.add_succ i j).trans (congrArg Nat.succ hn)) a
          (b ∘ₗ hY.signedMorseBoundaryAt 𝔬' hg ℤ j) := by
  rw [signedMorseCochainCrossProduct_apply]
  -- The product field has its tangent spaces for the product model, so `rw` cannot rewrite the
  -- coboundary of the product; `Eq.trans` expands it.
  refine (signedMorseCochainRestriction_comp_signedMorseBoundaryAt (hX := hX.prod hY)
    (𝔬 := 𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf := hf.comp_fst_add_comp_snd_chartedSpaceProd hg) n _).trans ?_
  simp only [signedMorseCochainCrossProduct_apply,
    signedMorseCochainExtension_comp_signedMorseBoundaryAt,
    morseCrossProduct_comp_signedMorseBoundary hXs hYs hf hg 𝔬 𝔬'
      (fun _ hp ↦ signedMorseCochainExtension_single_of_ne _ a hp 1), map_add, map_zsmul]

/-- **The cross product of fundamental chains is a cycle.** For Morse–Smale pseudo-gradients, the
product orientation data and orientations `oM` of `M` and `oN` of `N`, the chain `[M] × [N]` of the
separated sum corresponding to `[M] ⊗ [N]` has boundary zero, by the Koszul formula
`∂ ([M] ⊗ [N]) = ∂ [M] ⊗ [N] ± [M] ⊗ ∂ [N]` and `∂ [M] = 0`, `∂ [N] = 0`. -/
theorem signedMorseBoundary_morseChainProdEquiv_symm_tmul_signedMorseFundamentalChain
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (Module.finrank ℝ E)))
    (oN : Manifold.Orientation 𝓘(ℝ, E') N (Fin (Module.finrank ℝ E'))) :
    (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        ((morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oM hf R ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oN hg R)) = 0 := by
  apply (morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).injective
  have h := LinearMap.congr_fun (hXs.morseChainProdEquiv_comp_signedMorseBoundary hf hg 𝔬 𝔬' hYs R)
    ((morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oM hf R ⊗ₜ hY.signedMorseFundamentalChain 𝔬' oN hg R))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul] at h
  rw [h, hXs.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬) (oM := oM) hf,
    hYs.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬') (oM := oN) hg,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

variable (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)
  (hsq' : hY.signedMorseBoundary 𝔬' hg ℤ ∘ₗ hY.signedMorseBoundary 𝔬' hg ℤ = 0)

/-- **The graded Leibniz rule in the integral Morse cochain complexes.** For Morse–Smale
pseudo-gradients whose integral Morse boundaries square to zero, and the product orientation data,
the cross product of cochains `a` of degree `i` and `b` of degree `j` satisfies
`δ(a × b) = δa × b + (-1) ^ i a × δb` for the coboundaries of the integral Morse cochain complexes
of the factors and of the product. -/
theorem signedMorseCochainComplex_d_signedMorseCochainCrossProduct {i j n : ℕ} (hn : i + j = n)
    (a : (hX.signedMorseCochainComplex 𝔬 hf R hsq).X i)
    (b : (hY.signedMorseCochainComplex 𝔬' hg R hsq').X j) :
    (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        (hXs.signedMorseBoundary_comp_signedMorseBoundary_prod hf hg 𝔬 𝔬' hYs ℤ hsq hsq')).d n
          (n + 1)).hom
        (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R i j n hn a b) =
      signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R (i + 1) j (n + 1)
          ((Nat.succ_add i j).trans (congrArg Nat.succ hn))
          (((hX.signedMorseCochainComplex 𝔬 hf R hsq).d i (i + 1)).hom a) b +
        (-1 : ℤ) ^ i • signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R
          i (j + 1) (n + 1) ((Nat.add_succ i j).trans (congrArg Nat.succ hn)) a
          (((hY.signedMorseCochainComplex 𝔬' hg R hsq').d j (j + 1)).hom b) := by
  have h₀ := signedMorseCochainComplex_d_apply (R := R)
    (hXs.signedMorseBoundary_comp_signedMorseBoundary_prod hf hg 𝔬 𝔬' hYs ℤ hsq hsq') n
    (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R i j n hn a b)
  have h₁ := signedMorseCochainComplex_d_apply (R := R) hsq i a
  have h₂ := signedMorseCochainComplex_d_apply (R := R) hsq' j b
  -- The coboundaries of the complexes are the transposes of the graded boundaries.
  exact h₀.trans
    ((signedMorseCochainCrossProduct_comp_signedMorseBoundaryAt hXs hYs hf hg 𝔬 𝔬' hn a b).trans
      (by rw [← h₁, ← h₂]))

/-- **The cross product of a cochain of top degree with the unit cocycle is a cocycle.** For
Morse–Smale pseudo-gradients whose integral Morse boundaries square to zero, the cross product
`a × ε` of a cochain `a` of `f` of degree `i` at least the dimension of `M` with the unit cocycle
`ε` of `g` is a cocycle of the integral Morse cochain complex of the separated sum: `δa` lies in
the zero module of cochains of degree `i + 1`, and `δε = 0`. -/
theorem signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_of_finrank_le
    {i : ℕ} (hi : Module.finrank ℝ E ≤ i) (a : (hX.signedMorseCochainComplex 𝔬 hf R hsq).X i) :
    (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        (hXs.signedMorseBoundary_comp_signedMorseBoundary_prod hf hg 𝔬 𝔬' hYs ℤ hsq hsq')).d i
          (i + 1)).hom
        (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R i 0 i
          (add_zero i) a (𝔬'.signedMorseCochainUnit R)) = 0 := by
  -- There are no cochains of degree `i + 1` of `f`.
  have hsub : Subsingleton (({p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = i + 1} →₀ ℤ) →ₗ[ℤ] R) :=
    ModuleCat.isZero_iff_subsingleton.1
      (isZero_signedMorseCochainComplex_X_of_finrank_lt hsq (by omega))
  refine (signedMorseCochainComplex_d_signedMorseCochainCrossProduct hXs hYs hf hg 𝔬 𝔬' hsq hsq'
    (add_zero i) a (𝔬'.signedMorseCochainUnit R)).trans ?_
  rw [@Subsingleton.elim _ hsub (((hX.signedMorseCochainComplex 𝔬 hf R hsq).d i (i + 1)).hom a) 0,
    LinearMap.map_zero₂, zero_add,
    signedMorseCochainComplex_d_signedMorseCochainUnit hYs 𝔬' hg R hsq']
  -- The zero cochain of the complex is the zero linear map, up to unfolding `ModuleCat.of`.
  exact smul_eq_zero_of_right _ (map_zero _)

/-- **The cross product of the unit cocycle with a cochain of top degree is a cocycle.** For
Morse–Smale pseudo-gradients whose integral Morse boundaries square to zero, the cross product
`ε × b` of the unit cocycle `ε` of `f` with a cochain `b` of `g` of degree `j` at least the
dimension of `N` is a cocycle of the integral Morse cochain complex of the separated sum: `δε = 0`,
and `δb` lies in the zero module of cochains of degree `j + 1`. -/
theorem signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_of_finrank_le
    {j : ℕ} (hj : Module.finrank ℝ E' ≤ j)
    (b : (hY.signedMorseCochainComplex 𝔬' hg R hsq').X j) :
    (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        (hXs.signedMorseBoundary_comp_signedMorseBoundary_prod hf hg 𝔬 𝔬' hYs ℤ hsq hsq')).d j
          (j + 1)).hom
        (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R 0 j j
          (zero_add j) (𝔬.signedMorseCochainUnit R) b) = 0 := by
  -- There are no cochains of degree `j + 1` of `g`.
  have hsub : Subsingleton (({q : criticalPoints 𝓘(ℝ, E') g //
      manifoldMorseIndex 𝓘(ℝ, E') g q = j + 1} →₀ ℤ) →ₗ[ℤ] R) :=
    ModuleCat.isZero_iff_subsingleton.1
      (isZero_signedMorseCochainComplex_X_of_finrank_lt hsq' (by omega))
  refine (signedMorseCochainComplex_d_signedMorseCochainCrossProduct hXs hYs hf hg 𝔬 𝔬' hsq hsq'
    (zero_add j) (𝔬.signedMorseCochainUnit R) b).trans ?_
  rw [@Subsingleton.elim _ hsub (((hY.signedMorseCochainComplex 𝔬' hg R hsq').d j (j + 1)).hom b) 0,
    map_zero, signedMorseCochainComplex_d_signedMorseCochainUnit hXs 𝔬 hf R hsq]
  simp only [smul_zero, add_zero]
  -- The zero cochain of the complex is the zero linear map, up to unfolding `ModuleCat.of`.
  exact LinearMap.map_zero₂ (signedMorseCochainCrossProduct f g hX.mdifferentiable
    hY.mdifferentiable R (0 + 1) j (j + 1) (by omega)) b

end IsMorseSmale

section OneDimensional

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} (hX : IsAdaptedPseudoGradient f X)
  (hY : IsAdaptedPseudoGradient g Y) (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
  (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g) {R : Type v} [CommRing R]
  (hsq : (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ ∘ₗ
    (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ = 0)

/-- **`a × ε` is a cocycle on a product of one-dimensional manifolds.** For `M` and `N` of
dimension one, every pair of adapted pseudo-gradients and all orientation data, the cross product
`a × ε` of a cochain `a` of degree one of `f` with the unit cocycle `ε` of `g` is a cocycle of
degree one of the separated sum: both factors are Morse–Smale and `a` has top degree, by
`IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_of_finrank_le`.
-/
theorem signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_of_finrank_eq_one
    (hE : Module.finrank ℝ E = 1) (hE' : Module.finrank ℝ E' = 1)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} →₀ ℤ) →ₗ[ℤ] R) :
    (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 1 2).hom
      (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R 1 0 1 rfl a
        (𝔬'.signedMorseCochainUnit R)) = 0 :=
  IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_of_finrank_le
    (hX.isMorseSmale_of_finrank_eq_one hf hE) (hY.isMorseSmale_of_finrank_eq_one hg hE') hf hg 𝔬 𝔬'
    (signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one hE.le)
    (signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one hE'.le) hE.le a

/-- **`ε × b` is a cocycle on a product of one-dimensional manifolds.** For `M` and `N` of
dimension one, every pair of adapted pseudo-gradients and all orientation data, the cross product
`ε × b` of the unit cocycle `ε` of `f` with a cochain `b` of degree one of `g` is a cocycle of
degree one of the separated sum: both factors are Morse–Smale and `b` has top degree, by
`IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_of_finrank_le`.
-/
theorem signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_of_finrank_eq_one
    (hE : Module.finrank ℝ E = 1) (hE' : Module.finrank ℝ E' = 1)
    (b : ({q : criticalPoints 𝓘(ℝ, E') g // manifoldMorseIndex 𝓘(ℝ, E') g q = 1} →₀ ℤ) →ₗ[ℤ] R) :
    (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 1 2).hom
      (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl
        (𝔬.signedMorseCochainUnit R) b) = 0 :=
  IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_of_finrank_le
    (hX.isMorseSmale_of_finrank_eq_one hf hE) (hY.isMorseSmale_of_finrank_eq_one hg hE') hf hg 𝔬 𝔬'
    (signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one hE.le)
    (signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one hE'.le) hE'.le b

end OneDimensional

/-! ### Cup products of cross products -/

section CupProduct

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f₀ f₁ f₂ : M → ℝ} {g₀ g₁ g₂ : N → ℝ} {X₀ X₁ X₂ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y₀ Y₁ Y₂ : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  {hY₀ : IsAdaptedPseudoGradient g₀ Y₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hg₀ : IsMorse 𝓘(ℝ, E') g₀) (hg₁ : IsMorse 𝓘(ℝ, E') g₁) (hg₂ : IsMorse 𝓘(ℝ, E') g₂)
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₀' : MorseOrientation g₀ Y₀} {𝔬₁' : MorseOrientation g₁ Y₁} {𝔬₂' : MorseOrientation g₂ Y₂}
  {R : Type v} [CommRing R]

include hf₀ hf₁ hf₂ hg₀ hg₁ hg₂

/-- **The cup product of cross products of integral Morse cochains.** For the product
pseudo-gradients and the product orientation data on `M × N`, integral cochains `a` of degree `k`
of `f₁`, `b` of degree `l` of `g₁`, `c` of degree `k'` of `f₂` and `d` of degree `l'` of `g₂`,

`(a × b) ∪ (c × d) = (-1) ^ (k' * l) (a ∪ c) × (b ∪ d)`.

The Koszul sign comes from moving `c` past `b`. -/
theorem signedMorseCochainCupProduct_signedMorseCochainCrossProduct {k l k' l' m m' n : ℕ}
    (hm : k + l = m) (hm' : k' + l' = m') (hn : m + m' = n)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ p = k} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({q : criticalPoints 𝓘(ℝ, E') g₁ // manifoldMorseIndex 𝓘(ℝ, E') g₁ q = l} →₀ ℤ) →ₗ[ℤ] R)
    (c : ({p : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ p = k'} →₀ ℤ) →ₗ[ℤ] R)
    (d : ({q : criticalPoints 𝓘(ℝ, E') g₂ // manifoldMorseIndex 𝓘(ℝ, E') g₂ q = l'} →₀ ℤ) →ₗ[ℤ]
      R) :
    (hX₀.prod hY₀).signedMorseCochainCupProduct (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R m m' n hn
        (signedMorseCochainCrossProduct f₁ g₁ hX₁.mdifferentiable hY₁.mdifferentiable R k l m hm
          a b)
        (signedMorseCochainCrossProduct f₂ g₂ hX₂.mdifferentiable hY₂.mdifferentiable R k' l' m'
          hm' c d) =
      (-1 : ℤ) ^ (k' * l) •
        signedMorseCochainCrossProduct f₀ g₀ hX₀.mdifferentiable hY₀.mdifferentiable R (k + k')
          (l + l') n (by omega)
          (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R k k' (k + k') rfl a c)
          (hY₀.signedMorseCochainCupProduct hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R l l' (l + l') rfl b
            d) := by
  -- The extensions of `a`, `b`, `c` and `d` have the degrees `k`, `l`, `k'` and `l'`.
  have ha : ∀ p : criticalPoints 𝓘(ℝ, E) f₁, manifoldMorseIndex 𝓘(ℝ, E) f₁ p ≠ k →
      signedMorseCochainExtension f₁ R k a (Finsupp.single p 1) = 0 :=
    fun _ hp ↦ signedMorseCochainExtension_single_of_ne _ a hp 1
  have hb : ∀ q : criticalPoints 𝓘(ℝ, E') g₁, manifoldMorseIndex 𝓘(ℝ, E') g₁ q ≠ l →
      signedMorseCochainExtension g₁ R l b (Finsupp.single q 1) = 0 :=
    fun _ hq ↦ signedMorseCochainExtension_single_of_ne _ b hq 1
  have hc : ∀ p : criticalPoints 𝓘(ℝ, E) f₂, manifoldMorseIndex 𝓘(ℝ, E) f₂ p ≠ k' →
      signedMorseCochainExtension f₂ R k' c (Finsupp.single p 1) = 0 :=
    fun _ hp ↦ signedMorseCochainExtension_single_of_ne _ c hp 1
  have hd : ∀ q : criticalPoints 𝓘(ℝ, E') g₂, manifoldMorseIndex 𝓘(ℝ, E') g₂ q ≠ l' →
      signedMorseCochainExtension g₂ R l' d (Finsupp.single q 1) = 0 :=
    fun _ hq ↦ signedMorseCochainExtension_single_of_ne _ d hq 1
  -- Restricting a cross product or a cup product of extensions and extending back changes
  -- nothing, since these products have degree zero.
  -- The product fields have their tangent spaces for the product model, so `rw` cannot rewrite
  -- their cup product; `Eq.trans` expands it.
  refine (signedMorseCochainCupProduct_apply (hX₀ := hX₀.prod hY₀) (hX₁ := hX₁.prod hY₁)
    (hX₂ := hX₂.prod hY₂) ..).trans ?_
  rw [signedMorseCochainCrossProduct_apply, signedMorseCochainCrossProduct_apply,
    signedMorseCochainExtension_signedMorseCochainRestriction m
      fun _ hP ↦ morseCrossProduct_apply_single_eq_zero hf₁ hg₁ ha hb (hm ▸ hP),
    signedMorseCochainExtension_signedMorseCochainRestriction m'
      fun _ hP ↦ morseCrossProduct_apply_single_eq_zero hf₂ hg₂ hc hd (hm' ▸ hP),
    signedMorseCupProduct_morseCrossProduct hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ _ _ _ _ hb hc, map_zsmul,
    signedMorseCochainCrossProduct_apply, signedMorseCochainCupProduct_apply,
    signedMorseCochainCupProduct_apply,
    signedMorseCochainExtension_signedMorseCochainRestriction (k + k')
      fun _ hp ↦ signedMorseCupProduct_apply_single_eq_zero hf₁ hf₂ ha hc hp,
    signedMorseCochainExtension_signedMorseCochainRestriction (l + l')
      fun _ hq ↦ signedMorseCupProduct_apply_single_eq_zero hg₁ hg₂ hb hd hq]

end CupProduct

end IsAdaptedPseudoGradient

end

/-! ### The cross product on cohomology -/

section Cohomology

-- `M` and `N` live in one universe here: the product on cohomology
-- `TauCeti.CochainComplex.moduleCatHomologyMap₂` is stated for three cochain complexes of modules
-- in one universe, and the Morse cochains of `f`, of `g` and of the separated sum live in the
-- universes of `M`, of `N` and of `M × N`.
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E' N]

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g) (𝔬 : MorseOrientation f X)
  (𝔬' : MorseOrientation g Y) {R : Type v} [CommRing R]

include hXs hYs

variable (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)
  (hsq' : hY.signedMorseBoundary 𝔬' hg ℤ ∘ₗ hY.signedMorseBoundary 𝔬' hg ℤ = 0)

variable (R) in
/-- **The cross product on integral Morse cohomology.** For Morse functions `f` on `M` and `g` on
`N` with Morse–Smale pseudo-gradients and orientation data whose integral Morse boundaries square
to zero, the `R`-bilinear map
`H^i(f, X; R) × H^j(g, Y; R) → H^n(f ∘ Prod.fst + g ∘ Prod.snd, (X, Y); R)`, `i + j = n`, to the
integral Morse cohomology of the separated sum for the product field and the product orientation
data, sending the classes of two cocycles to the class of their cross product
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCrossProduct_homologyπ`). -/
def signedMorseCohomologyCrossProduct (i j n : ℕ) (hn : i + j = n) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology i →ₗ[R]
      (hY.signedMorseCochainComplex 𝔬' hg R hsq').homology j →ₗ[R]
        ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
          (hXs.signedMorseBoundary_comp_signedMorseBoundary_prod hf hg 𝔬 𝔬' hYs ℤ hsq
            hsq')).homology n :=
  CochainComplex.moduleCatHomologyMap₂
    (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R)
    (fun _ _ _ hn a b ↦
      signedMorseCochainComplex_d_signedMorseCochainCrossProduct hXs hYs hf hg 𝔬 𝔬' hsq hsq' hn a b)
    i j n hn

/-- The cross product on integral Morse cohomology is the product on cohomology induced by the
cross product of integral Morse cochains. -/
theorem signedMorseCohomologyCrossProduct_def (i j n : ℕ) (hn : i + j = n) :
    signedMorseCohomologyCrossProduct hXs hYs hf hg 𝔬 𝔬' R hsq hsq' i j n hn =
      CochainComplex.moduleCatHomologyMap₂
        (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R)
        (fun _ _ _ hn a b ↦ signedMorseCochainComplex_d_signedMorseCochainCrossProduct hXs hYs hf
          hg 𝔬 𝔬' hsq hsq' hn a b)
        i j n hn :=
  (rfl)

/-- **The cross product of classes.** The cross product of the classes of two cocycles is the
class of their cross product. -/
@[simp]
theorem signedMorseCohomologyCrossProduct_homologyπ {i j n : ℕ} (hn : i + j = n)
    (a : (hX.signedMorseCochainComplex 𝔬 hf R hsq).cycles i)
    (b : (hY.signedMorseCochainComplex 𝔬' hg R hsq').cycles j) :
    signedMorseCohomologyCrossProduct hXs hYs hf hg 𝔬 𝔬' R hsq hsq' i j n hn
        (((hX.signedMorseCochainComplex 𝔬 hf R hsq).homologyπ i).hom a)
        (((hY.signedMorseCochainComplex 𝔬' hg R hsq').homologyπ j).hom b) =
      (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
          (hXs.signedMorseBoundary_comp_signedMorseBoundary_prod hf hg 𝔬 𝔬' hYs ℤ hsq
            hsq')).homologyπ n).hom
        (CochainComplex.moduleCatCyclesMap₂
          (signedMorseCochainCrossProduct f g hX.mdifferentiable hY.mdifferentiable R)
          (fun _ _ _ hn a b ↦ signedMorseCochainComplex_d_signedMorseCochainCrossProduct hXs hYs
            hf hg 𝔬 𝔬' hsq hsq' hn a b)
          i j n hn a b) :=
  CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ i j n hn a b

end IsMorseSmale

section CupProduct

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f₀ f₁ f₂ : M → ℝ} {g₀ g₁ g₂ : N → ℝ} {X₀ X₁ X₂ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y₀ Y₁ Y₂ : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hX₂ : IsAdaptedPseudoGradient f₂ X₂}
  {hY₀ : IsAdaptedPseudoGradient g₀ Y₀} {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}
  {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {hg₀ : IsMorse 𝓘(ℝ, E') g₀} {hg₁ : IsMorse 𝓘(ℝ, E') g₁} {hg₂ : IsMorse 𝓘(ℝ, E') g₂}
  {𝔬₀ : MorseOrientation f₀ X₀} {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {𝔬₀' : MorseOrientation g₀ Y₀} {𝔬₁' : MorseOrientation g₁ Y₁} {𝔬₂' : MorseOrientation g₂ Y₂}
  {R : Type v} [CommRing R]

variable (hX₀s : hX₀.IsMorseSmale) (hX₁s : hX₁.IsMorseSmale) (hX₂s : hX₂.IsMorseSmale)
  (hY₀s : hY₀.IsMorseSmale) (hY₁s : hY₁.IsMorseSmale) (hY₂s : hY₂.IsMorseSmale)
  (hΔX : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor (criticalPoints 𝓘(ℝ, E) f₂ →₀ R) +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (hΔY : hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R ∘ₗ
      hY₀.signedMorseBoundary 𝔬₀' hg₀ R =
    ((hY₁.signedMorseBoundary 𝔬₁' hg₁ R).rTensor (criticalPoints 𝓘(ℝ, E') g₂ →₀ R) +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E') g₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E') g₁ q).toLinearMap
          (hY₂.signedMorseBoundary 𝔬₂' hg₂ R)) ∘ₗ
      hY₀.signedMorseDiagonalMap hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₁ hg₂ R)
  (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
  (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ = 0)
  (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ = 0)
  (hsq₀' : hY₀.signedMorseBoundary 𝔬₀' hg₀ ℤ ∘ₗ hY₀.signedMorseBoundary 𝔬₀' hg₀ ℤ = 0)
  (hsq₁' : hY₁.signedMorseBoundary 𝔬₁' hg₁ ℤ ∘ₗ hY₁.signedMorseBoundary 𝔬₁' hg₁ ℤ = 0)
  (hsq₂' : hY₂.signedMorseBoundary 𝔬₂' hg₂ ℤ ∘ₗ hY₂.signedMorseBoundary 𝔬₂' hg₂ ℤ = 0)

/-- **The integral Morse cup product of cross products on cohomology.** For Morse–Smale
pseudo-gradients on `M` and on `N` whose integral Morse boundaries square to zero and whose
integral Morse diagonals are chain maps for the Koszul differentials, and for the product
pseudo-gradients and the product orientation data on `M × N`, classes `α` of degree `k` of `f₁`,
`β` of degree `l` of `g₁`, `γ` of degree `k'` of `f₂` and `δ` of degree `l'` of `g₂` satisfy

`(α × β) ∪ (γ × δ) = (-1) ^ (k' * l) (α ∪ γ) × (β ∪ δ)`

in the integral Morse cohomology of the separated sum. The diagonal of the product is then a chain
map (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_prod`), and
the boundaries of the product square to zero
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary_prod`),
so both sides are defined. -/
theorem signedMorseCohomologyCupProduct_signedMorseCohomologyCrossProduct {k l k' l' m m' n : ℕ}
    (hm : k + l = m) (hm' : k' + l' = m') (hn : m + m' = n)
    (α : (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).homology k)
    (β : (hY₁.signedMorseCochainComplex 𝔬₁' hg₁ R hsq₁').homology l)
    (γ : (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).homology k')
    (δ : (hY₂.signedMorseCochainComplex 𝔬₂' hg₂ R hsq₂').homology l') :
    signedMorseCohomologyCupProduct (hX₀.prod hY₀) (hX₁.prod hY₁) (hX₂.prod hY₂)
        (𝔬₀.prod 𝔬₀' hX₀.mdifferentiable hY₀.mdifferentiable)
        (𝔬₁.prod 𝔬₁' hX₁.mdifferentiable hY₁.mdifferentiable)
        (𝔬₂.prod 𝔬₂' hX₂.mdifferentiable hY₂.mdifferentiable)
        (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hg₀)
        (hf₁.comp_fst_add_comp_snd_chartedSpaceProd hg₁)
        (hf₂.comp_fst_add_comp_snd_chartedSpaceProd hg₂) R
        (signedMorseDiagonalMap_comp_signedMorseBoundary_prod hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hX₀s hX₁s
          hX₂s hY₀s hY₁s hY₂s R hΔX hΔY)
        (hX₀s.signedMorseBoundary_comp_signedMorseBoundary_prod hf₀ hg₀ 𝔬₀ 𝔬₀' hY₀s ℤ hsq₀ hsq₀')
        (hX₁s.signedMorseBoundary_comp_signedMorseBoundary_prod hf₁ hg₁ 𝔬₁ 𝔬₁' hY₁s ℤ hsq₁ hsq₁')
        (hX₂s.signedMorseBoundary_comp_signedMorseBoundary_prod hf₂ hg₂ 𝔬₂ 𝔬₂' hY₂s ℤ hsq₂ hsq₂')
        m m' n hn
        (hX₁s.signedMorseCohomologyCrossProduct hY₁s hf₁ hg₁ 𝔬₁ 𝔬₁' R hsq₁ hsq₁' k l m hm α β)
        (hX₂s.signedMorseCohomologyCrossProduct hY₂s hf₂ hg₂ 𝔬₂ 𝔬₂' R hsq₂ hsq₂' k' l' m' hm' γ δ) =
      (-1 : ℤ) ^ (k' * l) •
        hX₀s.signedMorseCohomologyCrossProduct hY₀s hf₀ hg₀ 𝔬₀ 𝔬₀' R hsq₀ hsq₀' (k + k') (l + l') n
          (by omega)
          (signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔX hsq₀ hsq₁ hsq₂ k
            k' (k + k') rfl α γ)
          (signedMorseCohomologyCupProduct hY₀ hY₁ hY₂ 𝔬₀' 𝔬₁' 𝔬₂' hg₀ hg₁ hg₂ R hΔY hsq₀' hsq₁'
            hsq₂' l l' (l + l') rfl β δ) := by
  obtain ⟨a, rfl⟩ :=
    (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).moduleCat_homologyπ_surjective k α
  obtain ⟨b, rfl⟩ :=
    (hY₁.signedMorseCochainComplex 𝔬₁' hg₁ R hsq₁').moduleCat_homologyπ_surjective l β
  obtain ⟨c, rfl⟩ :=
    (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).moduleCat_homologyπ_surjective k' γ
  obtain ⟨d, rfl⟩ :=
    (hY₂.signedMorseCochainComplex 𝔬₂' hg₂ R hsq₂').moduleCat_homologyπ_surjective l' δ
  rw [IsMorseSmale.signedMorseCohomologyCrossProduct_homologyπ,
    IsMorseSmale.signedMorseCohomologyCrossProduct_homologyπ]
  -- As for cochains, the cup product of the product fields is expanded through `Eq.trans`.
  refine (signedMorseCohomologyCupProduct_homologyπ (hX₀ := hX₀.prod hY₀) (hX₁ := hX₁.prod hY₁)
    (hX₂ := hX₂.prod hY₂) ..).trans ?_
  rw [signedMorseCohomologyCupProduct_homologyπ, signedMorseCohomologyCupProduct_homologyπ,
    IsMorseSmale.signedMorseCohomologyCrossProduct_homologyπ, ← map_zsmul]
  congr 1
  -- Compare the underlying cochains. The cochain complexes of the product mention the product
  -- fields, whose tangent spaces are those of the product model only up to unfolding, so these
  -- terms are not type-correct at reducible transparency and neither `rw` nor `simp` rewrites the
  -- cocycles inside them; `Eq.trans` and `erw` do.
  apply HomologicalComplex.moduleCat_iCycles_injective
  refine (CochainComplex.iCycles_moduleCatCyclesMap₂ _ _ m m' n hn _ _).trans ?_
  erw [CochainComplex.iCycles_moduleCatCyclesMap₂, CochainComplex.iCycles_moduleCatCyclesMap₂]
  refine (signedMorseCochainCupProduct_signedMorseCochainCrossProduct (hX₀ := hX₀) (hX₁ := hX₁)
    (hX₂ := hX₂) (hY₀ := hY₀) (hY₁ := hY₁) (hY₂ := hY₂) (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁) (𝔬₂ := 𝔬₂)
    (𝔬₀' := 𝔬₀') (𝔬₁' := 𝔬₁') (𝔬₂' := 𝔬₂') hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hm hm' hn
    (((hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).iCycles k).hom a)
    (((hY₁.signedMorseCochainComplex 𝔬₁' hg₁ R hsq₁').iCycles l).hom b)
    (((hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).iCycles k').hom c)
    (((hY₂.signedMorseCochainComplex 𝔬₂' hg₂ R hsq₂').iCycles l').hom d)).trans ?_
  erw [map_zsmul, CochainComplex.iCycles_moduleCatCyclesMap₂,
    CochainComplex.iCycles_moduleCatCyclesMap₂, CochainComplex.iCycles_moduleCatCyclesMap₂]
  -- The two sides differ only in where the `ℤ`-action is taken: on the left on the linear forms,
  -- on the right on the carrier of the term of degree `n` of the cochain complex of the product.
  -- That carrier is those linear forms by definition (`signedMorseCochainComplex_X`), with the
  -- same action, so `rfl` closes the goal.
  rfl

end CupProduct

end IsAdaptedPseudoGradient

end Cohomology

end TauCeti
