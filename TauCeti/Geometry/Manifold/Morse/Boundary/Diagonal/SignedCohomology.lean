/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Bilinear
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.CupProduct
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Unit
import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# The integral Morse cup product on cohomology

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and orientation data `𝔬₀`, `𝔬₁` and `𝔬₂` of
their unstable manifolds, and let `R` be a commutative ring. The integral Morse cup product
`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct` multiplies `R`-linear forms on all Morse
chains with coefficients in `R`, by dualizing the integral Morse diagonal `Δ`, which counts the
Y-shaped flow lines with signs. This file makes it a product of the graded integral Morse cochain
complexes `C^n_M(f; R) = Hom_ℤ(CM_n(f; ℤ), R)`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplex`) and descends it to Morse cohomology
with coefficients in `R`. It makes no orientability assumption on `M`.

**Cochains.** An integral cochain `a` of degree `i` extends to an `R`-linear form on all Morse
chains which vanishes on the critical points of index other than `i`
(`TauCeti.signedMorseCochainExtension`), and an `R`-linear form on all Morse chains restricts to an
integral cochain of each degree (`TauCeti.signedMorseCochainRestriction`). For cochains `a` of
degree `i` of `f₁` and `b` of degree `j` of `f₂`, and `i + j = n`, the cochain `a ∪ b` of degree `n`
of `f₀` (`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct`) is the cup product of these
extensions, restricted to the chains of index `n`. Its value at a critical point `p` of index `n`
is the sum, over the critical points `q` of `f₁` of index `i` and `r` of `f₂` of index `j`, of the
signed count of the Y-slice from `p` to `q` and `r` times `a q * b r`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_single`).

**The Leibniz rule.** The cup product of linear forms satisfies the graded Leibniz rule when the
diagonal is a chain map for the Koszul differential `∂₁ ⊗ 1 + σ₁ ⊗ ∂₂` of the tensor product,
`Δ ∘ ∂₀ = (∂₁ ⊗ 1 + σ₁ ⊗ ∂₂) ∘ Δ`, where `σ₁` multiplies a critical point `q` of `f₁` by
`(-1) ^ ind q`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_comp_signedMorseBoundary_of_degree`).
Extension and restriction intertwine the coboundary `δa = a ∘ ∂` of the graded cochains with the
total boundary (`signedMorseCochainExtension_comp_signedMorseBoundaryAt` and
`signedMorseCochainRestriction_comp_signedMorseBoundaryAt` in the namespace
`TauCeti.IsAdaptedPseudoGradient`), so under the same hypothesis the cup product of graded cochains
satisfies

`δ(a ∪ b) = δa ∪ b + (-1) ^ i a ∪ δb`

(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_comp_signedMorseBoundaryAt`).

**Cohomology.** When moreover the three integral boundaries square to zero, so that the cochain
complexes are defined, the cup product descends to an `R`-bilinear map

`H^i(f₁, X₁; R) × H^j(f₂, X₂; R) → H^n(f₀, X₀; R)`, `i + j = n`,

the **integral Morse cup product on cohomology**
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`), which sends the classes of two
cocycles to the class of their cup product
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct_homologyπ`). It is the instance
for the integral Morse cochain complexes of the product on the cohomology of cochain complexes of
modules `TauCeti.CochainComplex.moduleCatHomologyMap₂`. That the diagonal is a chain map, which
needs the oriented ends of the one-dimensional spaces of Y-flow lines, and that the boundaries
square to zero, are hypotheses here.

**The unit.** The augmentation `TauCeti.MorseOrientation.signedMorseAugmentation` adds up the
coefficients of the critical points of index `0`, each weighted by the sign `±1` of the orientation
chosen there; for the orientations of the empty basis it is the sum of the dual cochains of the
minima. Restricted to the chains of index `0`, it is the **unit cocycle**
`TauCeti.MorseOrientation.signedMorseCochainUnit`, a cocycle for a Morse–Smale pseudo-gradient
because the augmentation vanishes on boundaries
(`TauCeti.MorseOrientation.signedMorseCochainUnit_comp_signedMorseBoundaryAt`). Its class is the
**unit class** `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyUnit`. For a
Morse–Smale triple whose root and second leaf follow the same Morse–Smale pseudo-gradient `X₀` with
the same orientation data, the Y-slices from `p` to `c` and `r` with `ind p = ind r` are empty
unless `ind c = 0`, and the augmentation is then a left unit for the diagonal
(`IsMorseSmale.lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self` in the
namespace `TauCeti.IsAdaptedPseudoGradient`). So the unit cocycle is a left unit for the cup
product of cochains on the nose
(`IsMorseSmaleTriple.signedMorseCochainCupProduct_signedMorseCochainUnit_left`) and the unit class
a left unit on cohomology
(`IsMorseSmaleTriple.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left`), both in the
namespace `TauCeti.IsAdaptedPseudoGradient`, and symmetrically on the right when the root and the
first leaf agree.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct`: the cup product of integral
  Morse cochains of degrees `i` and `j`, a cochain of degree `i + j`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct`: the integral Morse cup product
  on cohomology.
* `TauCeti.MorseOrientation.signedMorseCochainUnit`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyUnit`: the unit cocycle and the
  unit class.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseCochainCupProduct_single`: the value of the cup product of cochains at a critical
  point is a signed count of Y-flow lines.
* `signedMorseCochainExtension_signedMorseCochainCupProduct`: the extension of the cup product of
  cochains is the cup product of their extensions.
* `signedMorseCochainCupProduct_comp_signedMorseBoundaryAt`,
  `signedMorseCochainComplex_d_signedMorseCochainCupProduct`: the graded Leibniz rule.
* `signedMorseCohomologyCupProduct_homologyπ`: the cup product of the classes of two cocycles is the
  class of their cup product.
* `IsMorseSmaleTriple.signedMorseCochainCupProduct_signedMorseCochainUnit_left` and `_right`: the
  unit laws for the cup product of cochains, and
  `IsMorseSmaleTriple.signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left` and `_right`:
  the unit laws on cohomology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product on Morse
  cohomology induced by the Y-shaped flow trees, and its unit).
-/

public section

noncomputable section

universe u v

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The cup product of integral Morse cochains -/

section Cochain

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (𝔬₀ : MorseOrientation f₀ X₀)
  (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (R : Type v) [CommRing R]

/-- **The cup product of integral Morse cochains** with coefficients in a commutative ring `R`. For
integral cochains `a` of degree `i` of `f₁` and `b` of degree `j` of `f₂`, with `i + j = n`, the
cochain `a ∪ b` of degree `n` of `f₀` whose value at a critical point `p` of index `n` is the sum,
over the critical points `q` of `f₁` of index `i` and `r` of `f₂` of index `j`, of the signed count
of the Y-slice from `p` to `q` and `r` times `a q * b r`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_single`). It is the integral Morse
cup product `TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct` of the extensions of `a` and
`b` to `R`-linear forms on all Morse chains, restricted to the chains of index `n`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct_apply`). -/
def signedMorseCochainCupProduct (i j n : ℕ) (_hn : i + j = n) :
    (({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      (({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
        (({p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ ℤ) →ₗ[ℤ] R) :=
  ((hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R).compl₁₂
      (signedMorseCochainExtension f₁ R i) (signedMorseCochainExtension f₂ R j)).compr₂
    (signedMorseCochainRestriction f₀ R n)

variable {hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R}

/-- The cup product of cochains is the restriction of the cup product of their extensions to
linear forms on all Morse chains. -/
theorem signedMorseCochainCupProduct_apply {i j n : ℕ} (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b =
      signedMorseCochainRestriction f₀ R n
        (hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R
          (signedMorseCochainExtension f₁ R i a) (signedMorseCochainExtension f₂ R j b)) :=
  (rfl)

/-- **The cup product of cochains at a critical point.** The value of `a ∪ b` at a critical point
`p` of `f₀` of index `n` is the sum, over the critical points `q` of `f₁` of index `i` and `r` of
`f₂` of index `j`, of the signed count `signedMorseDiagonalCoeff` of the Y-slice
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` times `a q * b r`. -/
theorem signedMorseCochainCupProduct_single {i j n : ℕ} (hn : i + j = n)
    [Fintype {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i}]
    [Fintype {r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j}]
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n}) :
    hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b
        (Finsupp.single p 1) =
      ∑ q : {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i},
        ∑ r : {r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j},
          (hX₀.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ p q r : R) *
            (a (Finsupp.single q 1) * b (Finsupp.single r 1)) := by
  classical
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₁)
  let := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f₂)
  rw [signedMorseCochainCupProduct_apply, signedMorseCochainRestriction_single, one_smul,
    signedMorseCupProduct_apply_single, Fintype.sum_prod_type]
  -- Only the critical points of index `i` and `j` contribute, where the extensions of `a` and `b`
  -- take the values of `a` and `b`.
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx ↦ ?_)
    fun q ↦ Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun y hy ↦ ?_)
      fun r ↦ ?_).symm
  · have hi : manifoldMorseIndex 𝓘(ℝ, E) f₁ x ≠ i := fun hx' ↦ hx ⟨⟨x, hx'⟩, rfl⟩
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [signedMorseCochainExtension_single_of_ne _ _ hi, zero_mul, mul_zero]
  · have hj : manifoldMorseIndex 𝓘(ℝ, E) f₂ y ≠ j := fun hy' ↦ hy ⟨⟨y, hy'⟩, rfl⟩
    rw [signedMorseCochainExtension_single_of_ne _ _ hj, mul_zero, mul_zero]
  · rw [signedMorseCochainExtension_single_of_eq _ _ q.property,
      signedMorseCochainExtension_single_of_eq _ _ r.property, one_mul, one_mul]

/-- **The extension of a cup product of cochains.** The extension of the cup product `a ∪ b` of
integral cochains of degrees `i` and `j` is the cup product of the extensions of `a` and `b`: the
latter already vanishes at the critical points of index other than `i + j`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCupProduct_apply_single_eq_zero`). -/
theorem signedMorseCochainExtension_signedMorseCochainCupProduct {i j n : ℕ} (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f₀ R n
        (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b) =
      hX₀.signedMorseCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R (signedMorseCochainExtension f₁ R i a)
        (signedMorseCochainExtension f₂ R j b) := by
  rw [signedMorseCochainCupProduct_apply]
  refine Finsupp.lhom_ext fun p r ↦ ?_
  -- Both sides are `R`-linear, so it suffices to compare them at `r • p`; off index `n` the cup
  -- product of the extensions vanishes since the diagonal preserves the total index.
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n
  · rw [signedMorseCochainExtension_single_of_eq _ _ hp, signedMorseCochainRestriction_single,
      one_smul, ← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
  · rw [signedMorseCochainExtension_single_of_ne _ _ hp, ← Finsupp.smul_single_one, map_smul,
      signedMorseCupProduct_apply_single_eq_zero hf₁ hf₂
        (fun q hq ↦ signedMorseCochainExtension_single_of_ne _ a hq 1)
        (fun r hr ↦ signedMorseCochainExtension_single_of_ne _ b hr 1) (hn ▸ hp), smul_zero]

/-! ### The graded Leibniz rule -/

variable (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
include hΔ

/-- **The graded Leibniz rule for the cup product of integral Morse cochains.** When the integral
Morse diagonal is a chain map for the Koszul differential `∂₁ ⊗ 1 + σ₁ ⊗ ∂₂` of the tensor
product, the cup product of integral cochains `a` of degree `i` and `b` of degree `j` satisfies
`δ(a ∪ b) = δa ∪ b + (-1) ^ i a ∪ δb`, where `δa = a ∘ ∂` is the Morse coboundary. -/
theorem signedMorseCochainCupProduct_comp_signedMorseBoundaryAt {i j n : ℕ} (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b ∘ₗ
        hX₀.signedMorseBoundaryAt 𝔬₀ hf₀ ℤ n =
      hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R (i + 1) j (n + 1)
          ((Nat.succ_add i j).trans (congrArg Nat.succ hn))
          (a ∘ₗ hX₁.signedMorseBoundaryAt 𝔬₁ hf₁ ℤ i) b +
        (-1 : ℤ) ^ i • hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i (j + 1)
          (n + 1) ((Nat.add_succ i j).trans (congrArg Nat.succ hn)) a
          (b ∘ₗ hX₂.signedMorseBoundaryAt 𝔬₂ hf₂ ℤ j) := by
  simp only [signedMorseCochainCupProduct_apply,
    signedMorseCochainRestriction_comp_signedMorseBoundaryAt,
    signedMorseCochainExtension_comp_signedMorseBoundaryAt,
    signedMorseCupProduct_comp_signedMorseBoundary_of_degree hf₁ hf₂ hΔ
      (fun _ hq ↦ signedMorseCochainExtension_single_of_ne _ a hq 1), map_add, map_zsmul]

variable (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
  (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ = 0)
  (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ = 0)

/-- **The graded Leibniz rule in the integral Morse cochain complexes.** When the integral Morse
diagonal is a chain map for the Koszul differential, the cup product of cochains `a` of degree `i`
and `b` of degree `j` satisfies `δ(a ∪ b) = δa ∪ b + (-1) ^ i a ∪ δb` for the coboundaries of the
integral Morse cochain complexes. -/
theorem signedMorseCochainComplex_d_signedMorseCochainCupProduct {i j n : ℕ} (hn : i + j = n)
    (a : (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).X i)
    (b : (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).X j) :
    ((hX₀.signedMorseCochainComplex 𝔬₀ hf₀ R hsq₀).d n (n + 1)).hom
        (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b) =
      hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R (i + 1) j (n + 1)
          ((Nat.succ_add i j).trans (congrArg Nat.succ hn))
          (((hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).d i (i + 1)).hom a) b +
        (-1 : ℤ) ^ i • hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i (j + 1)
          (n + 1) ((Nat.add_succ i j).trans (congrArg Nat.succ hn)) a
          (((hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).d j (j + 1)).hom b) := by
  have h₀ := signedMorseCochainComplex_d_apply (R := R) hsq₀ n
    (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b)
  have h₁ := signedMorseCochainComplex_d_apply (R := R) hsq₁ i a
  have h₂ := signedMorseCochainComplex_d_apply (R := R) hsq₂ j b
  -- The coboundaries of the complexes are the transposes of the graded boundaries.
  exact h₀.trans ((signedMorseCochainCupProduct_comp_signedMorseBoundaryAt hΔ hn a b).trans
    (by rw [← h₁, ← h₂]))

/-! ### The cup product on cohomology -/

variable (hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R) in
/-- **The integral Morse cup product on cohomology.** For Morse functions `f₀`, `f₁` and `f₂` on a
compact boundaryless manifold with adapted pseudo-gradients and orientation data whose integral
Morse boundaries square to zero, and whose integral Morse diagonal is a chain map for the Koszul
differential, the `R`-bilinear map `H^i(f₁, X₁; R) × H^j(f₂, X₂; R) → H^n(f₀, X₀; R)`, `i + j = n`,
sending the classes of two cocycles to the class of their cup product, which counts Y-flow lines
with signs (`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCupProduct_homologyπ`). -/
def signedMorseCohomologyCupProduct (i j n : ℕ) (hn : i + j = n) :
    (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).homology i →ₗ[R]
      (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).homology j →ₗ[R]
        (hX₀.signedMorseCochainComplex 𝔬₀ hf₀ R hsq₀).homology n :=
  CochainComplex.moduleCatHomologyMap₂
    (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
    (fun _ _ _ hn a b ↦
      signedMorseCochainComplex_d_signedMorseCochainCupProduct hΔ hsq₀ hsq₁ hsq₂ hn a b)
    i j n hn

/-- The integral Morse cup product on cohomology is the product on cohomology induced by the cup
product of integral Morse cochains. -/
theorem signedMorseCohomologyCupProduct_def (i j n : ℕ) (hn : i + j = n) :
    signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ hsq₀ hsq₁ hsq₂ i j n hn =
      CochainComplex.moduleCatHomologyMap₂
        (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
        (fun _ _ _ hn a b ↦
          signedMorseCochainComplex_d_signedMorseCochainCupProduct hΔ hsq₀ hsq₁ hsq₂ hn a b)
        i j n hn :=
  (rfl)

/-- **The cup product of classes.** The integral Morse cup product of the classes of two cocycles
is the class of their cup product. -/
@[simp]
theorem signedMorseCohomologyCupProduct_homologyπ {i j n : ℕ} (hn : i + j = n)
    (a : (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).cycles i)
    (b : (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).cycles j) :
    signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ hsq₀ hsq₁ hsq₂ i j n hn
        (((hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).homologyπ i).hom a)
        (((hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).homologyπ j).hom b) =
      ((hX₀.signedMorseCochainComplex 𝔬₀ hf₀ R hsq₀).homologyπ n).hom
        (CochainComplex.moduleCatCyclesMap₂
          (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
          (fun _ _ _ hn a b ↦
            signedMorseCochainComplex_d_signedMorseCochainCupProduct hΔ hsq₀ hsq₁ hsq₂ hn a b)
          i j n hn a b) :=
  CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ i j n hn a b

end Cochain

end IsAdaptedPseudoGradient

/-! ### The unit cocycle -/

namespace MorseOrientation

section Values

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (𝔬 : MorseOrientation f X)
  (R : Type v) [CommRing R]

/-- **The unit cocycle** of integral Morse cohomology with coefficients in a commutative ring `R`:
the augmentation `TauCeti.MorseOrientation.signedMorseAugmentation`, which adds up the coefficients
of the critical points of index `0` weighted by the signs of their orientations, as an integral
Morse cochain of degree `0`. It takes at each critical point of index `0` its augmentation sign
`±1` (`TauCeti.MorseOrientation.signedMorseCochainUnit_single`); for the orientations of the empty
basis it is the sum of the dual cochains of the minima. -/
def signedMorseCochainUnit :
    ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0} →₀ ℤ) →ₗ[ℤ] R :=
  signedMorseCochainRestriction f R 0 (𝔬.signedMorseAugmentation R)

/-- The unit cocycle is the restriction of the augmentation to the chains of index `0`. -/
theorem signedMorseCochainUnit_def :
    𝔬.signedMorseCochainUnit R =
      signedMorseCochainRestriction f R 0 (𝔬.signedMorseAugmentation R) :=
  (rfl)

variable {R}

/-- The unit cocycle takes at every critical point of index `0` its augmentation sign. -/
@[simp]
theorem signedMorseCochainUnit_single
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0}) :
    𝔬.signedMorseCochainUnit R (Finsupp.single p 1) = (𝔬.augmentationSign p : R) := by
  rw [signedMorseCochainUnit_def, signedMorseCochainRestriction_single, one_smul,
    signedMorseAugmentation_single, one_mul]

/-- The extension of the unit cocycle to all Morse chains is the augmentation. -/
@[simp]
theorem signedMorseCochainExtension_signedMorseCochainUnit :
    signedMorseCochainExtension f R 0 (𝔬.signedMorseCochainUnit R) =
      𝔬.signedMorseAugmentation R := by
  refine Finsupp.lhom_ext fun q r ↦ ?_
  rw [signedMorseAugmentation_single]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0
  · rw [signedMorseCochainExtension_single_of_eq _ _ hq, signedMorseCochainUnit_single]
  · rw [signedMorseCochainExtension_single_of_ne _ _ hq,
      𝔬.augmentationSign_of_morseIndex_ne_zero hq, Int.cast_zero, mul_zero]

end Values

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (𝔬 : MorseOrientation f X)
  {R : Type v} [CommRing R]

/-- **The unit cocycle is a cocycle** for a Morse–Smale pseudo-gradient: its coboundary is the
augmentation of the integral Morse boundary of the chains of index `1`, which vanishes. -/
@[simp]
theorem signedMorseCochainUnit_comp_signedMorseBoundaryAt {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) :
    𝔬.signedMorseCochainUnit R ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0 := by
  rw [signedMorseCochainUnit_def,
    IsAdaptedPseudoGradient.signedMorseCochainRestriction_comp_signedMorseBoundaryAt,
    h.signedMorseAugmentation_comp_signedMorseBoundary hf 𝔬 R, map_zero]

end MorseOrientation

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f) (R : Type v)
  [CommRing R] (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)

include h in
/-- The unit cocycle is a cocycle of the integral Morse cochain complex. -/
theorem signedMorseCochainComplex_d_signedMorseCochainUnit :
    ((hX.signedMorseCochainComplex 𝔬 hf R hsq).d 0 1).hom (𝔬.signedMorseCochainUnit R) = 0 :=
  (signedMorseCochainComplex_d_apply hsq 0 _).trans
    (𝔬.signedMorseCochainUnit_comp_signedMorseBoundaryAt h hf)

/-- **The unit class** of integral Morse cohomology with coefficients in `R`: the class in
`H⁰(f, X; R)` of the unit cocycle `TauCeti.MorseOrientation.signedMorseCochainUnit`. -/
def signedMorseCohomologyUnit : (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology 0 :=
  ((hX.signedMorseCochainComplex 𝔬 hf R hsq).homologyπ 0).hom
    ((hX.signedMorseCochainComplex 𝔬 hf R hsq).moduleCatCyclesMk (𝔬.signedMorseCochainUnit R) 1
      (by simp) (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬 hf R hsq))

/-- The unit class is the class of the unit cocycle. -/
theorem signedMorseCohomologyUnit_def :
    h.signedMorseCohomologyUnit 𝔬 hf R hsq = ((hX.signedMorseCochainComplex 𝔬 hf R hsq).homologyπ
      0).hom ((hX.signedMorseCochainComplex 𝔬 hf R hsq).moduleCatCyclesMk
        (𝔬.signedMorseCochainUnit R) 1 (by simp)
        (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬 hf R hsq)) :=
  (rfl)

end IsMorseSmale

/-! ### The unit laws -/

namespace IsMorseSmaleTriple

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hf₂ : IsMorse 𝓘(ℝ, E) f₂) {R : Type v} [CommRing R]
include h₀

/-- **The unit cocycle is a left unit for the cup product of integral Morse cochains.** For a
Morse–Smale triple `(X₀, X₁, X₀)` whose root and second leaf follow the same Morse–Smale
pseudo-gradient with the same orientation data, the cup product of the unit cocycle of `f₁` with a
cochain `b` of `f₀` is `b`. -/
@[simp]
theorem signedMorseCochainCupProduct_signedMorseCochainUnit_left
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₀) {j : ℕ}
    (b : ({p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = j} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₁ hX₀ 𝔬₀ 𝔬₁ 𝔬₀ hf₁ hf₀ R 0 j j (zero_add j)
      (𝔬₁.signedMorseCochainUnit R) b = b := by
  rw [signedMorseCochainCupProduct_apply,
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit,
    signedMorseCupProduct_apply, ← LinearMap.cupProduct_apply,
    LinearMap.cupProduct_apply_eq_comp_lid_rTensor,
    -- A Y-flow line from `p` to `c` and `r` with `ind p = ind r` has `ind c = 0`.
    h₀.lid_comp_rTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self hf₀ hf₁
      fun p r hpr c hc ↦ h.morseYSlice_eq_empty hf₀ (by omega),
    LinearMap.comp_id, signedMorseCochainRestriction_signedMorseCochainExtension]

/-- **The unit cocycle is a right unit for the cup product of integral Morse cochains.** For a
Morse–Smale triple `(X₀, X₀, X₂)` whose root and first leaf follow the same Morse–Smale
pseudo-gradient with the same orientation data, the cup product of a cochain `a` of `f₀` with the
unit cocycle of `f₂` is `a`. -/
@[simp]
theorem signedMorseCochainCupProduct_signedMorseCochainUnit_right
    (h : IsMorseSmaleTriple hX₀ hX₀ hX₂) {i : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = i} →₀ ℤ) →ₗ[ℤ] R) :
    hX₀.signedMorseCochainCupProduct hX₀ hX₂ 𝔬₀ 𝔬₀ 𝔬₂ hf₀ hf₂ R i 0 i (add_zero i) a
      (𝔬₂.signedMorseCochainUnit R) = a := by
  rw [signedMorseCochainCupProduct_apply,
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit,
    signedMorseCupProduct_apply, ← LinearMap.cupProduct_apply,
    LinearMap.cupProduct_apply_eq_comp_rid_lTensor,
    -- A Y-flow line from `p` to `q` and `c` with `ind p = ind q` has `ind c = 0`.
    h₀.rid_comp_lTensor_signedMorseAugmentation_comp_signedMorseDiagonalMap_self hf₀ hf₂
      fun p q hpq c hc ↦ h.morseYSlice_eq_empty hf₀ (by omega),
    LinearMap.comp_id, signedMorseCochainRestriction_signedMorseCochainExtension]

/-- **The unit class is a left unit for the integral Morse cup product on cohomology.** For a
Morse–Smale triple `(X₀, X₁, X₀)` of Morse–Smale pseudo-gradients whose root and second leaf agree,
with the same orientation data, the cup product of the unit class of `f₁` with a class `β` of `f₀`
is `β`. -/
@[simp]
theorem signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_left
    (h : IsMorseSmaleTriple hX₀ hX₁ hX₀) (h₁ : hX₁.IsMorseSmale)
    (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₀ 𝔬₀ 𝔬₁ 𝔬₀ hf₁ hf₀ R ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
            (hX₀.signedMorseBoundary 𝔬₀ hf₀ R)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₀ 𝔬₀ 𝔬₁ 𝔬₀ hf₁ hf₀ R)
    (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
    (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ = 0) {q : ℕ}
    (β : (hX₀.signedMorseCochainComplex 𝔬₀ hf₀ R hsq₀).homology q) :
    signedMorseCohomologyCupProduct hX₀ hX₁ hX₀ 𝔬₀ 𝔬₁ 𝔬₀ hf₀ hf₁ hf₀ R hΔ hsq₀ hsq₁ hsq₀ 0 q q
      (zero_add q) (h₁.signedMorseCohomologyUnit 𝔬₁ hf₁ R hsq₁) β = β := by
  rw [signedMorseCohomologyCupProduct_def, IsMorseSmale.signedMorseCohomologyUnit_def]
  exact CochainComplex.moduleCatHomologyMap₂_unit_left _ _ _
    (h₁.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬₁ hf₁ R hsq₁)
    (h.signedMorseCochainCupProduct_signedMorseCochainUnit_left h₀ hf₀ hf₁) β

/-- **The unit class is a right unit for the integral Morse cup product on cohomology.** For a
Morse–Smale triple `(X₀, X₀, X₂)` of Morse–Smale pseudo-gradients whose root and first leaf agree,
with the same orientation data, the cup product of a class `α` of `f₀` with the unit class of `f₂`
is `α`. -/
@[simp]
theorem signedMorseCohomologyCupProduct_signedMorseCohomologyUnit_right
    (h : IsMorseSmaleTriple hX₀ hX₀ hX₂) (h₂ : hX₂.IsMorseSmale)
    (hΔ : hX₀.signedMorseDiagonalMap hX₀ hX₂ 𝔬₀ 𝔬₀ 𝔬₂ hf₀ hf₂ R ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      ((hX₀.signedMorseBoundary 𝔬₀ hf₀ R).rTensor _ +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₀ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₀ q).toLinearMap
            (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₀ hX₂ 𝔬₀ 𝔬₀ 𝔬₂ hf₀ hf₂ R)
    (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
    (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ = 0) {p : ℕ}
    (α : (hX₀.signedMorseCochainComplex 𝔬₀ hf₀ R hsq₀).homology p) :
    signedMorseCohomologyCupProduct hX₀ hX₀ hX₂ 𝔬₀ 𝔬₀ 𝔬₂ hf₀ hf₀ hf₂ R hΔ hsq₀ hsq₀ hsq₂ p 0 p
      (add_zero p) α (h₂.signedMorseCohomologyUnit 𝔬₂ hf₂ R hsq₂) = α := by
  rw [signedMorseCohomologyCupProduct_def, IsMorseSmale.signedMorseCohomologyUnit_def]
  exact CochainComplex.moduleCatHomologyMap₂_unit_right _ _ _
    (h₂.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬₂ hf₂ R hsq₂)
    (h.signedMorseCochainCupProduct_signedMorseCochainUnit_right h₀ hf₀ hf₂) α

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
