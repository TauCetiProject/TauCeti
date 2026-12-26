/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Adelic vectors along an isotropic splitting

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V = (J, x)` of signs
`s` over a framed hermitian space `V₀ = (J₀, x₀)` of signs `s₀`, along `p`. Its adelic frames
`x⁻¹ l`, `x⁻¹ k` and `x⁻¹ ι x₀` (`TauCeti.IsotropicSplitting.infiniteSplitting`,
`TauCeti.IsotropicSplitting.finiteSplitting`) carry adelic vectors `a, b ∈ 𝔸^p` and `w ∈ 𝔸^{n₀}`
to adelic vectors `x⁻¹ l a`, `x⁻¹ k b` and `x⁻¹ ι x₀ w` of `V`. On these vectors the adelic
Heisenberg datum `β_s` of `V` is read off from the Gram identities of the splitting: the frames
`k` and `l` are isotropic and orthogonal to the core, the core carries the datum `β_{s₀}` of `V₀`,
and `l` and `k` are dual, `β_s(x⁻¹ l a, x⁻¹ k b) = β_1(a, b)`.

## Main definitions

* `TauCeti.IsotropicSplitting.lVec`, `TauCeti.IsotropicSplitting.kVec`,
  `TauCeti.IsotropicSplitting.coreVec`: the adelic vectors `x⁻¹ l a`, `x⁻¹ k b` and `x⁻¹ ι x₀ w`.
* `TauCeti.IsotropicSplitting.lCoordVec`, `TauCeti.IsotropicSplitting.kCoordVec`,
  `TauCeti.IsotropicSplitting.ιCoordVec`: the coordinates `a`, `b` and `w` of an adelic vector
  `x⁻¹(l a + ι x₀ w + k b)` of `V`.

## Main results

* `TauCeti.IsotropicSplitting.adelicHeisenbergDatum_lVec_kVec` and its seven companions: the
  Heisenberg datum of `V` on the vectors of the splitting.
* `TauCeti.IsotropicSplitting.frameCoords_kVec`: the frame coordinates of `x⁻¹ k b` are the adelic
  combination of the columns of `k` with coefficients `b`.
* `TauCeti.IsotropicSplitting.swap_kVec`, `TauCeti.IsotropicSplitting.swap_lVec`: exchanging the
  frames exchanges the vectors `x⁻¹ k a` and `x⁻¹ l a`.
* `TauCeti.IsotropicSplitting.lCoordVec_lVec` and its eight companions: the coordinates of the
  vectors `x⁻¹ l a`, `x⁻¹ ι x₀ w` and `x⁻¹ k b`.
* `TauCeti.IsotropicSplitting.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec`: every
  adelic vector `y` of `V` is `x⁻¹(l a + ι x₀ w + k b)` for its coordinates `a`, `w` and `b`.
* `TauCeti.IsotropicSplitting.lVec_rationalVectors`: the frame `l` is the frame `k` of the swapped
  splitting, so it carries rational vectors to rational vectors.
* `TauCeti.IsotropicSplitting.kVec_rationalVectors`,
  `TauCeti.IsotropicSplitting.coreVec_rationalVectors`: the frame `k` and the core carry rational
  vectors to rational vectors.
* `TauCeti.IsotropicSplitting.coreVec_comp`, `TauCeti.IsotropicSplitting.kVec_comp`: the vectors
  of the core and of the frame `k` of a composite splitting `D ∘ D'`.

## References

Ported from `src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the cocycle identities are proved by
expanding coordinates; here they follow from `TauCeti.adelicHeisenbergDatum_adelicMulVec_eq_one`,
`TauCeti.adelicHeisenbergDatum_adelicMulVec` and the Gram identities of the splitting.
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-! ### Vectors in the adelic frames -/

/-- The adelic vectors `x⁻¹ l a`, `a ∈ 𝔸^p`, along the adelic frame `l` of a splitting. -/
def lVec :
    ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.l, D.finiteSplitting.l).adelicMulVec

/-- The adelic vectors `x⁻¹ k b`, `b ∈ 𝔸^p`, along the adelic frame `k` of a splitting. -/
def kVec :
    ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.k, D.finiteSplitting.k).adelicMulVec

/-- The adelic vectors `x⁻¹ ι x₀ w` of the core, for adelic vectors `w` of `V₀`. -/
def coreVec :
    ((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) →ₜ+ (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.ι, D.finiteSplitting.ι).adelicMulVec

/-- The vector `x⁻¹ l a` is `(x_∞⁻¹ l a_∞, x_f⁻¹ l a_f)`. -/
theorem lVec_apply (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.lVec a = (D.infiniteSplitting.l *ᵥ a.1, D.finiteSplitting.l *ᵥ a.2) :=
  Prod.adelicMulVec_apply _ _

/-- The vector `x⁻¹ k b` is `(x_∞⁻¹ k b_∞, x_f⁻¹ k b_f)`. -/
theorem kVec_apply (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.kVec b = (D.infiniteSplitting.k *ᵥ b.1, D.finiteSplitting.k *ᵥ b.2) :=
  Prod.adelicMulVec_apply _ _

/-- The frame coordinates of the vector `x⁻¹ k b` are the adelic combination `∑ⱼ bⱼ kⱼ` of the
columns of `k`. -/
theorem frameCoords_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    V.frameCoords (D.kVec b) =
      ∑ j, adelicVectorEquiv (𝓞 E) E p b j • fun i ↦ algebraMap E 𝔸[E] (D.k.col j i) := by
  have h₁ : (V.frame.1 : Matrix n n _) *ᵥ (D.infiniteSplitting.k *ᵥ b.1) =
      D.k.map (algebraMap E (InfiniteAdeleRing E)) *ᵥ b.1 := by
    rw [mulVec_mulVec, infiniteSplitting_k, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _)]
  have h₂ : (V.frame.2 : Matrix n n _) *ᵥ (D.finiteSplitting.k *ᵥ b.2) =
      D.k.map (algebraMap E 𝔸ᶠ[E]) *ᵥ b.2 := by
    rw [mulVec_mulVec, finiteSplitting_k, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _)]
  funext i
  rw [FramedHermitianSpace.frameCoords_apply, kVec_apply, h₁, h₂]
  refine Prod.ext ?_ ?_ <;>
  simp [mulVec, dotProduct, mul_comm]

/-- The vector `x⁻¹ ι x₀ w` is `(x_∞⁻¹ ι x₀_∞ w_∞, x_f⁻¹ ι x₀_f w_f)`. -/
theorem coreVec_apply (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.coreVec w = (D.infiniteSplitting.ι *ᵥ w.1, D.finiteSplitting.ι *ᵥ w.2) :=
  Prod.adelicMulVec_apply _ _

/-- The vectors `x⁻¹ k a` of the splitting with the frames exchanged are the vectors `x⁻¹ l a` of
the splitting. -/
@[simp]
theorem swap_kVec : D.swap.kVec = D.lVec := by
  ext a <;> simp [kVec_apply, lVec_apply]

/-- The vectors `x⁻¹ l a` of the splitting with the frames exchanged are the vectors `x⁻¹ k a` of
the splitting. -/
@[simp]
theorem swap_lVec : D.swap.lVec = D.kVec := by
  ext a <;> simp [kVec_apply, lVec_apply]

/-- The coordinates `a ∈ 𝔸^p` along the adelic frame `l` of an adelic vector
`y = x⁻¹(l a + ι x₀ w + k b)` of `V`: `y ↦ (lCoord_∞ y_∞, lCoord_f y_f)`. -/
def lCoordVec :
    ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) →ₜ+ (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.lCoord, D.finiteSplitting.lCoord).adelicMulVec

/-- The coordinates `b ∈ 𝔸^p` along the adelic frame `k` of an adelic vector
`y = x⁻¹(l a + ι x₀ w + k b)` of `V`: `y ↦ (kCoord_∞ y_∞, kCoord_f y_f)`. -/
def kCoordVec :
    ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) →ₜ+ (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.kCoord, D.finiteSplitting.kCoord).adelicMulVec

/-- The coordinates `w ∈ 𝔸^{n₀}` along the core of an adelic vector
`y = x⁻¹(l a + ι x₀ w + k b)` of `V`: `y ↦ (ιCoord_∞ y_∞, ιCoord_f y_f)`. -/
def ιCoordVec :
    ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) →ₜ+ (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]) :=
  (D.infiniteSplitting.ιCoord, D.finiteSplitting.ιCoord).adelicMulVec

/-- The coordinates `a` of `y` along `l` are `(lCoord_∞ y_∞, lCoord_f y_f)`. -/
theorem lCoordVec_apply (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.lCoordVec y = (D.infiniteSplitting.lCoord *ᵥ y.1, D.finiteSplitting.lCoord *ᵥ y.2) :=
  Prod.adelicMulVec_apply _ _

/-- The coordinates `b` of `y` along `k` are `(kCoord_∞ y_∞, kCoord_f y_f)`. -/
theorem kCoordVec_apply (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.kCoordVec y = (D.infiniteSplitting.kCoord *ᵥ y.1, D.finiteSplitting.kCoord *ᵥ y.2) :=
  Prod.adelicMulVec_apply _ _

/-- The coordinates `w` of `y` along the core are `(ιCoord_∞ y_∞, ιCoord_f y_f)`. -/
theorem ιCoordVec_apply (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.ιCoordVec y = (D.infiniteSplitting.ιCoord *ᵥ y.1, D.finiteSplitting.ιCoord *ᵥ y.2) :=
  Prod.adelicMulVec_apply _ _

/-- The coordinates along `l` of `x⁻¹ l a` are `a`. -/
@[simp]
theorem lCoordVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.lCoordVec (D.lVec a) = a := by
  simp only [lCoordVec_apply, lVec_apply, mulVec_mulVec, lCoord_mul_l, one_mulVec]

/-- The coordinates along `l` of `x⁻¹ ι x₀ w` vanish. -/
@[simp]
theorem lCoordVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.lCoordVec (D.coreVec w) = 0 := by
  simp only [lCoordVec_apply, coreVec_apply, mulVec_mulVec, lCoord_mul_ι, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along `l` of `x⁻¹ k b` vanish. -/
@[simp]
theorem lCoordVec_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.lCoordVec (D.kVec b) = 0 := by
  simp only [lCoordVec_apply, kVec_apply, mulVec_mulVec, lCoord_mul_k, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along `k` of `x⁻¹ l a` vanish. -/
@[simp]
theorem kCoordVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.kCoordVec (D.lVec a) = 0 := by
  simp only [kCoordVec_apply, lVec_apply, mulVec_mulVec, kCoord_mul_l, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along `k` of `x⁻¹ ι x₀ w` vanish. -/
@[simp]
theorem kCoordVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.kCoordVec (D.coreVec w) = 0 := by
  simp only [kCoordVec_apply, coreVec_apply, mulVec_mulVec, kCoord_mul_ι, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along `k` of `x⁻¹ k b` are `b`. -/
@[simp]
theorem kCoordVec_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.kCoordVec (D.kVec b) = b := by
  simp only [kCoordVec_apply, kVec_apply, mulVec_mulVec, kCoord_mul_k, one_mulVec]

/-- The coordinates along the core of `x⁻¹ l a` vanish. -/
@[simp]
theorem ιCoordVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.ιCoordVec (D.lVec a) = 0 := by
  simp only [ιCoordVec_apply, lVec_apply, mulVec_mulVec, ιCoord_mul_l, zero_mulVec,
    Prod.mk_zero_zero]

/-- The coordinates along the core of `x⁻¹ ι x₀ w` are `w`. -/
@[simp]
theorem ιCoordVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.ιCoordVec (D.coreVec w) = w := by
  simp only [ιCoordVec_apply, coreVec_apply, mulVec_mulVec, ιCoord_mul_ι, one_mulVec]

/-- The coordinates along the core of `x⁻¹ k b` vanish. -/
@[simp]
theorem ιCoordVec_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.ιCoordVec (D.kVec b) = 0 := by
  simp only [ιCoordVec_apply, kVec_apply, mulVec_mulVec, ιCoord_mul_k, zero_mulVec,
    Prod.mk_zero_zero]

/-- **Recomposition along the splitting**: every adelic vector `y` of `V` is
`x⁻¹(l a + ι x₀ w + k b)` for its coordinates `a = lCoordVec y`, `w = ιCoordVec y` and
`b = kCoordVec y`. -/
theorem lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.lVec (D.lCoordVec y) + D.coreVec (D.ιCoordVec y) + D.kVec (D.kCoordVec y) = y := by
  -- Each component is the vector form of `k kCoord + ι ιCoord + l lCoord = 1`.
  refine Prod.ext ?_ ?_
  · simpa [lVec_apply, coreVec_apply, kVec_apply, lCoordVec_apply, ιCoordVec_apply,
      kCoordVec_apply, add_comm, add_left_comm] using
      k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec
        D.infiniteSplitting y.1
  · simpa [lVec_apply, coreVec_apply, kVec_apply, lCoordVec_apply, ιCoordVec_apply,
      kCoordVec_apply, add_comm, add_left_comm] using
      k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec
        D.finiteSplitting y.2

variable (t : E) (ht : t ∈ skewAdjoint E)

/-- The adelic frame `k` is isotropic: `β_s(x⁻¹ k a, x⁻¹ k b) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_kVec_kVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.kVec a) (D.kVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.k, D.finiteSplitting.k))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    D.infiniteSplitting.gram_kk
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kk) a b

/-- The adelic frame `l` is isotropic: `β_s(x⁻¹ l a, x⁻¹ l b) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_lVec_lVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.lVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.l, D.finiteSplitting.l)) t ht
    D.infiniteSplitting.gram_ll
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ll) a b

/-- The core is orthogonal to the frame `k`: `β_s(x⁻¹ ι x₀ w, x⁻¹ k b) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_coreVec_kVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.kVec b) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    D.infiniteSplitting.gram_kι
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kι) w b

/-- The frame `k` is orthogonal to the core: `β_s(x⁻¹ k b, x⁻¹ ι x₀ w) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_kVec_coreVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.kVec b) (D.coreVec w) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.k, D.finiteSplitting.k))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    D.infiniteSplitting.gram_ιk
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιk) b w

/-- The core is orthogonal to the frame `l`: `β_s(x⁻¹ ι x₀ w, x⁻¹ l a) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_coreVec_lVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.lVec a) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.l, D.finiteSplitting.l)) t ht
    D.infiniteSplitting.gram_lι
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_lι) w a

/-- The frame `l` is orthogonal to the core: `β_s(x⁻¹ l a, x⁻¹ ι x₀ w) = 1`. -/
@[simp high]
theorem adelicHeisenbergDatum_lVec_coreVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.coreVec w) = 1 :=
  adelicHeisenbergDatum_adelicMulVec_eq_one
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    D.infiniteSplitting.gram_ιl
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιl) a w

/-- On the core the datum of `V` is that of `V₀`:
`β_s(x⁻¹ ι x₀ w, x⁻¹ ι x₀ w') = β_{s₀}(w, w')`. -/
@[simp high]
theorem adelicHeisenbergDatum_coreVec_coreVec (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))
    (w' : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.coreVec w) (D.coreVec w') =
      adelicHeisenbergDatum n₀ t ht s₀ w w' :=
  adelicHeisenbergDatum_adelicMulVec
    (M := (D.infiniteSplitting.ι, D.finiteSplitting.ι))
    (N := (D.infiniteSplitting.ι, D.finiteSplitting.ι)) t ht
    (by simpa using D.infiniteSplitting.gram_ιι)
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιι) w w'

/-- The frames `l` and `k` are dual: `β_s(x⁻¹ l a, x⁻¹ k b) = β_1(a, b)`, the datum of the
standard signs on `𝔸^p`. -/
@[simp high]
theorem adelicHeisenbergDatum_lVec_kVec (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (D.lVec a) (D.kVec b) = adelicHeisenbergDatum p t ht 1 a b :=
  adelicHeisenbergDatum_adelicMulVec
    (M := (D.infiniteSplitting.l, D.finiteSplitting.l))
    (N := (D.infiniteSplitting.k, D.finiteSplitting.k)) t ht
    (by simpa using D.infiniteSplitting.gram_kl)
    (by simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kl) a b

/-- The frame `k` carries rational vectors to rational vectors: `x⁻¹ k γ = x⁻¹ (k γ)`. -/
@[simp]
theorem kVec_rationalVectors (γ : p → E) :
    D.kVec ((FramedHermitianSpace.standard E p).rationalVectors γ) =
      V.rationalVectors (D.k *ᵥ γ) := by
  rw [FramedHermitianSpace.rationalVectors_apply, FramedHermitianSpace.rationalVectors_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [kVec, Prod.adelicMulVec_apply, infiniteSplitting_k, finiteSplitting_k,
      FramedHermitianSpace.frame_standard, Prod.fst_one, Prod.snd_one, inv_one, Units.val_one,
      one_mulVec, ← mulVec_mulVec, Function.comp_def, RingHom.map_mulVec, Matrix.coe_units_inv]

/-- The frame `l` carries rational vectors to rational vectors: `x⁻¹ l γ = x⁻¹ (l γ)`. -/
@[simp]
theorem lVec_rationalVectors (γ : p → E) :
    D.lVec ((FramedHermitianSpace.standard E p).rationalVectors γ) =
      V.rationalVectors (D.l *ᵥ γ) := by
  rw [← swap_kVec, kVec_rationalVectors, swap_k]

/-- The core carries rational vectors to rational vectors: `x⁻¹ ι x₀ (x₀⁻¹ γ) = x⁻¹ (ι γ)`. -/
@[simp]
theorem coreVec_rationalVectors (γ : n₀ → E) :
    D.coreVec (V₀.rationalVectors γ) = V.rationalVectors (D.ι *ᵥ γ) := by
  rw [FramedHermitianSpace.rationalVectors_apply, FramedHermitianSpace.rationalVectors_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [coreVec, Prod.adelicMulVec_apply, infiniteSplitting_ι, finiteSplitting_ι,
      ← mulVec_mulVec, ← Matrix.coe_units_inv, GeneralLinearGroup.mulVec_inv_mulVec,
      Function.comp_def, RingHom.map_mulVec]

/-! ### Composite splittings and splittings with the same core -/

section Comp

variable {n₁ q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q] {s₁ : n₁ → ℤˣ}
  {V₁ : FramedHermitianSpace E s₁}

/-- The core of a composite splitting: `x⁻¹ (ι ι') x₁ w = x⁻¹ ι x₀ (x₀⁻¹ ι' x₁ w)`. -/
@[simp]
theorem coreVec_comp (D' : IsotropicSplitting V₀.gram V₁.gram q)
    (w : (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) :
    (D.comp D').coreVec w = D.coreVec (D'.coreVec w) := by
  refine Prod.ext ?_ ?_ <;>
    simp [coreVec_apply, mulVec_mulVec, Matrix.mul_assoc, Matrix.map_mul]

/-- The frame `k` of a composite splitting:
`x⁻¹ (k, ι k') (b, b') = x⁻¹ k b + x⁻¹ ι x₀ (x₀⁻¹ k' b')`. -/
theorem kVec_comp (D' : IsotropicSplitting V₀.gram V₁.gram q)
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (b' : (q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) :
    (D.comp D').kVec (adelicSplitEquiv E (Equiv.refl _) (b, b')) =
      D.kVec b + D.coreVec (D'.kVec b') := by
  refine Prod.ext ?_ ?_ <;>
    simp [kVec_apply, coreVec_apply, mulVec_mulVec, Matrix.mul_assoc, Matrix.map_mul, fromCols_map]

/-- Splittings with the same core embedding have the same vectors of the core. -/
theorem coreVec_eq_of_ι_eq {D' : IsotropicSplitting V.gram V₀.gram q} (hι : D'.ι = D.ι) :
    D'.coreVec = D.coreVec := by
  ext w <;> simp [coreVec_apply, hι]

/-- If `k' = k C` for a matrix `C` over `E`, then `x⁻¹ k' b = x⁻¹ k (C b)`, for a splitting `D'`
of `V` over any core. -/
theorem kVec_eq_kVec_adelicMulVec {D' : IsotropicSplitting V.gram V₁.gram q} {C : Matrix p q E}
    (hk : D'.k = D.k * C) (b : (q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) :
    D'.kVec b = D.kVec (Prod.adelicMulVec (C.map (algebraMap E _), C.map (algebraMap E _)) b) := by
  refine Prod.ext ?_ ?_ <;>
    simp [kVec_apply, hk, mulVec_mulVec, Matrix.mul_assoc, Matrix.map_mul]

end Comp

end IsotropicSplitting

end TauCeti
