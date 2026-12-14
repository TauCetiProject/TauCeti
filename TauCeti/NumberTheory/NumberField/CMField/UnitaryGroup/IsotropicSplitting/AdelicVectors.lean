/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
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

## Main results

* `TauCeti.IsotropicSplitting.adelicHeisenbergDatum_lVec_kVec` and its seven companions: the
  Heisenberg datum of `V` on the vectors of the splitting.
* `TauCeti.IsotropicSplitting.swap_kVec`, `TauCeti.IsotropicSplitting.swap_lVec`: exchanging the
  frames exchanges the vectors `x⁻¹ k a` and `x⁻¹ l a`.
* `TauCeti.IsotropicSplitting.lVec_rationalVectors`: the frame `l` is the frame `k` of the swapped
  splitting, so it carries rational vectors to rational vectors.
* `TauCeti.IsotropicSplitting.kVec_rationalVectors`,
  `TauCeti.IsotropicSplitting.coreVec_rationalVectors`: the frame `k` and the core carry rational
  vectors to rational vectors.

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

end IsotropicSplitting

end TauCeti
