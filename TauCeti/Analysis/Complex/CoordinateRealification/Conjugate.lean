/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CoordinateRealification
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Kronecker
public import Mathlib.Topology.Algebra.Star.LinearMap

/-!
# Conjugation and Kronecker products of realified and complexified coordinate operators

The operators `ContinuousLinearMap.realifyCoords g` and `ContinuousLinearMap.complexifyCoords g`
are the realification of a complex coordinate operator and the complexification of a real one. This
file relates them to Kronecker products and to conjugation, for which it uses Mathlib's intrinsic
star `star (toConv g)`, the operator `v ↦ conj (g (conj v))`.

* Complexification preserves Kronecker products (`ContinuousLinearMap.complexifyCoords_kronecker`).
* A complexified operator is its own conjugate
  (`ContinuousLinearMap.intrinsicStar_complexifyCoords`).
* `TauCeti.realConjCoords n` is complex conjugation of `Fin n → ℂ` in the real coordinates
  `TauCeti.realCoords`. It intertwines the realifications of an operator and of its conjugate
  (`ContinuousLinearMap.realConjCoords_realifyCoords`).
* `TauCeti.complexifiedRealCoords n` splits the complexification `Fin (n + n) → ℂ` of the real
  space underlying `Fin n → ℂ` into two copies of `Fin n → ℂ`, by `(a, b) ↦ (a + I b, a - I b)`.
  On these the complexification of the realification of `g` acts by `g` and by its conjugate
  (`ContinuousLinearMap.complexifiedRealCoords_complexifyCoords_realifyCoords`). This is the
  coordinate form of the isomorphism `ℂ ⊗_ℝ V ≅ V ⊕ conj V` for a complex vector space `V`.
-/

public section

open Complex WithConv

namespace TauCeti

/-- Complex conjugation of `Fin n → ℂ` in the real coordinates `TauCeti.realCoords`: it fixes the
real parts and negates the imaginary parts. -/
noncomputable def realConjCoords (n : ℕ) : (Fin (n + n) → ℝ) ≃L[ℝ] (Fin (n + n) → ℝ) :=
  (realCoords n).symm.trans ((starL' ℝ).trans (realCoords n))

/-- In real coordinates, `realConjCoords` conjugates complex vectors. -/
@[simp] theorem realConjCoords_realCoords (n : ℕ) (v : Fin n → ℂ) :
    realConjCoords n (realCoords n v) = realCoords n (star v) := by
  simp [realConjCoords]

/-- `realConjCoords` fixes the block of real parts and negates the block of imaginary parts. -/
theorem splitCoords_realConjCoords (n : ℕ) (w : Fin (n + n) → ℝ) :
    splitCoords (𝕜 := ℝ) n n (realConjCoords n w) =
      ((splitCoords (𝕜 := ℝ) n n w).1, -(splitCoords (𝕜 := ℝ) n n w).2) := by
  obtain ⟨v, rfl⟩ := (realCoords n).surjective w
  rw [realConjCoords_realCoords, splitCoords_realCoords, splitCoords_realCoords]
  ext i <;> simp

/-- The first `n` coordinates of `realConjCoords n w`, the real parts, are those of `w`. -/
@[simp] theorem realConjCoords_apply_castAdd (n : ℕ) (w : Fin (n + n) → ℝ) (i : Fin n) :
    realConjCoords n w (Fin.castAdd n i) = w (Fin.castAdd n i) := by
  obtain ⟨v, rfl⟩ := (realCoords n).surjective w
  simp

/-- The last `n` coordinates of `realConjCoords n w`, the imaginary parts, are the negatives of
those of `w`. -/
@[simp] theorem realConjCoords_apply_addNat (n : ℕ) (w : Fin (n + n) → ℝ) (i : Fin n) :
    realConjCoords n w (i.addNat n) = -w (i.addNat n) := by
  obtain ⟨v, rfl⟩ := (realCoords n).surjective w
  simp

/-- Conjugation in real coordinates is an involution. -/
@[simp] theorem realConjCoords_realConjCoords (n : ℕ) (w : Fin (n + n) → ℝ) :
    realConjCoords n (realConjCoords n w) = w := by
  obtain ⟨v, rfl⟩ := (realCoords n).surjective w
  simp

/-- Conjugation in real coordinates is its own inverse. -/
@[simp] theorem realConjCoords_symm (n : ℕ) : (realConjCoords n).symm = realConjCoords n := by
  ext w : 2
  rw [ContinuousLinearEquiv.symm_apply_eq, realConjCoords_realConjCoords]

/-- The splitting `(a, b) ↦ (a + I b, a - I b)` of `Fin (n + n) → ℂ`, the complexification of the
real coordinates of `Fin n → ℂ`, into `Fin n → ℂ` and its conjugate. The complexification of the
real coordinates of `v` goes to `(v, conj v)`
(`TauCeti.complexifiedRealCoords_ofReal_realCoords`). -/
noncomputable def complexifiedRealCoords (n : ℕ) :
    (Fin (n + n) → ℂ) ≃L[ℂ] (Fin n → ℂ) × (Fin n → ℂ) :=
  let p₁ := ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ)
  let p₂ := ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)
  (splitCoords n n).trans <|
    ContinuousLinearEquiv.ofContinuousLinearMap ((p₁ + I • p₂).prod (p₁ - I • p₂))
      (((2⁻¹ : ℂ) • (p₁ + p₂)).prod ((-(I / 2)) • (p₁ - p₂)))
      (ContinuousLinearMap.ext fun p ↦ by
        ext i
        · simp [p₁, p₂]
          linear_combination ((p.2 i - p.1 i) / 2) * I_sq
        · simp [p₁, p₂]
          linear_combination ((p.1 i - p.2 i) / 2) * I_sq)
      (ContinuousLinearMap.ext fun p ↦ by
        ext i
        · simp [p₁, p₂]
          ring
        · simp [p₁, p₂]
          linear_combination (-p.2 i) * I_sq)

/-- The two components of `complexifiedRealCoords n w`, in terms of the blocks of `w`. -/
theorem complexifiedRealCoords_apply (n : ℕ) (w : Fin (n + n) → ℂ) :
    complexifiedRealCoords n w =
      ((splitCoords (𝕜 := ℂ) n n w).1 + I • (splitCoords (𝕜 := ℂ) n n w).2,
        (splitCoords (𝕜 := ℂ) n n w).1 - I • (splitCoords (𝕜 := ℂ) n n w).2) :=
  (rfl)

/-- The inverse of `complexifiedRealCoords n` recovers the two blocks `(p + q) / 2` and
`-(I / 2) (p - q)` from the components `(p, q)`. -/
theorem complexifiedRealCoords_symm_apply (n : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ)) :
    (complexifiedRealCoords n).symm p =
      (splitCoords (𝕜 := ℂ) n n).symm ((2⁻¹ : ℂ) • (p.1 + p.2), (-(I / 2)) • (p.1 - p.2)) :=
  (rfl)

/-- The first `n` coordinates of `(complexifiedRealCoords n).symm (p, q)` are `(p + q) / 2`. -/
@[simp] theorem complexifiedRealCoords_symm_apply_castAdd (n : ℕ)
    (p : (Fin n → ℂ) × (Fin n → ℂ)) (i : Fin n) :
    (complexifiedRealCoords n).symm p (Fin.castAdd n i) = 2⁻¹ * (p.1 i + p.2 i) := by
  rw [complexifiedRealCoords_symm_apply, splitCoords_symm_apply, Fin.append_left]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- The last `n` coordinates of `(complexifiedRealCoords n).symm (p, q)` are
`-(I / 2) (p - q)`. -/
@[simp] theorem complexifiedRealCoords_symm_apply_addNat (n : ℕ)
    (p : (Fin n → ℂ) × (Fin n → ℂ)) (i : Fin n) :
    (complexifiedRealCoords n).symm p (i.addNat n) = -(I / 2) * (p.1 i - p.2 i) := by
  rw [complexifiedRealCoords_symm_apply, splitCoords_symm_apply, ← Fin.natAdd_eq_addNat,
    Fin.append_right]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- The complexification of the real coordinates of a complex vector `v` splits as
`(v, conj v)`. -/
@[simp] theorem complexifiedRealCoords_ofReal_realCoords (n : ℕ) (v : Fin n → ℂ) :
    complexifiedRealCoords n (fun k ↦ (realCoords n v k : ℂ)) = (v, star v) := by
  rw [complexifiedRealCoords_apply]
  ext i <;> apply Complex.ext <;> simp

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {m n m' n' : ℕ}

/-- Complexification of real coordinate operators preserves Kronecker products. -/
@[simp] theorem complexifyCoords_kronecker (f : (Fin m → ℝ) →L[ℝ] (Fin m' → ℝ))
    (g : (Fin n → ℝ) →L[ℝ] (Fin n' → ℝ)) :
    (f.kronecker g).complexifyCoords = f.complexifyCoords.kronecker g.complexifyCoords := by
  ext v k : 2
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp

/-- A complexified operator is its own conjugate. -/
@[simp] theorem intrinsicStar_complexifyCoords (g : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
    star (toConv g.complexifyCoords) = toConv g.complexifyCoords := by
  ext v i
  apply Complex.ext <;> simp [← Pi.neg_def]

/-- Conjugation in real coordinates intertwines the realifications of an operator and of its
conjugate. -/
theorem realConjCoords_realifyCoords (g : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ))
    (w : Fin (m + m) → ℝ) :
    realConjCoords n (g.realifyCoords w) =
      (star (toConv g)).ofConv.realifyCoords (realConjCoords m w) := by
  obtain ⟨v, rfl⟩ := (realCoords m).surjective w
  simp

/-- Conjugation in real coordinates carries the realification of the conjugate of an operator back
to the realification of the operator. -/
theorem realConjCoords_realifyCoords_intrinsicStar (g : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ))
    (w : Fin (m + m) → ℝ) :
    realConjCoords n ((star (toConv g)).ofConv.realifyCoords w) =
      g.realifyCoords (realConjCoords m w) := by
  rw [realConjCoords_realifyCoords, toConv_ofConv, star_star, ofConv_toConv]

/-- On the two summands of `TauCeti.complexifiedRealCoords`, the complexification of the
realification of `g` acts by `g` and by its conjugate. -/
theorem complexifiedRealCoords_complexifyCoords_realifyCoords
    (g : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (w : Fin (m + m) → ℂ) :
    complexifiedRealCoords n (g.realifyCoords.complexifyCoords w) =
      (g (complexifiedRealCoords m w).1,
        (star (toConv g)).ofConv (complexifiedRealCoords m w).2) := by
  -- Both sides are complex-linear in `w`, so it is enough to compare them on real vectors.
  suffices h : (complexifiedRealCoords n).toContinuousLinearMap.comp
      g.realifyCoords.complexifyCoords =
        (g.prodMap (star (toConv g)).ofConv).comp
          (complexifiedRealCoords m).toContinuousLinearMap from
    DFunLike.congr_fun h w
  refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin (m + m))).ext fun k ↦ ?_)
  obtain ⟨v, hv⟩ := (realCoords m).surjective (Pi.single k 1)
  have hk : (Pi.single k 1 : Fin (m + m) → ℂ) = fun l ↦ (realCoords m v l : ℂ) := by
    ext l
    simp [hv, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]
  rw [Pi.basisFun_apply, hk]
  simp

end ContinuousLinearMap
