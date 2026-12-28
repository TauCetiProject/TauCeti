/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.LinearAlgebra.Matrix.Block.Submatrix
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Hyperbolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Base-adapted splittings of hermitian spaces with an adelic frame

Let `E` be a CM field, `V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames, and
`D = (k, l, ι)` an isotropic splitting of `J` over `J₀` along `p`
(`TauCeti.IsotropicSplitting`). Its **adelic frames** are the adelic matrices `x⁻¹ l`, `x⁻¹ k` and
`x⁻¹ ι x₀`, assembled from the normalized splittings `D.infiniteSplitting` and `D.finiteSplitting`
(`TauCeti.IsotropicSplitting.infiniteSplitting`, `TauCeti.IsotropicSplitting.finiteSplitting`);
placed side by side they form the adelic matrix `TauCeti.IsotropicSplitting.adelicFrames V V₀ D`
with columns indexed by `(p ⊕ p) ⊕ n₀`. The splitting is **base-adapted**
(`TauCeti.IsotropicSplitting.IsBaseAdapted`) if this matrix is orthonormal at the infinite places
and integral at the finite places (`TauCeti.IsOrthoIntegral`).

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.conjTranspose_infiniteSplitting_k_mul_self`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.infiniteSplitting_lCoord_mul_conjTranspose_self`: the
  columns of `k` and the rows of `lCoord` are orthonormal at the infinite places.
* `TauCeti.IsotropicSplitting.adelicLevi_fst_mul_adelicFrames_fst`,
  `TauCeti.IsotropicSplitting.adelicLevi_snd_mul_adelicFrames_snd`: the adelic Levi element
  `m(a, g₀)` acts on the adelic frames by `diag((a⁻¹)*, a, g₀)`.
* `TauCeti.IsotropicSplitting.frame_fst_hyperbolic_mul_adelicLevi_fst`,
  `TauCeti.IsotropicSplitting.frame_snd_hyperbolic_mul_adelicLevi_snd`: for the hyperbolic
  splitting of `H_p` over a space of rank zero, the frame `x_H` of `H_p` satisfies
  `x_H m(a, 1) = diag((a⁻¹)*, a) x_H`.
* `TauCeti.IsotropicSplitting.isBaseAdapted_hyperbolic`: the hyperbolic splitting of the hyperbolic
  space `H_p` over a space of rank zero, with `l` the first and `k` the second copy of `p`, is
  base-adapted.
* `TauCeti.IsotropicSplitting.isBaseAdapted_removeHyperbolic`: the splitting
  `TauCeti.IsotropicSplitting.removeHyperbolic` of `H_q ⊕ V` over `V` that removes the planes is
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.swap`: exchanging `k` and `l` keeps a splitting
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.comp`: the composite of two base-adapted splittings is
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.reindex`: reindexing the frames keeps a splitting
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.reindexAmbient`: renumbering the coordinates of `V`
  along a bijection, with the rows of the frames (`TauCeti.IsotropicSplitting.reindexAmbient`),
  keeps a splitting base-adapted.
* `TauCeti.IsotropicSplitting.exists_isBaseAdapted`: **base-adapted splittings exist.** Given
  integral finite adeles `c` with `conj c · c = −1` and `ε` with `ε + conj ε = 1`, for signs `t`
  that are, after renumbering, those of `|p|` hyperbolic planes followed by the signs of `V₀`, there
  is a space with signs `t` and a base-adapted splitting of it over `V₀` along `p`.
* `TauCeti.IsotropicSplitting.exists_isBaseAdapted_of_card_eq`: the same, finding the
  renumbering itself: if each sign occurs in `t` exactly `|p|` more times than in the signs of
  `V₀`, there are a space `V` of signs `t` and a base-adapted splitting of `V` over `V₀` along `p`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.splitOff`: splitting off hyperbolic planes from a
  base-adapted splitting along `p ⊕ q` gives a base-adapted splitting over `H_q ⊕ V₀` along `p`.
  Composing this transported splitting with the transported splitting that removes the planes
  recovers the original splitting
  (`TauCeti.IsotropicSplitting.splitOff_copy_comp_removeHyperbolic`, following
  `TauCeti.IsotropicSplitting.splitOff_comp_removePlanes`).

In the statements involving `H_p`, its frame is the one of
`TauCeti.FramedHermitianSpace.hyperbolic`, for integral finite adeles `c` with `conj c · c = −1`
and `ε` with `ε + conj ε = 1`. Base-adaptedness is defined only for splittings of the Gram matrix
of `V` over that of `V₀`; the splittings `TauCeti.IsotropicSplitting.hyperbolic`,
`TauCeti.IsotropicSplitting.removePlanes` and `TauCeti.IsotropicSplitting.splitOff`, built for
explicit Gram matrices, are transported to the Gram matrices of the framed spaces by
`TauCeti.IsotropicSplitting.copy`, which keeps the frames and the core embedding.

## Attribution

The notion and these results follow `New.Exchange.IsBaseAdapted`, `New.hyperbolicSplitting`,
`New.Exchange.removePlanes`, `New.Exchange.exists_isBaseAdapted_reindex`,
`New.Exchange.exists_isBaseAdapted_comp_removePlanes`, and the swap and composition instances in
`src/Lib/Weil/MixedModel/AdaptedSplitting.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here is independent of that code.
`TauCeti.IsotropicSplitting.exists_isBaseAdapted` follows `New.Exchange.exists_isBaseAdapted` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which states the hypothesis on the signs by
their number and their count of minus signs.
`TauCeti.IsotropicSplitting.exists_isBaseAdapted_of_card_eq` states that hypothesis by the
number of occurrences of each sign instead.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField LieAlgebra.Orthogonal
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

/-! ### Column reordering for composite splittings -/

section CompColsEquiv

variable (p q n₀ : Type*)

/-- The reordering `((p ⊕ q) ⊕ (p ⊕ q)) ⊕ n₀ ≃ (p ⊕ p) ⊕ ((q ⊕ q) ⊕ n₀)` matching the columns of a
composite splitting `D₁.comp D₂` along `p ⊕ q` with the columns of `D₁` followed by those of
`D₂`. -/
def compColsEquiv :
    ((p ⊕ q) ⊕ (p ⊕ q)) ⊕ n₀ ≃ (p ⊕ p) ⊕ ((q ⊕ q) ⊕ n₀) :=
  (Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans (Equiv.sumAssoc _ _ _)

/-- `compColsEquiv` sends the `p`-component of the first summand to `inl (inl a)`. -/
@[simp]
theorem compColsEquiv_apply_inl_inl_inl (a : p) :
    compColsEquiv p q n₀ (.inl (.inl (.inl a))) = .inl (.inl a) := (rfl)

/-- `compColsEquiv` sends the `q`-component of the first summand to `inr (inl (inl b))`. -/
@[simp]
theorem compColsEquiv_apply_inl_inl_inr (b : q) :
    compColsEquiv p q n₀ (.inl (.inl (.inr b))) = .inr (.inl (.inl b)) := (rfl)

/-- `compColsEquiv` sends the `p`-component of the second summand to `inl (inr a)`. -/
@[simp]
theorem compColsEquiv_apply_inl_inr_inl (a : p) :
    compColsEquiv p q n₀ (.inl (.inr (.inl a))) = .inl (.inr a) := (rfl)

/-- `compColsEquiv` sends the `q`-component of the second summand to `inr (inl (inr b))`. -/
@[simp]
theorem compColsEquiv_apply_inl_inr_inr (b : q) :
    compColsEquiv p q n₀ (.inl (.inr (.inr b))) = .inr (.inl (.inr b)) := (rfl)

/-- `compColsEquiv` sends the base summand to `inr (inr c)`. -/
@[simp]
theorem compColsEquiv_apply_inr (c : n₀) :
    compColsEquiv p q n₀ (.inr c) = .inr (.inr c) := (rfl)

/-- `(compColsEquiv).symm` sends `inl (inl a)` back to `inl (inl (inl a))`. -/
@[simp]
theorem compColsEquiv_symm_apply_inl_inl (a : p) :
    (compColsEquiv p q n₀).symm (.inl (.inl a)) = .inl (.inl (.inl a)) := (rfl)

/-- `(compColsEquiv).symm` sends `inl (inr a)` back to `inl (inr (inl a))`. -/
@[simp]
theorem compColsEquiv_symm_apply_inl_inr (a : p) :
    (compColsEquiv p q n₀).symm (.inl (.inr a)) = .inl (.inr (.inl a)) := (rfl)

/-- `(compColsEquiv).symm` sends `inr (inl (inl b))` back to `inl (inl (inr b))`. -/
@[simp]
theorem compColsEquiv_symm_apply_inr_inl_inl (b : q) :
    (compColsEquiv p q n₀).symm (.inr (.inl (.inl b))) = .inl (.inl (.inr b)) := (rfl)

/-- `(compColsEquiv).symm` sends `inr (inl (inr b))` back to `inl (inr (inr b))`. -/
@[simp]
theorem compColsEquiv_symm_apply_inr_inl_inr (b : q) :
    (compColsEquiv p q n₀).symm (.inr (.inl (.inr b))) = .inl (.inr (.inr b)) := (rfl)

/-- `(compColsEquiv).symm` sends `inr (inr c)` back to `inr c`. -/
@[simp]
theorem compColsEquiv_symm_apply_inr_inr (c : n₀) :
    (compColsEquiv p q n₀).symm (.inr (.inr c)) = .inr c := (rfl)

end CompColsEquiv

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ n₁ p q : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
  [DecidableEq n₁] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ}
  {A : Matrix n n E} {A₀ : Matrix n₀ n₀ E} {A₁ : Matrix n₁ n₁ E}

/-! ### Column concatenation -/

section Cols

variable {R : Type*} [CommRing R] [StarRing R]

/-- The columns `(l, k, ι)` of a splitting, side by side. -/
private def cols {B : Matrix n n R} {B₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting B B₀ p) :
    Matrix n ((p ⊕ p) ⊕ n₀) R :=
  fromCols (fromCols D.l D.k) D.ι

end Cols

/-! ### The adelic frames of a splitting -/

/-- The **adelic frames** `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` of a splitting `D = (k, l, ι)` of a space
`V = (J, x)` over a space `V₀ = (J₀, x₀)`, side by side, assembled from `D.infiniteSplitting` and
`D.finiteSplitting`. -/
def adelicFrames (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) :
    Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E] :=
  (cols D.infiniteSplitting, cols D.finiteSplitting)

/-- The adelic frames of `D`, as the columns of the pullbacks by the frames of the base changes of
`D` to the infinite and finite adeles. -/
private theorem adelicFrames_eq (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) :
    adelicFrames V V₀ D =
      (cols ((D.map (f := algebraMap E (InfiniteAdeleRing E)) algebraMap_star_comm).pullback
          V.star_mul_gram_mul_fst V₀.star_mul_gram_mul_fst),
        cols ((D.map (f := algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm).pullback
          V.star_mul_gram_mul_snd V₀.star_mul_gram_mul_snd)) := by
  simp only [adelicFrames, cols, infiniteSplitting_l, infiniteSplitting_k, infiniteSplitting_ι,
    finiteSplitting_l, finiteSplitting_k, finiteSplitting_ι, pullback_l, pullback_k, pullback_ι,
    map_l, map_k, map_ι]

/-- The archimedean component of the adelic frames of `D`. -/
@[simp]
theorem adelicFrames_fst (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) :
    (adelicFrames V V₀ D).1 =
      fromCols
        (fromCols ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.l.map (algebraMap E _))
          ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.k.map (algebraMap E _)))
        ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.ι.map (algebraMap E _) *
          (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))) := by
  simp only [adelicFrames, cols, infiniteSplitting_l, infiniteSplitting_k, infiniteSplitting_ι,
    Matrix.coe_units_inv, Matrix.mul_assoc]

/-- The finite component of the adelic frames of `D`. -/
@[simp]
theorem adelicFrames_snd (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) :
    (adelicFrames V V₀ D).2 =
      fromCols
        (fromCols ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.l.map (algebraMap E _))
          ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.k.map (algebraMap E _)))
        ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.ι.map (algebraMap E _) *
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
  simp only [adelicFrames, cols, finiteSplitting_l, finiteSplitting_k, finiteSplitting_ι,
    Matrix.coe_units_inv, Matrix.mul_assoc]

/-- The archimedean component of the adelic frames of `D` is the columns `(l, k, ι)` of
`D.infiniteSplitting`, side by side. -/
theorem adelicFrames_fst_eq_fromCols_infiniteSplitting (V : FramedHermitianSpace E s)
    (V₀ : FramedHermitianSpace E s₀) (D : IsotropicSplitting V.gram V₀.gram p) :
    (adelicFrames V V₀ D).1 =
      fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι :=
  (rfl)

/-- The finite component of the adelic frames of `D` is the columns `(l, k, ι)` of
`D.finiteSplitting`, side by side. -/
theorem adelicFrames_snd_eq_fromCols_finiteSplitting (V : FramedHermitianSpace E s)
    (V₀ : FramedHermitianSpace E s₀) (D : IsotropicSplitting V.gram V₀.gram p) :
    (adelicFrames V V₀ D).2 =
      fromCols (fromCols D.finiteSplitting.l D.finiteSplitting.k) D.finiteSplitting.ι :=
  (rfl)

/-- A splitting `D` of the Gram matrix of `V` over that of `V₀` is **base-adapted** if its adelic
frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` are orthonormal at the infinite places and integral at the finite
places. -/
def IsBaseAdapted (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) : Prop :=
  IsOrthoIntegral (adelicFrames V V₀ D)

/-- A splitting is base-adapted if and only if its concatenated adelic frames are orthonormal at the
infinite places and integral at the finite places (`TauCeti.IsOrthoIntegral`). -/
theorem isBaseAdapted_iff {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} :
    IsBaseAdapted V V₀ D ↔ IsOrthoIntegral (adelicFrames V V₀ D) :=
  Iff.rfl

/-- The finite frames `x⁻¹ k`, `x⁻¹ ι x₀` and `x⁻¹ l` of a base-adapted splitting are integral. -/
theorem IsBaseAdapted.finiteSplitting_mem_integralAdeles {V : FramedHermitianSpace E s}
    {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
    (hD : IsBaseAdapted V V₀ D) (i : n) :
    (∀ j, D.finiteSplitting.k i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      (∀ j, D.finiteSplitting.ι i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
        ∀ j, D.finiteSplitting.l i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  have h_mem := (isBaseAdapted_iff.1 hD).mem_integralAdeles i
  rw [adelicFrames_snd_eq_fromCols_finiteSplitting] at h_mem
  exact ⟨fun j ↦ h_mem (.inl (.inr j)), fun j ↦ h_mem (.inr j), fun j ↦ h_mem (.inl (.inl j))⟩

/-- For a base-adapted splitting the columns of `k` are orthonormal at the infinite places. -/
theorem IsBaseAdapted.conjTranspose_infiniteSplitting_k_mul_self {V : FramedHermitianSpace E s}
    {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
    (hD : IsBaseAdapted V V₀ D) : D.infiniteSplitting.kᴴ * D.infiniteSplitting.k = 1 := by
  have h := (isBaseAdapted_iff.1 hD).conjTranspose_mul_self
  rw [adelicFrames_fst_eq_fromCols_infiniteSplitting] at h
  ext i j
  simpa only [Matrix.mul_apply, conjTranspose_apply, fromCols_apply_inl, fromCols_apply_inr,
    Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] using
    congrFun₂ h (.inl (.inr i)) (.inl (.inr j))

/-- For a base-adapted splitting the rows of `lCoord` are orthonormal at the infinite places. -/
theorem IsBaseAdapted.infiniteSplitting_lCoord_mul_conjTranspose_self
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D) :
    D.infiniteSplitting.lCoord * D.infiniteSplitting.lCoordᴴ = 1 := by
  rw [lCoord_def, conjTranspose_mul, D.infiniteSplitting.isHermitian.eq,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    diagonal_intCast_units_mul_self, Matrix.one_mul,
    hD.conjTranspose_infiniteSplitting_k_mul_self]

/-! ### Shared ring-level frame algebra -/

section RingHelper

variable {R : Type*} [CommRing R] [StarRing R] {f : E →+* R} (hf : ∀ r, f (star r) = star (f r))
  {B : Matrix n n R} {B₀ : Matrix n₀ n₀ R} {B₁ : Matrix n₁ n₁ R}
  {x : GL n R} {x₀ : GL n₀ R} {x₁ : GL n₁ R}

/-- The columns of the pullback by frames `x`, `x₀` of the base change of `D` along `f`. -/
private theorem cols_pullback_map (D : IsotropicSplitting A A₀ p)
    (hx : star (x : Matrix n n R) * A.map f * x = B)
    (hx₀ : star (x₀ : Matrix n₀ n₀ R) * A₀.map f * x₀ = B₀) :
    cols ((D.map hf).pullback hx hx₀) =
      fromCols
        (fromCols ((↑x⁻¹ : Matrix n n R) * D.l.map f) ((↑x⁻¹ : Matrix n n R) * D.k.map f))
        ((↑x⁻¹ : Matrix n n R) * D.ι.map f * (x₀ : Matrix n₀ n₀ R)) := by
  simp only [cols, pullback_l, pullback_k, pullback_ι, map_l, map_k, map_ι, Matrix.coe_units_inv,
    Matrix.mul_assoc]

private theorem cols_pullback_map_swap (D : IsotropicSplitting A A₀ p)
    (hx : star (x : Matrix n n R) * A.map f * x = B)
    (hx₀ : star (x₀ : Matrix n₀ n₀ R) * A₀.map f * x₀ = B₀) :
    cols ((D.swap.map hf).pullback hx hx₀) =
      (cols ((D.map hf).pullback hx hx₀)).submatrix id (Sum.map Sum.swap id) := by
  rw [cols_pullback_map, cols_pullback_map]
  funext i j
  rcases j with (j | j) | j <;> simp

private theorem cols_pullback_map_reindex {p' : Type*} [Fintype p'] [DecidableEq p']
    (D : IsotropicSplitting A A₀ p) (e : p ≃ p')
    (hx : star (x : Matrix n n R) * A.map f * x = B)
    (hx₀ : star (x₀ : Matrix n₀ n₀ R) * A₀.map f * x₀ = B₀) :
    cols (((D.reindex e).map hf).pullback hx hx₀) =
      (cols ((D.map hf).pullback hx hx₀)).submatrix id
        (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀)) := by
  rw [cols_pullback_map, cols_pullback_map]
  ext i ((j | j) | j) : 2 <;> simp [Matrix.mul_apply]

private theorem cols_pullback_map_comp (D₁ : IsotropicSplitting A A₁ p)
    (D₂ : IsotropicSplitting A₁ A₀ q)
    (hx : star (x : Matrix n n R) * A.map f * x = B)
    (hx₁ : star (x₁ : Matrix n₁ n₁ R) * A₁.map f * x₁ = B₁)
    (hx₀ : star (x₀ : Matrix n₀ n₀ R) * A₀.map f * x₀ = B₀) :
    cols (((D₁.comp D₂).map hf).pullback hx hx₀) =
      (cols ((D₁.map hf).pullback hx hx₁) *
          fromBlocks 1 0 0 (cols ((D₂.map hf).pullback hx₁ hx₀))).submatrix id
        (compColsEquiv p q n₀) := by
  rw [cols_pullback_map, cols_pullback_map, cols_pullback_map]
  have hmul :
      fromCols
          (fromCols ((↑x⁻¹ : Matrix n n R) * D₁.l.map f) ((↑x⁻¹ : Matrix n n R) * D₁.k.map f))
          ((↑x⁻¹ : Matrix n n R) * D₁.ι.map f * (x₁ : Matrix n₁ n₁ R)) *
        fromBlocks 1 0 0
          (fromCols
            (fromCols ((↑x₁⁻¹ : Matrix n₁ n₁ R) * D₂.l.map f)
              ((↑x₁⁻¹ : Matrix n₁ n₁ R) * D₂.k.map f))
            ((↑x₁⁻¹ : Matrix n₁ n₁ R) * D₂.ι.map f * (x₀ : Matrix n₀ n₀ R))) =
        fromCols
          (fromCols ((↑x⁻¹ : Matrix n n R) * D₁.l.map f) ((↑x⁻¹ : Matrix n n R) * D₁.k.map f))
          (fromCols
            (fromCols ((↑x⁻¹ : Matrix n n R) * (D₁.ι.map f * D₂.l.map f))
              ((↑x⁻¹ : Matrix n n R) * (D₁.ι.map f * D₂.k.map f)))
            ((↑x⁻¹ : Matrix n n R) * (D₁.ι.map f * (D₂.ι.map f * (x₀ : Matrix n₀ n₀ R))))) := by
    simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
      zero_add, mul_fromCols, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc x₁.val, Units.mul_inv, Matrix.one_mul]
  rw [hmul]
  funext i j
  rcases j with ((a | b) | (a | b)) | c <;>
    simp [fromCols_map, mul_fromCols, Matrix.map_mul, Matrix.mul_assoc]

private theorem cols_pullback_map_hyperbolic [IsEmpty n₀] {x : GL (p ⊕ p) R} {B : Matrix _ _ R}
    {A' : Matrix (p ⊕ p) (p ⊕ p) E} (A₀ : Matrix n₀ n₀ E) (hA : A' = JD p E)
    (hx : star (x : Matrix (p ⊕ p) (p ⊕ p) R) * A'.map f * (x : Matrix (p ⊕ p) (p ⊕ p) R) = B)
    (hx₀ : star (x₀ : Matrix n₀ n₀ R) * A₀.map f * x₀ = B₀) :
    cols ((((IsotropicSplitting.hyperbolic p A₀).copy hA rfl).map hf).pullback hx hx₀) =
      (↑x⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀) := by
  rw [cols_pullback_map]
  simp only [copy_l, copy_k, copy_ι]
  have hlk : fromCols ((IsotropicSplitting.hyperbolic p A₀).l.map f)
      ((IsotropicSplitting.hyperbolic p A₀).k.map f) = 1 := by
    rw [hyperbolic_l, hyperbolic_k, fromRows_map, fromRows_map, fromCols_fromRows_eq_fromBlocks,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _), fromBlocks_one]
  have hmul : fromCols ((↑x⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R) *
        (IsotropicSplitting.hyperbolic p A₀).l.map f)
      ((↑x⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R) *
        (IsotropicSplitting.hyperbolic p A₀).k.map f) =
      (↑x⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R) := by
    rw [← mul_fromCols, hlk, Matrix.mul_one]
  funext i j
  rcases j with j | j
  · simpa using congr_fun₂ hmul i j
  · exact isEmptyElim j

private theorem cols_pullback_map_removePlanes {x : GL ((q ⊕ q) ⊕ n₀) R} {B : Matrix _ _ R}
    (xH : GL (q ⊕ q) R) (hxH : x = fromBlocksGL (xH, x₀))
    {A' : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) E} (hA₀ : A₀.IsHermitian) (hu : IsUnit A₀)
    (hA : A' = fromBlocks (JD q E) 0 0 A₀)
    (hx : star (x : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) * A'.map f *
      (x : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) = B)
    (hx₀ : star (x₀ : Matrix n₀ n₀ R) * A₀.map f * x₀ = B₀) :
    cols ((((removePlanes (R := E) q hA₀ hu).copy hA rfl).map hf).pullback hx hx₀) =
      fromBlocks (↑xH⁻¹ : Matrix (q ⊕ q) (q ⊕ q) R) 0 0 1 := by
  subst hxH
  rw [cols_pullback_map]
  simp only [copy_l, copy_k, copy_ι]
  have hinv : (↑(fromBlocksGL (xH, x₀))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) =
      fromBlocks (↑xH⁻¹ : Matrix (q ⊕ q) (q ⊕ q) R) 0 0 (↑x₀⁻¹ : Matrix n₀ n₀ R) := by
    rw [← map_inv, Prod.inv_mk, coe_fromBlocksGL]
  have h1 : fromCols ((removePlanes (R := E) q hA₀ hu).l.map f)
      ((removePlanes (R := E) q hA₀ hu).k.map f) = fromRows (1 : Matrix (q ⊕ q) (q ⊕ q) R) 0 := by
    rw [removePlanes_l, removePlanes_k, fromRows_map, fromRows_map, fromRows_map, fromRows_map,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
    ext ((i | i) | i) (j | j) : 2 <;> simp [Matrix.one_apply]
  have hlk : fromCols ((↑(fromBlocksGL (xH, x₀))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) *
        (removePlanes (R := E) q hA₀ hu).l.map f)
      ((↑(fromBlocksGL (xH, x₀))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) *
        (removePlanes (R := E) q hA₀ hu).k.map f) =
      fromRows (↑xH⁻¹ : Matrix (q ⊕ q) (q ⊕ q) R) 0 := by
    rw [← mul_fromCols, h1, hinv, fromBlocks_mul_fromRows]
    simp
  have hι : (↑(fromBlocksGL (xH, x₀))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) *
      (removePlanes (R := E) q hA₀ hu).ι.map f * (x₀ : Matrix n₀ n₀ R) = fromRows 0 1 := by
    rw [hinv, removePlanes_ι, fromRows_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Units.inv_mul]
  rw [hlk, hι, fromCols_fromRows_eq_fromBlocks]

private theorem cols_pullback_map_splitOff {x₀' : GL ((q ⊕ q) ⊕ n₀) R} {B₀' : Matrix _ _ R}
    (xH : GL (q ⊕ q) R) (hx₀' : x₀' = fromBlocksGL (xH, x₀))
    {A₀' : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) E} (D : IsotropicSplitting A A₀ (p ⊕ q))
    (hA₀ : A₀' = fromBlocks (JD q E) 0 0 A₀)
    (hx : star (x : Matrix n n R) * A.map f * x = B)
    (hx₀ : star (x₀ : Matrix n₀ n₀ R) * A₀.map f * x₀ = B₀)
    (hy₀ : star (x₀' : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) * A₀'.map f *
      (x₀' : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) = B₀') :
    cols (((D.splitOff.copy rfl hA₀).map hf).pullback hx hy₀) =
      (cols ((D.map hf).pullback hx hx₀)).submatrix id (compColsEquiv p q n₀).symm *
        fromBlocks 1 0 0 (fromBlocks (xH : Matrix (q ⊕ q) (q ⊕ q) R) 0 0 1) := by
  subst hx₀'
  rw [cols_pullback_map, cols_pullback_map]
  simp only [copy_l, copy_k, copy_ι]
  have hsplit : (fromCols
        (fromCols ((↑x⁻¹ : Matrix n n R) * D.l.map f) ((↑x⁻¹ : Matrix n n R) * D.k.map f))
        ((↑x⁻¹ : Matrix n n R) * D.ι.map f * (x₀ : Matrix n₀ n₀ R))).submatrix id
          (compColsEquiv p q n₀).symm =
      fromCols
        (fromCols ((↑x⁻¹ : Matrix n n R) * D.splitOff.l.map f)
          ((↑x⁻¹ : Matrix n n R) * D.splitOff.k.map f))
        (fromCols
          (fromCols ((↑x⁻¹ : Matrix n n R) * (D.l.submatrix id Sum.inr).map f)
            ((↑x⁻¹ : Matrix n n R) * (D.k.submatrix id Sum.inr).map f))
          ((↑x⁻¹ : Matrix n n R) * D.ι.map f * (x₀ : Matrix n₀ n₀ R))) := by
    ext i ((j | j) | ((j | j) | j)) : 2 <;> simp [Matrix.mul_apply]
  rw [hsplit]
  simp only [splitOff_ι, fromCols_map, mul_fromCols, coe_fromBlocksGL,
    fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]

end RingHelper

/-! ### Exchanging the frames -/

/-- The adelic frames of `D.swap` are those of `D` with the two frame blocks exchanged. -/
theorem adelicFrames_swap (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) :
    adelicFrames V V₀ D.swap =
      ((adelicFrames V V₀ D).1.submatrix id (Sum.map Sum.swap id),
        (adelicFrames V V₀ D).2.submatrix id (Sum.map Sum.swap id)) :=
by
  rw [adelicFrames_eq, adelicFrames_eq]
  exact Prod.ext (cols_pullback_map_swap _ D _ _) (cols_pullback_map_swap _ D _ _)

/-- **Exchanging the frames keeps a splitting base-adapted.** -/
theorem IsBaseAdapted.swap {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D) :
    IsBaseAdapted V V₀ D.swap := by
  rw [isBaseAdapted_iff, adelicFrames_swap]
  exact (isBaseAdapted_iff.mp hD).submatrix (Equiv.refl n)
    (Sum.map_injective.2 ⟨Sum.swap_leftInverse.injective, Function.injective_id⟩)

/-! ### Reindexing the frames -/

/-- The adelic frames of `D.reindex e` are those of `D` with the two frame blocks reindexed along
`e.symm`. -/
theorem adelicFrames_reindex {p' : Type*} [Fintype p'] [DecidableEq p']
    (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) (e : p ≃ p') :
    adelicFrames V V₀ (D.reindex e) =
      ((adelicFrames V V₀ D).1.submatrix id
          (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀)),
        (adelicFrames V V₀ D).2.submatrix id
          (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀))) :=
by
  rw [adelicFrames_eq, adelicFrames_eq]
  exact Prod.ext (cols_pullback_map_reindex _ D e _ _) (cols_pullback_map_reindex _ D e _ _)

/-- **Reindexing the frames keeps a splitting base-adapted.** -/
theorem IsBaseAdapted.reindex {p' : Type*} [Fintype p'] [DecidableEq p']
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D) (e : p ≃ p') :
    IsBaseAdapted V V₀ (D.reindex e) := by
  rw [isBaseAdapted_iff, adelicFrames_reindex]
  exact (isBaseAdapted_iff.mp hD).submatrix (Equiv.refl n)
    (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀)).injective

/-! ### Reindexing the ambient space -/

/-- The adelic frames of `D.reindexAmbient e`, a splitting of `V.reindex e`, are those of `D` with
their rows reindexed along `e`. -/
theorem adelicFrames_reindexAmbient {n' : Type*} [Fintype n'] [DecidableEq n']
    (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) (e : n ≃ n') :
    adelicFrames (V.reindex e) V₀
        ((D.reindexAmbient e).copy (by rw [FramedHermitianSpace.gram_reindex]) rfl) =
      ((adelicFrames V V₀ D).1.submatrix e.symm id,
        (adelicFrames V V₀ D).2.submatrix e.symm id) := by
  set D' := (D.reindexAmbient e).copy (A' := (V.reindex e).gram) (by
    rw [FramedHermitianSpace.gram_reindex]) rfl
  have hl : D'.l = D.l.submatrix e.symm id := (copy_l _ _ _).trans (reindexAmbient_l _ _)
  have hk : D'.k = D.k.submatrix e.symm id := (copy_k _ _ _).trans (reindexAmbient_k _ _)
  have hι : D'.ι = D.ι.submatrix e.symm id := (copy_ι _ _ _).trans (reindexAmbient_ι _ _)
  refine Prod.ext ?_ ?_ <;>
  · simp only [adelicFrames_fst, adelicFrames_snd, FramedHermitianSpace.frame_reindex, hl, hk, hι,
      ← map_inv, Equiv.coe_reindexGL, ← submatrix_map, submatrix_mul_equiv]
    ext i ((j | j) | j) <;> simp [Matrix.mul_apply]

/-- **Reindexing the ambient space keeps a splitting base-adapted**: if `D` is a base-adapted
splitting of `V` over `V₀`, then `D.reindexAmbient e` is a base-adapted splitting of
`V.reindex e` over `V₀`. -/
theorem IsBaseAdapted.reindexAmbient {n' : Type*} [Fintype n'] [DecidableEq n']
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D) (e : n ≃ n') :
    IsBaseAdapted (V.reindex e) V₀
      ((D.reindexAmbient e).copy (by rw [FramedHermitianSpace.gram_reindex]) rfl) := by
  rw [isBaseAdapted_iff, adelicFrames_reindexAmbient]
  exact (isBaseAdapted_iff.mp hD).submatrix e.symm Function.injective_id

/-! ### Composition -/

/-- The adelic frames of `D₁.comp D₂` are, up to column order, the product of the adelic frames of
`D₁` with the block sum of `1` and the adelic frames of `D₂`. -/
theorem adelicFrames_comp (V : FramedHermitianSpace E s) (V₁ : FramedHermitianSpace E s₁)
    (V₀ : FramedHermitianSpace E s₀) (D₁ : IsotropicSplitting V.gram V₁.gram p)
    (D₂ : IsotropicSplitting V₁.gram V₀.gram q) :
    adelicFrames V V₀ (D₁.comp D₂) =
      (((adelicFrames V V₁ D₁).1 * fromBlocks 1 0 0 (adelicFrames V₁ V₀ D₂).1).submatrix id
          (compColsEquiv p q n₀),
        ((adelicFrames V V₁ D₁).2 * fromBlocks 1 0 0 (adelicFrames V₁ V₀ D₂).2).submatrix id
          (compColsEquiv p q n₀)) :=
by
  rw [adelicFrames_eq, adelicFrames_eq, adelicFrames_eq]
  exact Prod.ext (cols_pullback_map_comp _ D₁ D₂ _ _ _) (cols_pullback_map_comp _ D₁ D₂ _ _ _)

/-- **The composite of two base-adapted splittings is base-adapted**: if `D₁` is a base-adapted
splitting of `V` over `V₁` along `p` and `D₂` one of `V₁` over `V₀` along `q`, then `D₁.comp D₂` is
a base-adapted splitting of `V` over `V₀` along `p ⊕ q`. Its adelic frames are, up to the order of
the columns, the product of those of `D₁` with the block sum of `1` and those of `D₂`. -/
theorem IsBaseAdapted.comp {V : FramedHermitianSpace E s} {V₁ : FramedHermitianSpace E s₁}
    {V₀ : FramedHermitianSpace E s₀} {D₁ : IsotropicSplitting V.gram V₁.gram p}
    {D₂ : IsotropicSplitting V₁.gram V₀.gram q} (h₁ : IsBaseAdapted V V₁ D₁)
    (h₂ : IsBaseAdapted V₁ V₀ D₂) :
    IsBaseAdapted V V₀ (D₁.comp D₂) := by
  rw [isBaseAdapted_iff, adelicFrames_comp]
  exact ((isBaseAdapted_iff.mp h₁).mul
    ((IsOrthoIntegral.one (n := p ⊕ p)).fromBlocks (isBaseAdapted_iff.mp h₂))).submatrix
      (Equiv.refl n)
      (compColsEquiv p q n₀).injective

/-! ### The hyperbolic splitting and the splitting that removes the planes -/

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

section RemoveHyperbolic

variable (V : FramedHermitianSpace E s₀) (r : Type*) [Fintype r] [DecidableEq r]

/-- The splitting of the orthogonal sum `H_r ⊕ V` of the hyperbolic space `H_r` and `V` over `V`
that removes the hyperbolic planes (`TauCeti.IsotropicSplitting.removePlanes`), with `l` the first
and `k` the second copy of `r`. -/
def removeHyperbolic :
    IsotropicSplitting ((FramedHermitianSpace.hyperbolic r hc hε).sum V).gram V.gram r :=
  (removePlanes r V.isHermitian_gram V.isUnit_gram).copy
    (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic]) rfl

/-- The frame `k` of the splitting that removes the planes is the second copy of `r`. -/
@[simp] theorem removeHyperbolic_k :
    (removeHyperbolic hc hε V r).k = fromRows (fromRows 0 1) 0 := by
  rw [removeHyperbolic, copy_k, removePlanes_k]

/-- The frame `l` of the splitting that removes the planes is the first copy of `r`. -/
@[simp] theorem removeHyperbolic_l :
    (removeHyperbolic hc hε V r).l = fromRows (fromRows 1 0) 0 := by
  rw [removeHyperbolic, copy_l, removePlanes_l]

/-- The core embedding of the splitting that removes the planes is the inclusion of `V`. -/
@[simp] theorem removeHyperbolic_ι : (removeHyperbolic hc hε V r).ι = fromRows 0 1 := by
  rw [removeHyperbolic, copy_ι, removePlanes_ι]

end RemoveHyperbolic

/-- The adelic frames of the hyperbolic splitting are the inverse frame of `H_p`, padded by the
empty core. -/
theorem adelicFrames_hyperbolic (p : Type*) [Fintype p] [DecidableEq p] [IsEmpty n₀]
    (V₀ : FramedHermitianSpace E s₀) :
    adelicFrames (FramedHermitianSpace.hyperbolic p hc hε) V₀
        ((IsotropicSplitting.hyperbolic p V₀.gram).copy
          (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) =
      ((↑(FramedHermitianSpace.hyperbolic p hc hε).frame.1⁻¹ :
          Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀),
        (↑(FramedHermitianSpace.hyperbolic p hc hε).frame.2⁻¹ :
          Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀)) := by
  rw [adelicFrames_eq]
  exact Prod.ext (cols_pullback_map_hyperbolic _ _ _ _ _) (cols_pullback_map_hyperbolic _ _ _ _ _)

/-- The adelic frames of the splitting that removes `q` hyperbolic planes from `H_q ⊕ V` are the
block sum of the inverse frame of `H_q` and `1`. -/
theorem adelicFrames_removeHyperbolic (q : Type*) [Fintype q] [DecidableEq q]
    (V : FramedHermitianSpace E s₀) :
    adelicFrames ((FramedHermitianSpace.hyperbolic q hc hε).sum V) V
        (removeHyperbolic hc hε V q) =
      (fromBlocks (↑(FramedHermitianSpace.hyperbolic q hc hε).frame.1⁻¹ :
          Matrix (q ⊕ q) (q ⊕ q) (InfiniteAdeleRing E)) 0 0 1,
        fromBlocks (↑(FramedHermitianSpace.hyperbolic q hc hε).frame.2⁻¹ :
          Matrix (q ⊕ q) (q ⊕ q) 𝔸ᶠ[E]) 0 0 1) := by
  rw [adelicFrames_eq]
  refine Prod.ext ?_ ?_
  · exact cols_pullback_map_removePlanes _ (FramedHermitianSpace.hyperbolic q hc hε).frame.1
      (congrArg Prod.fst (FramedHermitianSpace.frame_sum _ _)) _ _ _ _ _
  · exact cols_pullback_map_removePlanes _ (FramedHermitianSpace.hyperbolic q hc hε).frame.2
      (congrArg Prod.snd (FramedHermitianSpace.frame_sum _ _)) _ _ _ _ _

/-- The adelic frames of `D.splitOff` over `H_q ⊕ V₀` are obtained from those of `D` by permuting
the columns and right-multiplying by the block sum of `1`, the frame of `H_q`, and `1`. -/
theorem adelicFrames_splitOff (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)) :
    adelicFrames V ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀)
        (D.splitOff.copy rfl
          (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic])) =
      ((adelicFrames V V₀ D).1.submatrix id (compColsEquiv p q n₀).symm *
          fromBlocks 1 0 0
            (fromBlocks ((FramedHermitianSpace.hyperbolic q hc hε).frame.1 :
              Matrix (q ⊕ q) (q ⊕ q) (InfiniteAdeleRing E)) 0 0 1),
        (adelicFrames V V₀ D).2.submatrix id (compColsEquiv p q n₀).symm *
          fromBlocks 1 0 0
            (fromBlocks ((FramedHermitianSpace.hyperbolic q hc hε).frame.2 :
              Matrix (q ⊕ q) (q ⊕ q) 𝔸ᶠ[E]) 0 0 1)) := by
  rw [adelicFrames_eq, adelicFrames_eq]
  refine Prod.ext ?_ ?_
  · exact cols_pullback_map_splitOff _ (FramedHermitianSpace.hyperbolic q hc hε).frame.1
      (congrArg Prod.fst (FramedHermitianSpace.frame_sum _ _)) D _ _ _ _
  · exact cols_pullback_map_splitOff _ (FramedHermitianSpace.hyperbolic q hc hε).frame.2
      (congrArg Prod.snd (FramedHermitianSpace.frame_sum _ _)) D _ _ _ _

/-- **Framed factorization through plane removal**: composing the transported splitting from
`IsBaseAdapted.splitOff` with the splitting `removeHyperbolic` from `isBaseAdapted_removeHyperbolic`
recovers `D`. -/
theorem splitOff_copy_comp_removeHyperbolic
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    (D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)) :
    (D.splitOff.copy (A₀' := ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀).gram) rfl
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic])).comp
      (removeHyperbolic hc hε V₀ q) =
      D := by
  have h := D.splitOff_comp_removePlanes
  ext1
  · simpa only [comp_k, copy_k, copy_ι, removeHyperbolic] using congrArg IsotropicSplitting.k h
  · simpa only [comp_l, copy_l, copy_ι, removeHyperbolic] using congrArg IsotropicSplitting.l h
  · simpa only [comp_ι, copy_ι, removeHyperbolic] using congrArg IsotropicSplitting.ι h

/-! ### Levi elements on the adelic frames -/

section Levi

variable {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- The archimedean component of the adelic Levi element `m(a, g₀)` acts on the archimedean
adelic frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` by `diag((a_∞⁻¹)*, a_∞, g₀_∞)`. -/
theorem adelicLevi_fst_mul_adelicFrames_fst
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    ((D.adelicLevi x).val.1 : Matrix n n (InfiniteAdeleRing E)) * (adelicFrames V V₀ D).1 =
      (adelicFrames V V₀ D).1 * fromBlocks (fromBlocks (↑x.1.1⁻¹ : Matrix p p _)ᴴ 0 0
        (x.1.1 : Matrix p p _)) 0 0
        ((x.2.val.1 : GL n₀ (InfiniteAdeleRing E)) : Matrix n₀ n₀ _) := by
  simp only [adelicFrames_fst_eq_fromCols_infiniteSplitting, adelicLevi_fst, mul_fromCols,
    levi_mul_l, levi_mul_k, levi_mul_ι, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
    zero_add, adelicUnitaryGroup.coe_infinitePart, Matrix.coe_units_inv]

/-- The finite component of the adelic Levi element `m(a, g₀)` acts on the finite adelic frames
`(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` by `diag((a_f⁻¹)*, a_f, g₀_f)`. -/
theorem adelicLevi_snd_mul_adelicFrames_snd
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    ((D.adelicLevi x).val.2 : Matrix n n 𝔸ᶠ[E]) * (adelicFrames V V₀ D).2 =
      (adelicFrames V V₀ D).2 * fromBlocks (fromBlocks (↑x.1.2⁻¹ : Matrix p p _)ᴴ 0 0
        (x.1.2 : Matrix p p _)) 0 0 ((x.2.val.2 : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ _) := by
  simp only [adelicFrames_snd_eq_fromCols_finiteSplitting, adelicLevi_snd, mul_fromCols,
    levi_mul_l, levi_mul_k, levi_mul_ι, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
    zero_add, adelicUnitaryGroup.coe_finitePart, MulEquiv.subgroupCongr_apply,
    Matrix.coe_units_inv]

end Levi

section HyperbolicLevi

variable {m₀ : Type*} [Fintype m₀] [DecidableEq m₀] [IsEmpty m₀] {t₀ : m₀ → ℤˣ}
  (U₀ : FramedHermitianSpace E t₀)

/-- For the hyperbolic splitting of `H_p` over an empty core, the archimedean frame `x_H` of `H_p`
intertwines the Levi element `m(a, 1)` with `diag((a⁻¹)*, a)`: `x_H m(a, 1) = diag((a⁻¹)*, a) x_H`.
-/
theorem frame_fst_hyperbolic_mul_adelicLevi_fst
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ((FramedHermitianSpace.hyperbolic p hc hε).frame.1 :
        Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) *
      ((((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)).val.1 :
        Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      fromBlocks (↑a.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ 0 0
        (a.1 : Matrix p p (InfiniteAdeleRing E)) *
        ((FramedHermitianSpace.hyperbolic p hc hε).frame.1 :
          Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) := by
  have h := adelicLevi_fst_mul_adelicFrames_fst
    ((IsotropicSplitting.hyperbolic p U₀.gram).copy
      (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) (a, 1)
  rw [adelicFrames_hyperbolic] at h
  exact mul_eq_of_mul_submatrix_sumEmpty h

/-- For the hyperbolic splitting of `H_p` over an empty core, the finite frame `x_H` of `H_p`
intertwines the Levi element `m(a, 1)` with `diag((a⁻¹)*, a)`: `x_H m(a, 1) = diag((a⁻¹)*, a) x_H`.
-/
theorem frame_snd_hyperbolic_mul_adelicLevi_snd
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ((FramedHermitianSpace.hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) *
      ((((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)).val.2 :
        Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      fromBlocks (↑a.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ 0 0 (a.2 : Matrix p p 𝔸ᶠ[E]) *
        ((FramedHermitianSpace.hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) := by
  have h := adelicLevi_snd_mul_adelicFrames_snd
    ((IsotropicSplitting.hyperbolic p U₀.gram).copy
      (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) (a, 1)
  rw [adelicFrames_hyperbolic] at h
  exact mul_eq_of_mul_submatrix_sumEmpty h

end HyperbolicLevi

variable (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
include hcO hεO

/-- **The hyperbolic splitting is base-adapted**: the splitting of the hyperbolic space `H_p` over a
space of rank zero, with `l` the first and `k` the second copy of `p`, for integral `c` and `ε`. -/
theorem isBaseAdapted_hyperbolic (p : Type*) [Fintype p] [DecidableEq p] [IsEmpty n₀]
    (V₀ : FramedHermitianSpace E s₀) :
    IsBaseAdapted (FramedHermitianSpace.hyperbolic p hc hε) V₀
      ((IsotropicSplitting.hyperbolic p V₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) := by
  rw [isBaseAdapted_iff, adelicFrames_hyperbolic]
  exact (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO hεO).submatrix
    (Equiv.refl _) (Equiv.sumEmpty (p ⊕ p) n₀).injective

/-- **The splitting that removes the planes is base-adapted**: the splitting of `H_q ⊕ V` over `V`
along `q`, with `l` the first and `k` the second copy of `q` in `H_q`, for integral `c` and `ε`. -/
theorem isBaseAdapted_removeHyperbolic (q : Type*) [Fintype q] [DecidableEq q]
    (V : FramedHermitianSpace E s₀) :
    IsBaseAdapted ((FramedHermitianSpace.hyperbolic q hc hε).sum V) V
      (removeHyperbolic hc hε V q) := by
  rw [isBaseAdapted_iff, adelicFrames_removeHyperbolic]
  exact (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic q hc hε hcO hεO).fromBlocks
    (IsOrthoIntegral.one (n := n₀))

include hc hε in
/-- **Base-adapted splittings exist**: if the signs `t` on `r` are, along a bijection
`e : (p ⊕ p) ⊕ n₀ ≃ r`, those of `|p|` hyperbolic planes followed by the signs of `V₀`, then
there are a space `V` with signs `t` and a base-adapted splitting of `V` over `V₀` along `p`. Here
`c` and `ε` are integral finite adeles with `conj c · c = −1` and `ε + conj ε = 1`, and they give
the frame of `H_p`: the space is `H_p ⊕ V₀` renumbered along `e`, and the splitting is the one that
removes the planes. -/
theorem exists_isBaseAdapted (V₀ : FramedHermitianSpace E s₀) {r : Type*} [Fintype r]
    [DecidableEq r] {t : r → ℤˣ} (e : (p ⊕ p) ⊕ n₀ ≃ r)
    (he : t ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀) :
    ∃ (V : FramedHermitianSpace E t) (D : IsotropicSplitting V.gram V₀.gram p),
      IsBaseAdapted V V₀ D := by
  obtain rfl : Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ ∘ e.symm = t := by
    rw [← he, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact ⟨_, _, (isBaseAdapted_removeHyperbolic hc hε hcO hεO p V₀).reindexAmbient e⟩

/-- **Splitting off hyperbolic planes keeps a splitting base-adapted**: if `D` is a base-adapted
splitting of `V` over `V₀` along `p ⊕ q`, then `D.splitOff` (transported to the Gram matrix of
`H_q ⊕ V₀`) is a base-adapted splitting of `V` over `H_q ⊕ V₀` along `p`, for integral `c` and `ε`.
Composing this transported splitting with the transported plane-removal splitting recovers `D`
(`TauCeti.IsotropicSplitting.splitOff_copy_comp_removeHyperbolic`, following
`TauCeti.IsotropicSplitting.splitOff_comp_removePlanes`). -/
theorem IsBaseAdapted.splitOff {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)} (hD : IsBaseAdapted V V₀ D) :
    IsBaseAdapted V ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀)
      (D.splitOff.copy rfl
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic])) := by
  rw [isBaseAdapted_iff, adelicFrames_splitOff hc hε]
  have h := ((isBaseAdapted_iff.mp hD).submatrix (Equiv.refl n)
    (compColsEquiv p q n₀).symm.injective).mul
    ((IsOrthoIntegral.one (n := p ⊕ p)).fromBlocks
      ((FramedHermitianSpace.isOrthoIntegral_frame_hyperbolic q hc hε hcO hεO).fromBlocks
        (IsOrthoIntegral.one (n := n₀))))
  simpa only [Equiv.coe_refl] using h

include hc hε in
/-- **Base-adapted splittings exist for given sign counts**: if each sign occurs in
`t : r → ℤˣ` exactly `card p` more times than in the signs `s₀` of `V₀`, then there are a
hermitian space `V` with an adelic frame of signs `t` and a base-adapted splitting of `V` over
`V₀` along `p`, for integral finite adeles `c` with `conj c · c = −1` and `ε` with
`ε + conj ε = 1`. -/
theorem exists_isBaseAdapted_of_card_eq (V₀ : FramedHermitianSpace E s₀) {r : Type*}
    [Fintype r] [DecidableEq r] {t : r → ℤˣ}
    (ht : ∀ σ : ℤˣ, Nat.card {i // t i = σ} = Nat.card p + Nat.card {i // s₀ i = σ}) :
    ∃ (V : FramedHermitianSpace E t) (D : IsotropicSplitting V.gram V₀.gram p),
      IsBaseAdapted V V₀ D := by
  -- The signs of `H_p ⊕ V₀` occur as often as those of `t`, so they are `t` up to a bijection.
  let u : (p ⊕ p) ⊕ n₀ → ℤˣ := Sum.elim (Sum.elim 1 (-1)) s₀
  have hu (σ : ℤˣ) : Nat.card {a // u a = σ} = Nat.card {i // t i = σ} := by
    rw [ht, Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum,
      Nat.card_sum]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [u]
  obtain ⟨e, he⟩ := Function.exists_equiv_of_occCount_eq (u := u) (v := t) fun σ ↦ by
    simpa only [Function.occCount_def] using hu σ
  exact exists_isBaseAdapted hc hε hcO hεO V₀ e he

end TauCeti.IsotropicSplitting
