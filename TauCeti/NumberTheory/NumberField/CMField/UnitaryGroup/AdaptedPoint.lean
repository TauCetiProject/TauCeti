/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.FrameScaling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
import TauCeti.Algebra.Lie.Orthogonal.Basic
import TauCeti.Analysis.Matrix.Hermitian.Signature.Sign
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.Block.Submatrix

/-!
# Adapted points of an isotropic splitting

Let `E` be a CM field, `V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames of
signs `s` and `s₀`, and `D = (k, l, ι)` an isotropic splitting of `J` over `J₀` along `p`, with
adelic frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` (`TauCeti.IsotropicSplitting.adelicFrames`). For `g` in
the adelic unitary group `G(s)` and `t = (t_∞, t_f)` in `GL_p(𝔸)`, the frames **seen from `g` and
scaled by `t`** are `g⁻¹ (x⁻¹ l (t⁻¹)*, x⁻¹ k t, x⁻¹ ι x₀)`
(`TauCeti.IsotropicSplitting.adelicFramesAt`, with the scaling matrix
`TauCeti.IsotropicSplitting.frameScaling`): this is how the Levi element `m(t, 1)` moves the
frames. The point `g` is **adapted** to `t` (`TauCeti.IsotropicSplitting.IsAdapted`) if these
frames are orthonormal at the infinite places and integral at the finite places
(`TauCeti.IsOrthoIntegral`); at `g = 1`, `t = 1` this is base-adaptedness
(`TauCeti.IsotropicSplitting.isAdapted_one_one_iff`).

## Main results

* `TauCeti.IsotropicSplitting.adelicFramesAt_mul_left`,
  `TauCeti.IsotropicSplitting.adelicFramesAt_mul_right`: seen from `g h`, the frames are those seen
  from `g` moved by `h⁻¹`; scaled by `t u`, they are those scaled by `t` and then by
  `diag((u⁻¹)*, u, 1)`.
* `TauCeti.IsotropicSplitting.IsAdapted.mul_of_mem_maxCompact`: adapted points stay adapted under
  right multiplication by the standard compact subgroup `K_max`, since the elements of `K_max` are
  orthonormal and integral (`TauCeti.adelicUnitaryGroup.mem_maxCompact_iff_isOrthoIntegral`).
* `TauCeti.IsotropicSplitting.conjTranspose_mul_mul_adelicFramesAt_fst`,
  `TauCeti.IsotropicSplitting.conjTranspose_mul_adelicFramesAt_snd`: the frames seen from any `g`
  and scaled by any `t` have the Gram matrix `diag((0 1; 1 0), diag(s₀))` at the infinite places
  and `diag((0 1; 1 0), 1)` at the finite places.
* `TauCeti.IsotropicSplitting.IsAdapted.diagonal_mul_adelicFramesAt_fst`: at an adapted point the
  frames `F` at the infinite places satisfy `diag(s) F = F diag((0 1; 1 0), diag(s₀))`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.diagonal_mul_infiniteSplitting_k`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.infiniteSplitting_lCoord_mul_diagonal`: for a
  base-adapted splitting `diag(s) k = l` and `lCoord diag(s) = kCoord`.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.conjTranspose_fromCols_infiniteSplitting_mul_self`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.fromCols_infiniteSplitting_mul_conjTranspose_self`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.diagonal_mul_fromCols_infiniteSplitting`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.conjTranspose_fromCols_infiniteSplitting`: for a
  base-adapted splitting the matrix `F` of the frames `(l, k, ι)` at the infinite places is
  unitary, satisfies `diag(s) F = F diag((0 1; 1 0), diag(s₀))`, and `Fᴴ` is the matrix of the
  coordinates.
* `TauCeti.IsotropicSplitting.exists_isAdapted`: **adapted points exist.** For every `t ∈ GL_p(𝔸)`
  there are `γ ∈ G(s)` adapted to `t` and a bijection `e : (p ⊕ p) ⊕ n₀ ≃ n` carrying the signs
  `s` to the signs of `H_p ⊕ V₀`, under which the matrix of `γ` is the frames scaled by `t`
  followed by the frame of the hyperbolic space `H_p`
  (`TauCeti.FramedHermitianSpace.hyperbolic`).

The frame of `H_p` depends on integral finite adeles `c` with `conj c · c = −1` and `ε` with
`ε + conj ε = 1`, as in `TauCeti.IsotropicSplitting.isBaseAdapted_hyperbolic`.

## Attribution

Ported from `New.Space.Splitting.frameAt`, `New.Space.Splitting.gram_frameAt`,
`New.Space.Splitting.IsAdapted` and `New.Space.Splitting.exists_isAdapted_and_frame_eq` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0; descended from https://github.com/lsernau/grh-lean), where the adele
ring is a single ring; here the archimedean and finite components are treated separately.
`TauCeti.IsotropicSplitting.IsAdapted.adelicFramesAt_fst_mul_conjTranspose_self` and
`TauCeti.IsotropicSplitting.IsAdapted.diagonal_mul_adelicFramesAt_fst` are ported from
`New.frameAt_real_mul_conjTranspose` and `New.signMatrix_mul_frameAt_real` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the same repository and commit, where the point is
`1`.
`TauCeti.IsotropicSplitting.IsAdapted.mul_of_mem_maxCompact` is ported from
`New.Space.Splitting.IsAdapted.mul_of_mem_maxCompact` in
`src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), with the same separation of components.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField LieAlgebra.Orthogonal
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

/-! ### Adapted points -/

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀}

/-- The adelic frames of a splitting `D` **seen from `g ∈ G(s)` and scaled by `t ∈ GL_p(𝔸)`**:
`g⁻¹ (x⁻¹ l (t⁻¹)*, x⁻¹ k t, x⁻¹ ι x₀)`, by archimedean and finite components. -/
def adelicFramesAt (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E] :=
  ((↑(g⁻¹ : adelicUnitaryGroup E s).val.1 : Matrix n n (InfiniteAdeleRing E)) *
      (adelicFrames V V₀ D).1 * frameScaling n₀ t.1,
    (↑(g⁻¹ : adelicUnitaryGroup E s).val.2 : Matrix n n 𝔸ᶠ[E]) *
      (adelicFrames V V₀ D).2 * frameScaling n₀ t.2)

/-- A point `g ∈ G(s)` is **adapted** to `t ∈ GL_p(𝔸)` if the frames of `D` seen from `g` and scaled
by `t`, `g⁻¹ (x⁻¹ l (t⁻¹)*, x⁻¹ k t, x⁻¹ ι x₀)`, are orthonormal at the infinite places and integral
at the finite places. -/
def IsAdapted (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) : Prop :=
  IsOrthoIntegral (D.adelicFramesAt g t)

/-- The archimedean component of the frames of `D` seen from `g` and scaled by `t` is
`g_∞⁻¹ (x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀) diag((t_∞⁻¹)*, t_∞, 1)`. -/
@[simp]
theorem adelicFramesAt_fst (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).1 =
      (↑(g⁻¹ : adelicUnitaryGroup E s).val.1 : Matrix n n (InfiniteAdeleRing E)) *
        (adelicFrames V V₀ D).1 * frameScaling n₀ t.1 :=
  (rfl)

/-- The finite component of the frames of `D` seen from `g` and scaled by `t` is
`g_f⁻¹ (x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀) diag((t_f⁻¹)*, t_f, 1)`. -/
@[simp]
theorem adelicFramesAt_snd (D : IsotropicSplitting V.gram V₀.gram p) (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).2 =
      (↑(g⁻¹ : adelicUnitaryGroup E s).val.2 : Matrix n n 𝔸ᶠ[E]) *
        (adelicFrames V V₀ D).2 * frameScaling n₀ t.2 :=
  (rfl)

/-- A point `g` is adapted to `t` if and only if the frames of `D` seen from `g` and scaled by `t`
are orthonormal at the infinite places and integral at the finite places
(`TauCeti.IsOrthoIntegral`). -/
theorem isAdapted_iff {D : IsotropicSplitting V.gram V₀.gram p} {g : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} :
    D.IsAdapted g t ↔ IsOrthoIntegral (D.adelicFramesAt g t) :=
  Iff.rfl

variable (D : IsotropicSplitting V.gram V₀.gram p)

/-- At `g = 1` and `t = 1`, the frames of `D` seen from `g` and scaled by `t` are its adelic
frames. -/
@[simp]
theorem adelicFramesAt_one_one : D.adelicFramesAt 1 1 = adelicFrames V V₀ D :=
  Prod.ext (by simp [-adelicFrames_fst]) (by simp [-adelicFrames_snd])

/-- Seen from `g h`, the frames of `D` scaled by `t` are those seen from `g`, moved by `h⁻¹`. -/
theorem adelicFramesAt_mul_left (g h : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    D.adelicFramesAt (g * h) t =
      ((↑(h⁻¹ : adelicUnitaryGroup E s).val.1 : Matrix n n (InfiniteAdeleRing E)) *
          (D.adelicFramesAt g t).1,
        (↑(h⁻¹ : adelicUnitaryGroup E s).val.2 : Matrix n n 𝔸ᶠ[E]) *
          (D.adelicFramesAt g t).2) :=
  Prod.ext (by simp [-adelicFrames_fst, Matrix.mul_assoc])
    (by simp [-adelicFrames_snd, Matrix.mul_assoc])

/-- Scaling the frames of `D` seen from `g` by `t u` is scaling them by `t` and then by `u`. -/
theorem adelicFramesAt_mul_right (g : adelicUnitaryGroup E s)
    (t u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    D.adelicFramesAt g (t * u) =
      ((D.adelicFramesAt g t).1 * frameScaling n₀ u.1,
        (D.adelicFramesAt g t).2 * frameScaling n₀ u.2) :=
  Prod.ext (by simp [-adelicFrames_fst, frameScaling_mul, Matrix.mul_assoc])
    (by simp [-adelicFrames_snd, frameScaling_mul, Matrix.mul_assoc])

/-- The point `1` is adapted to `1` exactly when the splitting is base-adapted. -/
@[simp]
theorem isAdapted_one_one_iff : D.IsAdapted 1 1 ↔ IsBaseAdapted V V₀ D := by
  rw [isAdapted_iff, adelicFramesAt_one_one, isBaseAdapted_iff]

variable {D} in
/-- A point adapted to `D` and `t` stays adapted to `D` and `t` after right multiplication by an
element of the standard compact subgroup `K_max`. -/
theorem IsAdapted.mul_of_mem_maxCompact {g κ : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hg : D.IsAdapted g t)
    (hκ : κ ∈ adelicUnitaryGroup.maxCompact E s) : D.IsAdapted (g * κ) t := by
  rw [isAdapted_iff, adelicFramesAt_mul_left]
  exact (adelicUnitaryGroup.mem_maxCompact_iff_isOrthoIntegral.mp (inv_mem hκ)).mul
    (isAdapted_iff.mp hg)

/-- At the infinite places, the frames of `D` seen from any `g` and scaled by any `t` have the Gram
matrix `diag((0 1; 1 0), diag(s₀))` for the form `diag(s)`. -/
theorem conjTranspose_mul_mul_adelicFramesAt_fst (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (D.adelicFramesAt g t).1 =
      fromBlocks (JD p _) 0 0 (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) := by
  rw [adelicFramesAt_fst, adelicFrames_fst_eq_fromCols_infiniteSplitting]
  refine D.infiniteSplitting.conjTranspose_mul_mul_frameScaling ?_ t.1
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroupOf_iff.1 (g⁻¹).property.1

section Signs

variable {D} {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}

/-- At an adapted point the rows of the frames at the infinite places are orthonormal. -/
theorem IsAdapted.adelicFramesAt_fst_mul_conjTranspose_self (hg : D.IsAdapted g t) :
    (D.adelicFramesAt g t).1 * (D.adelicFramesAt g t).1ᴴ = 1 := by
  have h_card : Fintype.card ((p ⊕ p) ⊕ n₀) = Fintype.card n := by
    rw [D.card_eq, Fintype.card_sum, Fintype.card_sum]
    ring
  exact (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h_card)).1
    (isAdapted_iff.1 hg).conjTranspose_mul_self

/-- Let `g` be adapted to `t`. At the infinite places the matrix of the signs of `V` exchanges the
blocks `F_l` and `F_k` of the frames `F` seen from `g` and scaled by `t`, and acts on the core block
through the signs of `V₀`: `diag(s) F = F diag((0 1; 1 0), diag(s₀))`. -/
theorem IsAdapted.diagonal_mul_adelicFramesAt_fst (hg : D.IsAdapted g t) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * (D.adelicFramesAt g t).1 =
      (D.adelicFramesAt g t).1 * fromBlocks (JD p _) 0 0
        (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) := by
  rw [← D.conjTranspose_mul_mul_adelicFramesAt_fst g t, Matrix.mul_assoc _ᴴ, ← Matrix.mul_assoc,
    hg.adelicFramesAt_fst_mul_conjTranspose_self, Matrix.one_mul]

/-- At an adapted point the matrix of the signs sends the block `F_l` of the frames at the infinite
places to `F_k`. -/
theorem IsAdapted.diagonal_mul_adelicFramesAt_fst_submatrix_inl_inl (hg : D.IsAdapted g t) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl) =
      (D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr) := by
  have h := hg.diagonal_mul_adelicFramesAt_fst
  rw [mul_fromBlocks_JD] at h
  generalize (D.adelicFramesAt g t).1 = M at h ⊢
  ext i j
  simpa using congrFun₂ h i (.inl (.inl j))

/-- At an adapted point the matrix of the signs sends the block `F_k` of the frames at the infinite
places to `F_l`. -/
theorem IsAdapted.diagonal_mul_adelicFramesAt_fst_submatrix_inl_inr (hg : D.IsAdapted g t) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inr) =
      (D.adelicFramesAt g t).1.submatrix id (Sum.inl ∘ Sum.inl) := by
  have h := hg.diagonal_mul_adelicFramesAt_fst
  rw [mul_fromBlocks_JD] at h
  generalize (D.adelicFramesAt g t).1 = M at h ⊢
  ext i j
  simpa using congrFun₂ h i (.inl (.inr j))

/-- At an adapted point the matrix of the signs acts on the core block `F_ι` of the frames at the
infinite places through the signs of `V₀`: `diag(s) F_ι = F_ι diag(s₀)`. -/
theorem IsAdapted.diagonal_mul_adelicFramesAt_fst_submatrix_inr (hg : D.IsAdapted g t) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (D.adelicFramesAt g t).1.submatrix id Sum.inr =
      (D.adelicFramesAt g t).1.submatrix id Sum.inr *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) := by
  have h := hg.diagonal_mul_adelicFramesAt_fst
  rw [mul_fromBlocks_JD] at h
  generalize (D.adelicFramesAt g t).1 = M at h ⊢
  ext i j
  simpa using congrFun₂ h i (.inr j)

/-- For a base-adapted splitting, the matrix of the signs exchanges the frames `l` and `k` at the
infinite places: `diag(s) k = l`. -/
theorem IsBaseAdapted.diagonal_mul_infiniteSplitting_k (hD : IsBaseAdapted V V₀ D) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * D.infiniteSplitting.k =
      D.infiniteSplitting.l := by
  have h := (D.isAdapted_one_one_iff.2 hD).diagonal_mul_adelicFramesAt_fst_submatrix_inl_inr
  rw [adelicFramesAt_one_one, adelicFrames_fst_eq_fromCols_infiniteSplitting] at h
  ext i j
  simpa only [diagonal_mul, submatrix_apply, Function.comp_apply, id, fromCols_apply_inl,
    fromCols_apply_inr] using congrFun₂ h i j

/-- For a base-adapted splitting, the matrix of the signs exchanges the coordinates along `l` and
`k` at the infinite places: `lCoord diag(s) = kCoord`. -/
theorem IsBaseAdapted.infiniteSplitting_lCoord_mul_diagonal (hD : IsBaseAdapted V V₀ D) :
    D.infiniteSplitting.lCoord * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) =
      D.infiniteSplitting.kCoord := by
  rw [kCoord_def, ← hD.diagonal_mul_infiniteSplitting_k, conjTranspose_mul,
    D.infiniteSplitting.isHermitian.eq, lCoord_def]

/-- The frames `(l, k, ι)` of a base-adapted splitting at the infinite places have orthonormal
columns. -/
theorem IsBaseAdapted.conjTranspose_fromCols_infiniteSplitting_mul_self
    (hD : IsBaseAdapted V V₀ D) :
    (fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι)ᴴ *
      fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k)
        D.infiniteSplitting.ι = 1 := by
  rw [← adelicFrames_fst_eq_fromCols_infiniteSplitting]
  exact (isBaseAdapted_iff.1 hD).conjTranspose_mul_self

/-- The frames `(l, k, ι)` of a base-adapted splitting at the infinite places have orthonormal
rows. -/
theorem IsBaseAdapted.fromCols_infiniteSplitting_mul_conjTranspose_self
    (hD : IsBaseAdapted V V₀ D) :
    fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι *
      (fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k)
        D.infiniteSplitting.ι)ᴴ = 1 := by
  rw [← adelicFrames_fst_eq_fromCols_infiniteSplitting, ← adelicFramesAt_one_one]
  exact (D.isAdapted_one_one_iff.2 hD).adelicFramesAt_fst_mul_conjTranspose_self

/-- For a base-adapted splitting, the matrix of the signs of `V` acts on the frames `F = (l, k, ι)`
at the infinite places by `diag(s) F = F diag((0 1; 1 0), diag(s₀))`. -/
theorem IsBaseAdapted.diagonal_mul_fromCols_infiniteSplitting (hD : IsBaseAdapted V V₀ D) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι =
      fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι *
        fromBlocks (JD p _) 0 0 (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) := by
  rw [← adelicFrames_fst_eq_fromCols_infiniteSplitting, ← adelicFramesAt_one_one]
  exact (D.isAdapted_one_one_iff.2 hD).diagonal_mul_adelicFramesAt_fst

/-- For a base-adapted splitting, the conjugate transpose of the frames `(l, k, ι)` at the infinite
places is the matrix of the coordinates `(lCoord, kCoord, ιCoord)`. -/
theorem IsBaseAdapted.conjTranspose_fromCols_infiniteSplitting (hD : IsBaseAdapted V V₀ D) :
    (fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι)ᴴ =
      fromRows (fromRows D.infiniteSplitting.lCoord D.infiniteSplitting.kCoord)
        D.infiniteSplitting.ιCoord := by
  have h_dual : fromRows (fromRows D.infiniteSplitting.lCoord D.infiniteSplitting.kCoord)
      D.infiniteSplitting.ιCoord *
        fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k)
          D.infiniteSplitting.ι = 1 := by
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul, Matrix.mul_fromCols]
    simp only [lCoord_mul_l, lCoord_mul_k, lCoord_mul_ι, kCoord_mul_l, kCoord_mul_k, kCoord_mul_ι,
      ιCoord_mul_l, ιCoord_mul_k, ιCoord_mul_ι, fromRows_zero, fromCols_zero, fromBlocks_one]
  have h_unit := hD.fromCols_infiniteSplitting_mul_conjTranspose_self
  generalize fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k)
    D.infiniteSplitting.ι = F at h_dual h_unit ⊢
  generalize fromRows (fromRows D.infiniteSplitting.lCoord D.infiniteSplitting.kCoord)
    D.infiniteSplitting.ιCoord = K at h_dual ⊢
  rw [← Matrix.one_mul Fᴴ, ← h_dual, Matrix.mul_assoc, h_unit, Matrix.mul_one]

end Signs

/-- At the finite places, the frames of `D` seen from any `g` and scaled by any `t` have the Gram
matrix `diag((0 1; 1 0), 1)`. -/
theorem conjTranspose_mul_adelicFramesAt_snd (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).2ᴴ * (D.adelicFramesAt g t).2 = fromBlocks (JD p _) 0 0 1 := by
  rw [← Matrix.mul_one (D.adelicFramesAt g t).2ᴴ, adelicFramesAt_snd,
    adelicFrames_snd_eq_fromCols_finiteSplitting]
  refine D.finiteSplitting.conjTranspose_mul_mul_frameScaling ?_ t.2
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroupOf_iff.1 (unitaryGroupOf_one.ge (g⁻¹).property.2)

/-- **Sylvester's law of inertia over the infinite adeles.** If `Mᴴ diag(s) M = diag(σ)` for
sign vectors `s` on `n` and `σ` on `m`, with `|n| = |m|`, then some bijection `e : m ≃ n` has
`s (e j) = σ j` for every `j`. -/
private theorem exists_equiv_of_conjTranspose_mul_diagonal_mul_eq_infiniteAdeleRing
    {m : Type*} [Fintype m] [DecidableEq m] {σ : m → ℤˣ} {M : Matrix n m (InfiniteAdeleRing E)}
    (hcard : Fintype.card n = Fintype.card m)
    (hM : Mᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M =
      diagonal fun j ↦ ((σ j : ℤ) : InfiniteAdeleRing E)) :
    ∃ e : m ≃ n, ∀ j, s (e j) = σ j := by
  -- Evaluate at one infinite place `w`, where the adeles embed into `ℂ`.
  let w : InfinitePlace E := Classical.ofNonempty
  let ψ : InfiniteAdeleRing E →+* ℂ :=
    (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hψ (a : InfiniteAdeleRing E) : ψ (star a) = star (ψ a) :=
    InfiniteAdeleRing.extensionEmbedding_star_apply a w
  refine exists_equiv_of_conjTranspose_mul_diagonal_mul_eq (h := M.map ψ) hcard ?_
  simpa [Matrix.map_mul, conjTranspose_map ψ hψ, diagonal_map] using congrArg (·.map ψ) hM

/-- A pair of matrices whose columns have the Gram matrix `diag(σ)` at the infinite places and `1`
at the finite places, for a sign vector `σ = s ∘ e`, is the matrix of a point of `G(s)` with
columns reordered by `e`. -/
private theorem exists_val_submatrix_eq {m : Type*} [DecidableEq m] (e : m ≃ n)
    {M₁ : Matrix n m (InfiniteAdeleRing E)} {M₂ : Matrix n m 𝔸ᶠ[E]}
    (hM₁ : M₁ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M₁ =
      diagonal fun j ↦ ((s (e j) : ℤ) : InfiniteAdeleRing E))
    (hM₂ : M₂ᴴ * M₂ = 1) :
    ∃ γ : adelicUnitaryGroup E s,
      (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e = M₁ ∧
        (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e = M₂ := by
  have hγ₁ : star (M₁.submatrix id e.symm) *
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M₁.submatrix id e.symm =
        diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E) := by
    rw [star_eq_conjTranspose, conjTranspose_submatrix_id_mul_mul_submatrix_id, hM₁,
      submatrix_diagonal_equiv]
    simp [Function.comp_def]
  have hγ₂ : star (M₂.submatrix id e.symm) * M₂.submatrix id e.symm = 1 := by
    rw [star_eq_conjTranspose, ← Matrix.mul_one (M₂.submatrix id e.symm)ᴴ,
      conjTranspose_submatrix_id_mul_mul_submatrix_id, Matrix.mul_one, hM₂, submatrix_one_equiv]
  refine ⟨adelicUnitaryGroup.ofMatrix _ hγ₁ _ hγ₂, ?_, ?_⟩
  · rw [adelicUnitaryGroup.val_fst_ofMatrix, submatrix_submatrix, Function.comp_id,
      e.symm_comp_self, submatrix_id_id]
  · rw [adelicUnitaryGroup.val_snd_ofMatrix, submatrix_submatrix, Function.comp_id,
      e.symm_comp_self, submatrix_id_id]

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
include hcO hεO

/-- **Adapted points exist.** Let `D` split `V` over `V₀` along `p`. For every `t ∈ GL_p(𝔸)` there
are `γ ∈ G(s)` adapted to `t` and a bijection `e : (p ⊕ p) ⊕ n₀ ≃ n` such that `s ∘ e` is the sign
vector of `H_p ⊕ V₀` (`+1`, `−1` on the two copies of `p`, then `s₀`), and the matrix of `γ` with
columns reordered by `e` is `(x⁻¹ l (t⁻¹)*, x⁻¹ k t, x⁻¹ ι x₀) · diag(x_H, 1)`, with `x_H` the
adelic frame of the hyperbolic space `H_p` of `c` and `ε`. -/
theorem exists_isAdapted (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ∃ γ : adelicUnitaryGroup E s, D.IsAdapted γ t ∧
      ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ ∧
        (D.adelicFramesAt 1 t).1 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.1 0 0
              (1 : Matrix n₀ n₀ (InfiniteAdeleRing E)) =
          (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e ∧
        (D.adelicFramesAt 1 t).2 *
            fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.2 0 0
              (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) =
          (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e := by
  set H := FramedHermitianSpace.hyperbolic (E := E) p hc hε
  set σ : (p ⊕ p) ⊕ n₀ → ℤˣ := Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀
  set m₁ := (D.adelicFramesAt 1 t).1 *
    fromBlocks (H.frame.1 : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 (1 : Matrix n₀ n₀ (InfiniteAdeleRing E))
  set m₂ := (D.adelicFramesAt 1 t).2 *
    fromBlocks (H.frame.2 : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 (1 : Matrix n₀ n₀ 𝔸ᶠ[E])
  -- The columns `m` have the Gram matrix `diag(σ)` at the infinite places and `1` at the finite
  -- places.
  have hH₁ := H.star_mul_gram_mul_fst
  have hH₂ := H.star_mul_gram_mul_snd
  rw [FramedHermitianSpace.gram_hyperbolic, JD_map, star_eq_conjTranspose] at hH₁ hH₂
  have hm₁ : m₁ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * m₁ =
      diagonal fun j ↦ ((σ j : ℤ) : InfiniteAdeleRing E) :=
    (conjTranspose_mul_fromBlocks_mul_mul_fromBlocks
      (D.conjTranspose_mul_mul_adelicFramesAt_fst 1 t) hH₁).trans (by simp [σ, fromBlocks_diagonal])
  have hm₂ : m₂ᴴ * m₂ = 1 := by
    have h := conjTranspose_mul_fromBlocks_mul_mul_fromBlocks (B := 1)
      (F := (D.adelicFramesAt 1 t).2)
      (by rw [Matrix.mul_one]; exact D.conjTranspose_mul_adelicFramesAt_snd 1 t) hH₂
    rw [Matrix.mul_one, fromBlocks_one] at h
    exact h
  -- Sylvester's law of inertia reorders `σ` into `s`, and the columns of `m` reordered by `e` are
  -- the matrix of some `γ ∈ G(s)`.
  obtain ⟨e, he⟩ := exists_equiv_of_conjTranspose_mul_diagonal_mul_eq_infiniteAdeleRing
    (by rw [D.card_eq, Fintype.card_sum, Fintype.card_sum]; ring) hm₁
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_val_submatrix_eq (s := s) e (M₁ := m₁)
    (by simpa only [he] using hm₁) hm₂
  refine ⟨γ, ?_, e, funext he, hγ₁.symm, hγ₂.symm⟩
  -- The frames seen from `γ` are `diag(x_H⁻¹, 1)` with its rows reordered by `e`.
  have h₁ : (D.adelicFramesAt γ t).1 = (1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e *
      fromBlocks (↑H.frame.1⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 1 := by
    rw [adelicFramesAt_fst, InvMemClass.coe_inv, Prod.fst_inv, Matrix.mul_assoc,
      ← inv_mul_eq_submatrix_one_mul_fromBlocks γ.val.1 H.frame.1
        (F := (D.adelicFramesAt 1 t).1) hγ₁]
    simp [-adelicFrames_fst]
  have h₂ : (D.adelicFramesAt γ t).2 = (1 : Matrix n n 𝔸ᶠ[E]).submatrix id e *
      fromBlocks (↑H.frame.2⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 1 := by
    rw [adelicFramesAt_snd, InvMemClass.coe_inv, Prod.snd_inv, Matrix.mul_assoc,
      ← inv_mul_eq_submatrix_one_mul_fromBlocks γ.val.2 H.frame.2
        (F := (D.adelicFramesAt 1 t).2) hγ₂]
    simp [-adelicFrames_snd]
  rw [isAdapted_iff, ← Prod.mk.eta (p := D.adelicFramesAt γ t), h₁, h₂]
  simpa only [Equiv.coe_refl] using
    ((IsOrthoIntegral.one (E := E) (n := n)).submatrix (Equiv.refl n) e.injective).mul
      ((FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO hεO).fromBlocks
        (IsOrthoIntegral.one (n := n₀)))

end TauCeti.IsotropicSplitting
