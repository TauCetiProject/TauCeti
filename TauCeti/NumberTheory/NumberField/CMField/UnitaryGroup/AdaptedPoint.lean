/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
import TauCeti.LinearAlgebra.Matrix.PosDef.SignInertia

/-!
# Adapted points of an isotropic splitting

Let `E` be a CM field, `V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames of
signs `s` and `s₀`, and `D = (k, l, ι)` an isotropic splitting of `J` over `J₀` along `p`, with
adelic frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` (`TauCeti.IsotropicSplitting.adelicFrames`). For `g` in
the adelic unitary group `G(s)` and `t = (t_∞, t_f)` in `GL_p(𝔸)`, the frames **seen from `g` and
scaled by `t`** are `g⁻¹ (x⁻¹ l (t⁻¹)*, x⁻¹ k t, x⁻¹ ι x₀)`
(`TauCeti.IsotropicSplitting.adelicFramesAt`): this is how the Levi element `m(t, 1)` moves the
frames. The point `g` is **adapted** to `t` (`TauCeti.IsotropicSplitting.IsAdapted`) if these
frames are orthonormal at the infinite places and integral at the finite places
(`TauCeti.IsOrthoIntegral`); at `g = 1`, `t = 1` this is base-adaptedness
(`TauCeti.IsotropicSplitting.isAdapted_one_one_iff`).

## Main results

* `TauCeti.IsotropicSplitting.conjTranspose_mul_mul_adelicFramesAt_fst`,
  `TauCeti.IsotropicSplitting.conjTranspose_mul_adelicFramesAt_snd`: the frames seen from any `g`
  and scaled by any `t` have the Gram matrix `diag((0 1; 1 0), diag(s₀))` at the infinite places
  and `diag((0 1; 1 0), 1)` at the finite places.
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
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField LieAlgebra.Orthogonal
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

/-! ### Frames scaled by an invertible matrix -/

section Ring

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n₀] [DecidableEq p]
  {B : Matrix n n R} {B₀ : Matrix n₀ n₀ R}

/-- The Gram matrix of the columns `(l, k, ι)` of a splitting of `B` over `B₀` is
`diag((0 1; 1 0), B₀)`. -/
theorem conjTranspose_fromCols_mul_mul_fromCols (D : IsotropicSplitting B B₀ p) :
    (fromCols (fromCols D.l D.k) D.ι)ᴴ * B * fromCols (fromCols D.l D.k) D.ι =
      fromBlocks (JD p R) 0 0 B₀ := by
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, conjTranspose_l_mul,
    conjTranspose_k_mul, conjTranspose_ι_mul, mul_fromCols, kCoord_mul_l, lCoord_mul_l,
    Matrix.mul_assoc, ιCoord_mul_l, Matrix.mul_zero, kCoord_mul_k, lCoord_mul_k, ιCoord_mul_k,
    fromCols_fromRows_eq_fromBlocks, kCoord_mul_ι, lCoord_mul_ι, fromRows_zero, ιCoord_mul_ι,
    Matrix.mul_one]
  ext ((i | i) | i) ((j | j) | j) <;> simp [JD]

variable (n₀) in
/-- The block-diagonal matrix `diag((t⁻¹)*, t, 1)`, which scales the columns `(l, k, ι)` of a
splitting as the Levi element of `(t, 1)` does. -/
def frameScaling (t : GL p R) : Matrix ((p ⊕ p) ⊕ n₀) ((p ⊕ p) ⊕ n₀) R :=
  fromBlocks (fromBlocks (↑t⁻¹ : Matrix p p R)ᴴ 0 0 (t : Matrix p p R)) 0 0 1

omit [Fintype n₀] in
@[simp]
theorem frameScaling_one : frameScaling n₀ (1 : GL p R) = 1 := by
  simp [frameScaling]

/-- Scaling the columns `(l, k, ι)` by `diag((t⁻¹)*, t, 1)` keeps the Gram matrix
`diag((0 1; 1 0), B₀)`. -/
theorem conjTranspose_frameScaling_mul_mul_frameScaling (t : GL p R) (B₀ : Matrix n₀ n₀ R) :
    (frameScaling n₀ t)ᴴ * fromBlocks (JD p R) 0 0 B₀ * frameScaling n₀ t =
      fromBlocks (JD p R) 0 0 B₀ := by
  have h₁ : (t : Matrix p p R)ᴴ * (t : Matrix p p R)⁻¹ᴴ = 1 := by
    rw [← conjTranspose_mul, ← Matrix.coe_units_inv, Units.inv_mul, conjTranspose_one]
  simp [frameScaling, JD, fromBlocks_conjTranspose, fromBlocks_multiply, h₁]

/-- If `g` preserves `B`, the columns `(l, k, ι)` of a splitting of `B` over `B₀`, moved by `g` and
scaled by `diag((t⁻¹)*, t, 1)`, have the Gram matrix `diag((0 1; 1 0), B₀)`. -/
theorem conjTranspose_mul_mul_frameScaling (D : IsotropicSplitting B B₀ p) {g : Matrix n n R}
    (hg : gᴴ * B * g = B) (t : GL p R) :
    (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t)ᴴ * B *
        (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t) =
      fromBlocks (JD p R) 0 0 B₀ := by
  have h : (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t)ᴴ * B *
        (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t) =
      (frameScaling n₀ t)ᴴ * ((fromCols (fromCols D.l D.k) D.ι)ᴴ * (gᴴ * B * g) *
        fromCols (fromCols D.l D.k) D.ι) * frameScaling n₀ t := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hg, conjTranspose_fromCols_mul_mul_fromCols,
    conjTranspose_frameScaling_mul_mul_frameScaling]

end Ring

/-! ### Adapted points -/

universe u

variable {E : Type u} [Field E] [NumberField E] [IsCMField E]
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

variable (D : IsotropicSplitting V.gram V₀.gram p)

@[simp]
theorem adelicFramesAt_one_one : D.adelicFramesAt 1 1 = adelicFrames V V₀ D := by
  simp [adelicFramesAt, -adelicFrames_fst, -adelicFrames_snd]

/-- The point `1` is adapted to `1` exactly when the splitting is base-adapted. -/
theorem isAdapted_one_one_iff : D.IsAdapted 1 1 ↔ IsBaseAdapted V V₀ D := by
  rw [IsAdapted, adelicFramesAt_one_one, isBaseAdapted_iff]

/-- The archimedean adelic frames of `D` are the columns `(l, k, ι)` of `D.infiniteSplitting`. -/
theorem adelicFrames_fst_eq :
    (adelicFrames V V₀ D).1 =
      fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι := by
  simp only [adelicFrames_fst, infiniteSplitting_l, infiniteSplitting_k, infiniteSplitting_ι,
    Matrix.coe_units_inv, Matrix.mul_assoc]

/-- The finite adelic frames of `D` are the columns `(l, k, ι)` of `D.finiteSplitting`. -/
theorem adelicFrames_snd_eq :
    (adelicFrames V V₀ D).2 =
      fromCols (fromCols D.finiteSplitting.l D.finiteSplitting.k) D.finiteSplitting.ι := by
  simp only [adelicFrames_snd, finiteSplitting_l, finiteSplitting_k, finiteSplitting_ι,
    Matrix.coe_units_inv, Matrix.mul_assoc]

/-- At the infinite places, the frames of `D` seen from any `g` and scaled by any `t` have the Gram
matrix `diag((0 1; 1 0), diag(s₀))` for the form `diag(s)`. -/
theorem conjTranspose_mul_mul_adelicFramesAt_fst (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        (D.adelicFramesAt g t).1 =
      fromBlocks (JD p _) 0 0 (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) := by
  rw [adelicFramesAt, adelicFrames_fst_eq]
  refine D.infiniteSplitting.conjTranspose_mul_mul_frameScaling ?_ t.1
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroupOf_iff.1 (g⁻¹).property.1

/-- At the finite places, the frames of `D` seen from any `g` and scaled by any `t` have the Gram
matrix `diag((0 1; 1 0), 1)`. -/
theorem conjTranspose_mul_adelicFramesAt_snd (g : adelicUnitaryGroup E s)
    (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (D.adelicFramesAt g t).2ᴴ * (D.adelicFramesAt g t).2 = fromBlocks (JD p _) 0 0 1 := by
  rw [← Matrix.mul_one (D.adelicFramesAt g t).2ᴴ, adelicFramesAt, adelicFrames_snd_eq]
  refine D.finiteSplitting.conjTranspose_mul_mul_frameScaling ?_ t.2
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroupOf_iff.1 (unitaryGroupOf_one.ge (g⁻¹).property.2)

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
  -- The columns `m = (frames scaled by t) · diag(x_H, 1)` have the Gram matrix `diag(σ)` at the
  -- infinite places and `1` at the finite places.
  set m₁ := (D.adelicFramesAt 1 t).1 *
    fromBlocks (H.frame.1 : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 (1 : Matrix n₀ n₀ (InfiniteAdeleRing E))
  set m₂ := (D.adelicFramesAt 1 t).2 *
    fromBlocks (H.frame.2 : Matrix (p ⊕ p) (p ⊕ p) _) 0 0 (1 : Matrix n₀ n₀ 𝔸ᶠ[E])
  have hJD₁ :
      (JD p E).map (algebraMap E (InfiniteAdeleRing E)) = JD p (InfiniteAdeleRing E) := by
    simp [JD, fromBlocks_map]
  have hJD₂ : (JD p E).map (algebraMap E 𝔸ᶠ[E]) = JD p 𝔸ᶠ[E] := by
    simp [JD, fromBlocks_map]
  have hm₁ : m₁ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * m₁ =
      diagonal fun j ↦ ((σ j : ℤ) : InfiniteAdeleRing E) := by
    have hH := H.star_mul_gram_mul_fst
    rw [FramedHermitianSpace.gram_hyperbolic, hJD₁, star_eq_conjTranspose] at hH
    simp only [m₁, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.adelicFramesAt 1 t).1ᴴ,
      ← Matrix.mul_assoc ((D.adelicFramesAt 1 t).1ᴴ * _),
      conjTranspose_mul_mul_adelicFramesAt_fst, fromBlocks_conjTranspose]
    simp [fromBlocks_multiply, ← Matrix.mul_assoc, hH, σ, fromBlocks_diagonal]
  have hm₂ : m₂ᴴ * m₂ = 1 := by
    have hH := H.star_mul_gram_mul_snd
    rw [FramedHermitianSpace.gram_hyperbolic, hJD₂, star_eq_conjTranspose] at hH
    simp only [m₂, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.adelicFramesAt 1 t).2ᴴ, conjTranspose_mul_adelicFramesAt_snd,
      fromBlocks_conjTranspose]
    simp [fromBlocks_multiply, ← Matrix.mul_assoc, hH]
  -- Sylvester's law of inertia at one infinite place reorders `σ` into `s`.
  obtain ⟨e, he⟩ : ∃ e : (p ⊕ p) ⊕ n₀ ≃ n, ∀ j, s (e j) = σ j := by
    let w : InfinitePlace E := Classical.ofNonempty
    let ψ : InfiniteAdeleRing E →+* ℂ :=
      (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
    have hψ (a : InfiniteAdeleRing E) : ψ (star a) = star (ψ a) :=
      InfiniteAdeleRing.extensionEmbedding_star_apply a w
    refine exists_equiv_of_conjTranspose_mul_diagonal_mul_eq (h := m₁.map ψ) ?_ ?_
    · simp [D.card_eq, Fintype.card_sum]
      ring
    · have := congrArg (·.map ψ) hm₁
      simpa [Matrix.map_mul, conjTranspose_map ψ hψ, diagonal_map] using this
  have hse : s ∘ e = σ := funext he
  have hσe : σ ∘ e.symm = s := by rw [← hse, Function.comp_assoc, e.self_comp_symm,
    Function.comp_id]
  -- Reordering the columns of `m` by `e` gives the matrix of `γ`.
  have hγ₁ : star (m₁.submatrix id e.symm) * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
      m₁.submatrix id e.symm = diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E) := by
    have hsub : star (m₁.submatrix id e.symm) *
        diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * m₁.submatrix id e.symm =
        (m₁ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * m₁).submatrix e.symm
          e.symm := by
      ext i j
      simp [star_eq_conjTranspose, Matrix.mul_apply]
    rw [hsub, hm₁, submatrix_diagonal_equiv]
    simp [← hσe, Function.comp_def]
  have hγ₂ : star (m₂.submatrix id e.symm) * m₂.submatrix id e.symm = 1 := by
    have hsub : star (m₂.submatrix id e.symm) * m₂.submatrix id e.symm =
        (m₂ᴴ * m₂).submatrix e.symm e.symm := by
      ext i j
      simp [star_eq_conjTranspose, Matrix.mul_apply]
    rw [hsub, hm₂, submatrix_one_equiv]
  set γ := adelicUnitaryGroup.ofMatrix _ hγ₁ _ hγ₂
  have hγ₁e : (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e = m₁ := by
    rw [adelicUnitaryGroup.val_fst_ofMatrix, submatrix_submatrix, Function.comp_id,
      e.symm_comp_self, submatrix_id_id]
  have hγ₂e : (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e = m₂ := by
    rw [adelicUnitaryGroup.val_snd_ofMatrix, submatrix_submatrix, Function.comp_id,
      e.symm_comp_self, submatrix_id_id]
  refine ⟨γ, ?_, e, hse, hγ₁e.symm, hγ₂e.symm⟩
  -- The frames seen from `γ` are `diag(x_H⁻¹, 1)` with its rows reordered by `e`.
  have hframe {R : Type u} [CommRing R] (g : GL n R) (x : GL (p ⊕ p) R)
      (F : Matrix n ((p ⊕ p) ⊕ n₀) R)
      (hg : (g : Matrix n n R).submatrix id e =
        F * fromBlocks (x : Matrix (p ⊕ p) (p ⊕ p) R) 0 0 (1 : Matrix n₀ n₀ R)) :
      ((g⁻¹ : GL n R) : Matrix n n R) * F = (1 : Matrix n n R).submatrix id e *
        fromBlocks ((x⁻¹ : GL (p ⊕ p) R) : Matrix (p ⊕ p) (p ⊕ p) R) 0 0 (1 : Matrix n₀ n₀ R) := by
    have hx : fromBlocks (x : Matrix (p ⊕ p) (p ⊕ p) R) 0 0 (1 : Matrix n₀ n₀ R) *
        fromBlocks ((x⁻¹ : GL (p ⊕ p) R) : Matrix (p ⊕ p) (p ⊕ p) R) 0 0 1 = 1 := by
      simp [fromBlocks_multiply]
    have hF : F = (g : Matrix n n R).submatrix id e *
        fromBlocks ((x⁻¹ : GL (p ⊕ p) R) : Matrix (p ⊕ p) (p ⊕ p) R) 0 0 (1 : Matrix n₀ n₀ R) := by
      rw [hg, Matrix.mul_assoc, hx, Matrix.mul_one]
    have hmul : ((g⁻¹ : GL n R) : Matrix n n R) * (g : Matrix n n R).submatrix id e =
        (((g⁻¹ : GL n R) : Matrix n n R) * g).submatrix id e := by
      ext i j
      simp only [Matrix.mul_apply, submatrix_apply, id]
    rw [hF, ← Matrix.mul_assoc, hmul, Units.inv_mul]
  have h₁ := hframe γ.val.1 H.frame.1 (D.adelicFramesAt 1 t).1 hγ₁e
  have h₂ := hframe γ.val.2 H.frame.2 (D.adelicFramesAt 1 t).2 hγ₂e
  have hS₁ : (D.adelicFramesAt 1 t).1 = (adelicFrames V V₀ D).1 * frameScaling n₀ t.1 := by
    simp [adelicFramesAt]
  have hS₂ : (D.adelicFramesAt 1 t).2 = (adelicFrames V V₀ D).2 * frameScaling n₀ t.2 := by
    simp [adelicFramesAt]
  rw [hS₁] at h₁
  rw [hS₂] at h₂
  have hγ : D.adelicFramesAt γ t =
      ((1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e *
          fromBlocks ((H.frame.1⁻¹ : GL (p ⊕ p) _) : Matrix (p ⊕ p) (p ⊕ p) _) 0 0
            (1 : Matrix n₀ n₀ (InfiniteAdeleRing E)),
        (1 : Matrix n n 𝔸ᶠ[E]).submatrix id e *
          fromBlocks ((H.frame.2⁻¹ : GL (p ⊕ p) _) : Matrix (p ⊕ p) (p ⊕ p) _) 0 0
            (1 : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
    rw [adelicFramesAt, InvMemClass.coe_inv, Prod.fst_inv, Prod.snd_inv, Matrix.mul_assoc,
      Matrix.mul_assoc, ← h₁, ← h₂]
  rw [IsAdapted, hγ]
  have h := ((IsOrthoIntegral.one (E := E) (n := n)).submatrix (Equiv.refl n) e.injective).mul
    ((FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO hεO).fromBlocks
      (IsOrthoIntegral.one (n := n₀)))
  simpa only [Equiv.coe_refl] using h

end TauCeti.IsotropicSplitting
