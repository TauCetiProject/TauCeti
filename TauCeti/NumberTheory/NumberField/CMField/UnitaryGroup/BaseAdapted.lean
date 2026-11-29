/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Hyperbolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# Base-adapted splittings of hermitian spaces with an adelic frame

Let `E` be a CM field, `V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames, and
`D = (k, l, ι)` an isotropic splitting of `J` over `J₀` along `p`
(`TauCeti.IsotropicSplitting`). Its **adelic frames** are the adelic matrices `x⁻¹ l`, `x⁻¹ k` and
`x⁻¹ ι x₀`; placed side by side they form the adelic matrix
`TauCeti.IsotropicSplitting.adelicFrames V V₀ D` with columns indexed by `(p ⊕ p) ⊕ n₀`. The
splitting is **base-adapted** (`TauCeti.IsotropicSplitting.IsBaseAdapted`) if this matrix is
orthonormal at the infinite places and integral at the finite places
(`TauCeti.IsOrthoIntegral`).

## Main results

* `TauCeti.IsotropicSplitting.isBaseAdapted_hyperbolic`: the hyperbolic splitting of the hyperbolic
  space `H_p` over a space of rank zero, with `l` the first and `k` the second copy of `p`, is
  base-adapted.
* `TauCeti.IsotropicSplitting.isBaseAdapted_removePlanes`: the splitting of `H_q ⊕ V` over `V`
  that
  removes the planes is base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.swap`: exchanging `k` and `l` keeps a splitting
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.comp`: the composite of two base-adapted splittings is
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.reindex`: reindexing the frames keeps a splitting
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.splitOff`: splitting off hyperbolic planes from a
  base-adapted splitting along `p ⊕ q` gives a base-adapted splitting over `H_q ⊕ V₀` along `p`,
  whose composite with the splitting that removes the planes is the original splitting.

In the statements involving `H_p`, its frame is the one of
`TauCeti.FramedHermitianSpace.hyperbolic`, for integral finite adeles `c` with `conj c · c = −1`
and `ε` with `ε + conj ε = 1`. Base-adaptedness is defined only for splittings of the Gram matrix
of `V` over that of `V₀`; the splittings `TauCeti.IsotropicSplitting.hyperbolic`,
`TauCeti.IsotropicSplitting.removePlanes` and `TauCeti.IsotropicSplitting.splitOff`, built for
explicit Gram matrices, are transported to the Gram matrices of the framed spaces by
`TauCeti.IsotropicSplitting.copy`, which keeps the frames and the core embedding.

## Attribution

The notion and these results follow `New.Exchange.IsBaseAdapted`, `New.hyperbolicSplitting` and
`New.Exchange.removePlanes` in `src/Lib/Weil/MixedModel/AdaptedSplitting.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here is independent of that code.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField LieAlgebra.Orthogonal
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ n₁ p q : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n₁]
  [DecidableEq n₁] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ}
  {A : Matrix n n E} {A₀ : Matrix n₀ n₀ E}

/-- The **adelic frames** `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` of a splitting `D = (k, l, ι)` of a space
`V = (J, x)` over a space `V₀ = (J₀, x₀)`, side by side, by their archimedean and finite
components. Only the frames `x`, `x₀` and the matrices `k`, `l`, `ι` enter, so `D` may be a
splitting of any Gram matrix `A` over any `A₀`; in applications `A = J` and `A₀ = J₀`. -/
def adelicFrames (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting A A₀ p) :
    Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E] :=
  (fromCols
      (fromCols ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.l.map (algebraMap E _))
        ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.k.map (algebraMap E _)))
      ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.ι.map (algebraMap E _) *
        (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))),
    fromCols
      (fromCols ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.l.map (algebraMap E _))
        ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.k.map (algebraMap E _)))
      ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.ι.map (algebraMap E _) *
        (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])))

section adelicFrames

variable (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
  (D : IsotropicSplitting A A₀ p)

/-- The archimedean component of the adelic frames of `D`. -/
@[simp]
theorem adelicFrames_fst :
    (adelicFrames V V₀ D).1 =
      fromCols
        (fromCols ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.l.map (algebraMap E _))
          ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.k.map (algebraMap E _)))
        ((↑V.frame.1⁻¹ : Matrix n n (InfiniteAdeleRing E)) * D.ι.map (algebraMap E _) *
          (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))) :=
  (rfl)

/-- The finite component of the adelic frames of `D`. -/
@[simp]
theorem adelicFrames_snd :
    (adelicFrames V V₀ D).2 =
      fromCols
        (fromCols ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.l.map (algebraMap E _))
          ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.k.map (algebraMap E _)))
        ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.ι.map (algebraMap E _) *
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])) :=
  (rfl)

end adelicFrames

/-- A splitting `D` of the Gram matrix of `V` over that of `V₀` is **base-adapted** if its adelic
frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` are orthonormal at the infinite places and integral at the finite
places. -/
def IsBaseAdapted (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) : Prop :=
  IsOrthoIntegral (adelicFrames V V₀ D)

theorem isBaseAdapted_iff {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} :
    IsBaseAdapted V V₀ D ↔ IsOrthoIntegral (adelicFrames V V₀ D) :=
  Iff.rfl

/-! ### Exchanging the frames -/

/-- The adelic frames of `D.swap` are those of `D` with the two frame blocks exchanged. -/
theorem adelicFrames_swap (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting A A₀ p) :
    adelicFrames V V₀ D.swap =
      ((adelicFrames V V₀ D).1.submatrix id (Sum.map Sum.swap id),
        (adelicFrames V V₀ D).2.submatrix id (Sum.map Sum.swap id)) := by
  ext i ((j | j) | j) <;> simp

/-- **Exchanging the frames keeps a splitting base-adapted.** -/
theorem IsBaseAdapted.swap {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D) :
    IsBaseAdapted V V₀ D.swap := by
  have h := hD.submatrix (Equiv.refl n)
    (Sum.map_injective.2 ⟨Sum.swap_leftInverse.injective, Function.injective_id⟩)
  rw [Equiv.coe_refl, ← adelicFrames_swap] at h
  exact h

/-! ### Reindexing the frames -/

/-- **Reindexing the frames keeps a splitting base-adapted.** -/
theorem IsBaseAdapted.reindex {p' : Type*} [Fintype p'] [DecidableEq p']
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D) (e : p ≃ p') :
    IsBaseAdapted V V₀ (D.reindex e) := by
  have h := hD.submatrix (Equiv.refl n)
    (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀)).injective
  rw [isBaseAdapted_iff]
  convert h using 1
  ext i ((j | j) | j) <;> simp [Matrix.mul_apply]

/-! ### Composition -/

/-- **The composite of two base-adapted splittings is base-adapted**: if `D₁` is a base-adapted
splitting of `V` over `V₁` along `p` and `D₂` one of `V₁` over `V₀` along `q`, then `D₁.comp D₂` is
a base-adapted splitting of `V` over `V₀` along `p ⊕ q`. Its adelic frames are, up to the order of
the columns, the product of those of `D₁` with the block sum of `1` and those of `D₂`. -/
theorem IsBaseAdapted.comp {V : FramedHermitianSpace E s} {V₁ : FramedHermitianSpace E s₁}
    {V₀ : FramedHermitianSpace E s₀} {D₁ : IsotropicSplitting V.gram V₁.gram p}
    {D₂ : IsotropicSplitting V₁.gram V₀.gram q} (h₁ : IsBaseAdapted V V₁ D₁)
    (h₂ : IsBaseAdapted V₁ V₀ D₂) :
    IsBaseAdapted V V₀ (D₁.comp D₂) := by
  have h := (IsOrthoIntegral.mul h₁ ((IsOrthoIntegral.one (n := p ⊕ p)).fromBlocks h₂)).submatrix
    (Equiv.refl n)
    ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
      (Equiv.sumAssoc _ _ _)).injective
  rw [isBaseAdapted_iff]
  convert h using 1
  -- Cancel `x₁ x₁⁻¹` in the product, then compare the columns one block at a time.
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicFrames_fst, adelicFrames_snd, comp_l, comp_k, comp_ι, fromCols_map,
      Matrix.map_mul, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_assoc, coe_units_inv,
      mul_nonsing_inv_cancel_left _ _ (isUnits_det_units V₁.frame.1),
      mul_nonsing_inv_cancel_left _ _ (isUnits_det_units V₁.frame.2)] <;>
    ext i (((a | b) | (a | b)) | c) <;> simp

/-! ### The hyperbolic splitting and the splitting that removes the planes -/

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
  (hεO : ε ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
include hcO hεO

/-- **The hyperbolic splitting is base-adapted**: the splitting of the hyperbolic space `H_p` over a
space of rank zero, with `l` the first and `k` the second copy of `p`, for integral `c` and `ε`. -/
theorem isBaseAdapted_hyperbolic (p : Type*) [Fintype p] [DecidableEq p] [IsEmpty n₀]
    (V₀ : FramedHermitianSpace E s₀) :
    IsBaseAdapted (FramedHermitianSpace.hyperbolic p hc hε) V₀
      ((IsotropicSplitting.hyperbolic p V₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) := by
  have h := (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO hεO).submatrix
    (Equiv.refl _) (Equiv.sumEmpty (p ⊕ p) n₀).injective
  rw [isBaseAdapted_iff]
  convert h using 1
  ext i ((j | j) | j)
  all_goals first
    | exact isEmptyElim j
    | simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- **The splitting that removes the planes is base-adapted**: the splitting of `H_q ⊕ V` over `V`
along `q`, with `l` the first and `k` the second copy of `q` in `H_q`, for integral `c` and `ε`. -/
theorem isBaseAdapted_removePlanes (q : Type*) [Fintype q] [DecidableEq q]
    (V : FramedHermitianSpace E s₀) :
    IsBaseAdapted ((FramedHermitianSpace.hyperbolic q hc hε).sum V) V
      ((removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).copy
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic]) rfl) := by
  have h := (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic q hc hε hcO hεO).fromBlocks
    (IsOrthoIntegral.one (n := n₀))
  rw [isBaseAdapted_iff]
  convert h using 1
  -- The frame of `H_q ⊕ V` is block diagonal, so `x⁻¹ ι x_V = (0, 1)`.
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicFrames_fst, adelicFrames_snd, FramedHermitianSpace.frame_sum, ← map_inv,
      Prod.inv_mk, coe_fromBlocksGL, copy_l, copy_k, copy_ι, removePlanes_l, removePlanes_k,
      removePlanes_ι, fromRows_map, fromBlocks_mul_fromRows, fromRows_mul,
      Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Units.inv_mul] <;>
    ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- **Splitting off hyperbolic planes keeps a splitting base-adapted**: if `D` is a base-adapted
splitting of `V` over `V₀` along `p ⊕ q`, then `D.splitOff` is a base-adapted splitting of `V` over
`H_q ⊕ V₀` along `p`, for integral `c` and `ε`. Its composite with the splitting that removes the
planes is `D` (`TauCeti.IsotropicSplitting.splitOff_comp_removePlanes`); together with
`TauCeti.IsotropicSplitting.IsBaseAdapted.reindex` this factors every base-adapted splitting along
`p ≃ n₁ ⊕ q` through a base-adapted splitting over `H_q ⊕ V₀`. -/
theorem IsBaseAdapted.splitOff {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)} (hD : IsBaseAdapted V V₀ D) :
    IsBaseAdapted V ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀)
      (D.splitOff.copy rfl
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic])) := by
  have h := (hD.submatrix (Equiv.refl n)
    ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
      (Equiv.sumAssoc _ _ _)).symm.injective).mul
    ((IsOrthoIntegral.one (n := p ⊕ p)).fromBlocks
      ((FramedHermitianSpace.isOrthoIntegral_frame_hyperbolic q hc hε hcO hεO).fromBlocks
        (IsOrthoIntegral.one (n := n₀))))
  rw [isBaseAdapted_iff]
  convert h using 1
  ext i ((j | j) | ((j | j) | j)) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

end TauCeti.IsotropicSplitting
