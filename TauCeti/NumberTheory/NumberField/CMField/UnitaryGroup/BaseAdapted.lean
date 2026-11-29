/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Hyperbolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod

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
  that removes the planes is base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.swap`: exchanging `k` and `l` keeps a splitting
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.comp`: the composite of two base-adapted splittings is
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.reindex`: reindexing the frames keeps a splitting
  base-adapted.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.splitOff`: splitting off hyperbolic planes from a
  base-adapted splitting along `p ⊕ q` gives a base-adapted splitting over `H_q ⊕ V₀` along `p`.
  Composing this transported splitting with the transported splitting that removes the planes
  recovers the original splitting
  (`TauCeti.IsotropicSplitting.splitOff_copy_comp_removePlanes_copy`, following
  `TauCeti.IsotropicSplitting.splitOff_comp_removePlanes`); for an equivalence `e : n₁ ⊕ q ≃ p`,
  applying this to `D.reindex e.symm` recovers `D.reindex e.symm`.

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
  {A : Matrix n n E} {A₀ : Matrix n₀ n₀ E} {A₁ : Matrix n₁ n₁ E}

/-! ### The adelic frames of a splitting -/

/-- The diagonal embedding `E →+* E_∞ × 𝔸_f`. -/
private abbrev adeleDiag (E : Type*) [Field E] [NumberField E] :
    E →+* InfiniteAdeleRing E × 𝔸ᶠ[E] :=
  (algebraMap E (InfiniteAdeleRing E)).prod (algebraMap E 𝔸ᶠ[E])

/-- The frame of `V` assembled as a single invertible matrix over `E_∞ × 𝔸_f`. -/
private def frameGL (V : FramedHermitianSpace E s) :
    GL n (InfiniteAdeleRing E × 𝔸ᶠ[E]) :=
  (prodEquivGL n (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm V.frame

/-- The concatenated adelic frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` assembled as a single matrix over
`E_∞ × 𝔸_f`. -/
private def adelicFramesMatrix (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting A A₀ p) :
    Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E × 𝔸ᶠ[E]) :=
  fromCols
    (fromCols ((↑(frameGL V)⁻¹ : Matrix n n _) * D.l.map (adeleDiag E))
      ((↑(frameGL V)⁻¹ : Matrix n n _) * D.k.map (adeleDiag E)))
    ((↑(frameGL V)⁻¹ : Matrix n n _) * D.ι.map (adeleDiag E) * (frameGL V₀ : Matrix n₀ n₀ _))

/-- The **adelic frames** `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` of a splitting `D = (k, l, ι)` of a space
`V = (J, x)` over a space `V₀ = (J₀, x₀)`, side by side, by their archimedean and finite
components. Only the frames `x`, `x₀` and the matrices `k`, `l`, `ι` enter, so `D` may be a
splitting of any Gram matrix `A` over any `A₀`; in applications `A = J` and `A₀ = J₀`. -/
def adelicFrames (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting A A₀ p) :
    Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E] :=
  Matrix.prodEquiv n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) 𝔸ᶠ[E] (adelicFramesMatrix V V₀ D)

private theorem map_fst_frameGL (V : FramedHermitianSpace E s) :
    (frameGL V : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])).map Prod.fst = V.frame.1 := by
  ext i j
  simp [frameGL, coe_prodEquivGL_symm_apply]

private theorem map_snd_frameGL (V : FramedHermitianSpace E s) :
    (frameGL V : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])).map Prod.snd = V.frame.2 := by
  ext i j
  simp [frameGL, coe_prodEquivGL_symm_apply]

private theorem map_fst_inv_frameGL (V : FramedHermitianSpace E s) :
    (↑(frameGL V)⁻¹ : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])).map Prod.fst = ↑V.frame.1⁻¹ := by
  ext i j
  simp [frameGL, ← map_inv, coe_prodEquivGL_symm_apply]

private theorem map_snd_inv_frameGL (V : FramedHermitianSpace E s) :
    (↑(frameGL V)⁻¹ : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])).map Prod.snd = ↑V.frame.2⁻¹ := by
  ext i j
  simp [frameGL, ← map_inv, coe_prodEquivGL_symm_apply]

omit [IsCMField E] in
private theorem prodEquiv_mul {α β γ : Type*} [Fintype β]
    (M : Matrix α β (InfiniteAdeleRing E × 𝔸ᶠ[E]))
    (N : Matrix β γ (InfiniteAdeleRing E × 𝔸ᶠ[E])) :
    Matrix.prodEquiv α γ _ _ (M * N) =
      ((Matrix.prodEquiv α β _ _ M).1 * (Matrix.prodEquiv β γ _ _ N).1,
        (Matrix.prodEquiv α β _ _ M).2 * (Matrix.prodEquiv β γ _ _ N).2) := by
  refine Prod.ext ?_ ?_
  · simpa only [Matrix.prodEquiv_apply, RingHom.coe_fst] using
      Matrix.map_mul (L := M) (M := N) (f := RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
  · simpa only [Matrix.prodEquiv_apply, RingHom.coe_snd] using
      Matrix.map_mul (L := M) (M := N) (f := RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E])

omit [IsCMField E] in
private theorem prodEquiv_submatrix {α α' β β' : Type*}
    (M : Matrix α β (InfiniteAdeleRing E × 𝔸ᶠ[E])) (f : α' → α) (g : β' → β) :
    Matrix.prodEquiv α' β' _ _ (M.submatrix f g) =
      ((Matrix.prodEquiv α β _ _ M).1.submatrix f g,
        (Matrix.prodEquiv α β _ _ M).2.submatrix f g) :=
  rfl

omit [IsCMField E] in
private theorem prodEquiv_fromBlocks {α₁ α₂ β₁ β₂ : Type*}
    (M₁₁ : Matrix α₁ β₁ (InfiniteAdeleRing E × 𝔸ᶠ[E]))
    (M₁₂ : Matrix α₁ β₂ (InfiniteAdeleRing E × 𝔸ᶠ[E]))
    (M₂₁ : Matrix α₂ β₁ (InfiniteAdeleRing E × 𝔸ᶠ[E]))
    (M₂₂ : Matrix α₂ β₂ (InfiniteAdeleRing E × 𝔸ᶠ[E])) :
    Matrix.prodEquiv (α₁ ⊕ α₂) (β₁ ⊕ β₂) _ _ (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) =
      (fromBlocks (Matrix.prodEquiv _ _ _ _ M₁₁).1 (Matrix.prodEquiv _ _ _ _ M₁₂).1
          (Matrix.prodEquiv _ _ _ _ M₂₁).1 (Matrix.prodEquiv _ _ _ _ M₂₂).1,
        fromBlocks (Matrix.prodEquiv _ _ _ _ M₁₁).2 (Matrix.prodEquiv _ _ _ _ M₁₂).2
          (Matrix.prodEquiv _ _ _ _ M₂₁).2 (Matrix.prodEquiv _ _ _ _ M₂₂).2) := by
  ext (i | i) (j | j) <;> rfl

omit [IsCMField E] in
private theorem prodEquiv_zero {α β : Type*} :
    Matrix.prodEquiv α β (InfiniteAdeleRing E) 𝔸ᶠ[E] 0 = (0, 0) :=
  Prod.ext (Matrix.map_zero _ rfl) (Matrix.map_zero _ rfl)

omit [IsCMField E] in
private theorem prodEquiv_one {α : Type*} [DecidableEq α] :
    Matrix.prodEquiv α α (InfiniteAdeleRing E) 𝔸ᶠ[E] 1 = (1, 1) :=
  Prod.ext (Matrix.map_one _ rfl rfl) (Matrix.map_one _ rfl rfl)

private theorem frameGL_sum (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀) :
    frameGL (V.sum V₀) = fromBlocksGL (frameGL V, frameGL V₀) := by
  refine Units.ext ?_
  ext (i | i) (j | j) <;>
    simp [frameGL, FramedHermitianSpace.frame_sum, coe_prodEquivGL_symm_apply, coe_fromBlocksGL]

private theorem coe_frameGL_sum (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀) :
    (frameGL (V.sum V₀) : Matrix (n ⊕ n₀) (n ⊕ n₀) (InfiniteAdeleRing E × 𝔸ᶠ[E])) =
      fromBlocks (frameGL V : Matrix n n _) 0 0 (frameGL V₀ : Matrix n₀ n₀ _) := by
  rw [frameGL_sum, coe_fromBlocksGL]

private theorem coe_inv_frameGL_sum (V : FramedHermitianSpace E s)
    (V₀ : FramedHermitianSpace E s₀) :
    (↑(frameGL (V.sum V₀))⁻¹ : Matrix (n ⊕ n₀) (n ⊕ n₀) (InfiniteAdeleRing E × 𝔸ᶠ[E])) =
      fromBlocks (↑(frameGL V)⁻¹ : Matrix n n _) 0 0 (↑(frameGL V₀)⁻¹ : Matrix n₀ n₀ _) := by
  rw [frameGL_sum, ← map_inv, Prod.inv_mk, coe_fromBlocksGL]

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
          (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))) := by
  change (adelicFramesMatrix V V₀ D).map (RingHom.fst _ _) = _
  simp only [adelicFramesMatrix, fromCols_map, Matrix.map_mul, Matrix.map_map]
  rw [show (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E] : _ → _) = Prod.fst from rfl,
    map_fst_inv_frameGL, map_fst_frameGL]
  rfl

/-- The finite component of the adelic frames of `D`. -/
@[simp]
theorem adelicFrames_snd :
    (adelicFrames V V₀ D).2 =
      fromCols
        (fromCols ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.l.map (algebraMap E _))
          ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.k.map (algebraMap E _)))
        ((↑V.frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) * D.ι.map (algebraMap E _) *
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
  change (adelicFramesMatrix V V₀ D).map (RingHom.snd _ _) = _
  simp only [adelicFramesMatrix, fromCols_map, Matrix.map_mul, Matrix.map_map]
  rw [show (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E] : _ → _) = Prod.snd from rfl,
    map_snd_inv_frameGL, map_snd_frameGL]
  rfl

/-- Transporting a splitting along equal Gram matrices does not change its adelic frames. -/
@[simp]
theorem adelicFrames_copy {A' : Matrix n n E} {A₀' : Matrix n₀ n₀ E} (hA : A' = A)
    (hA₀ : A₀' = A₀) :
    adelicFrames V V₀ (D.copy hA hA₀) = adelicFrames V V₀ D := by
  simp only [adelicFrames, adelicFramesMatrix, copy_l, copy_k, copy_ι]

end adelicFrames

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

/-! ### Exchanging the frames -/

/-- The adelic frames of `D.swap` are those of `D` with the two frame blocks exchanged. -/
theorem adelicFrames_swap (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting A A₀ p) :
    adelicFrames V V₀ D.swap =
      ((adelicFrames V V₀ D).1.submatrix id (Sum.map Sum.swap id),
        (adelicFrames V V₀ D).2.submatrix id (Sum.map Sum.swap id)) := by
  rw [adelicFrames, adelicFrames, ← prodEquiv_submatrix]
  congr 1
  funext i j
  rcases j with (j | j) | j <;> simp [adelicFramesMatrix]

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
    (D : IsotropicSplitting A A₀ p) (e : p ≃ p') :
    adelicFrames V V₀ (D.reindex e) =
      ((adelicFrames V V₀ D).1.submatrix id
          (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀)),
        (adelicFrames V V₀ D).2.submatrix id
          (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀))) := by
  rw [adelicFrames, adelicFrames, ← prodEquiv_submatrix]
  congr 1
  ext i ((j | j) | j) : 2 <;> simp [adelicFramesMatrix, Matrix.mul_apply]

/-- **Reindexing the frames keeps a splitting base-adapted.** -/
theorem IsBaseAdapted.reindex {p' : Type*} [Fintype p'] [DecidableEq p']
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} (hD : IsBaseAdapted V V₀ D) (e : p ≃ p') :
    IsBaseAdapted V V₀ (D.reindex e) := by
  rw [isBaseAdapted_iff, adelicFrames_reindex]
  exact (isBaseAdapted_iff.mp hD).submatrix (Equiv.refl n)
    (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀)).injective

/-! ### Composition -/

/-- The adelic frames of `D₁.comp D₂` are, up to column order, the product of the adelic frames of
`D₁` with the block sum of `1` and the adelic frames of `D₂`. -/
theorem adelicFrames_comp (V : FramedHermitianSpace E s) (V₁ : FramedHermitianSpace E s₁)
    (V₀ : FramedHermitianSpace E s₀) (D₁ : IsotropicSplitting A A₁ p)
    (D₂ : IsotropicSplitting A₁ A₀ q) :
    adelicFrames V V₀ (D₁.comp D₂) =
      let σ := (Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
        (Equiv.sumAssoc _ _ _)
      (((adelicFrames V V₁ D₁).1 * fromBlocks 1 0 0 (adelicFrames V₁ V₀ D₂).1).submatrix id σ,
        ((adelicFrames V V₁ D₁).2 *
          fromBlocks 1 0 0 (adelicFrames V₁ V₀ D₂).2).submatrix id σ) := by
  let σ := (Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
    (Equiv.sumAssoc _ _ _)
  have hprod : adelicFramesMatrix V V₀ (D₁.comp D₂) =
      (adelicFramesMatrix V V₁ D₁ *
        fromBlocks 1 0 0 (adelicFramesMatrix V₁ V₀ D₂)).submatrix id σ := by
    have hmul :
        adelicFramesMatrix V V₁ D₁ * fromBlocks 1 0 0 (adelicFramesMatrix V₁ V₀ D₂) =
          fromCols
            (fromCols ((↑(frameGL V)⁻¹ : Matrix n n _) * D₁.l.map (adeleDiag E))
              ((↑(frameGL V)⁻¹ : Matrix n n _) * D₁.k.map (adeleDiag E)))
            (fromCols
              (fromCols
                ((↑(frameGL V)⁻¹ : Matrix n n _) *
                  (D₁.ι.map (adeleDiag E) * D₂.l.map (adeleDiag E)))
                ((↑(frameGL V)⁻¹ : Matrix n n _) *
                  (D₁.ι.map (adeleDiag E) * D₂.k.map (adeleDiag E))))
              ((↑(frameGL V)⁻¹ : Matrix n n _) *
                ((D₁.ι.map (adeleDiag E) *
                  (D₂.ι.map (adeleDiag E) * (frameGL V₀ : Matrix n₀ n₀ _))) : Matrix n n₀ _))) := by
      simp only [adelicFramesMatrix, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero,
        add_zero, zero_add, mul_fromCols, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (frameGL V₁).val, Units.mul_inv, Matrix.one_mul]
    rw [hmul]
    funext i j
    rcases j with ((a | b) | (a | b)) | c <;>
      simp [adelicFramesMatrix, σ, fromCols_map, mul_fromCols, Matrix.map_mul, Matrix.mul_assoc]
  rw [adelicFrames, hprod]
  simp only [prodEquiv_submatrix, prodEquiv_mul, prodEquiv_fromBlocks, prodEquiv_one,
    prodEquiv_zero]
  rfl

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
      ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
        (Equiv.sumAssoc _ _ _)).injective

/-! ### The hyperbolic splitting and the splitting that removes the planes -/

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)

/-- The adelic frames of the hyperbolic splitting are the inverse frame of `H_p`, padded by the
empty core. -/
theorem adelicFrames_hyperbolic (p : Type*) [Fintype p] [DecidableEq p] [IsEmpty n₀]
    (V₀ : FramedHermitianSpace E s₀) :
    adelicFrames (FramedHermitianSpace.hyperbolic p hc hε) V₀
        (IsotropicSplitting.hyperbolic p V₀.gram) =
      ((↑(FramedHermitianSpace.hyperbolic p hc hε).frame.1⁻¹ :
          Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀),
        (↑(FramedHermitianSpace.hyperbolic p hc hε).frame.2⁻¹ :
          Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀)) := by
  let H := FramedHermitianSpace.hyperbolic (E := E) p hc hε
  have hmat :
      adelicFramesMatrix H V₀ (IsotropicSplitting.hyperbolic p V₀.gram) =
        (↑(frameGL H)⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀) := by
    have hlk : fromCols
        (((IsotropicSplitting.hyperbolic p V₀.gram).l).map (adeleDiag E))
        (((IsotropicSplitting.hyperbolic p V₀.gram).k).map (adeleDiag E)) = 1 := by
      rw [hyperbolic_l, hyperbolic_k, fromRows_map, fromRows_map, fromCols_fromRows_eq_fromBlocks,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _), fromBlocks_one]
    have hmul : fromCols ((↑(frameGL H)⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _) *
          ((IsotropicSplitting.hyperbolic p V₀.gram).l).map (adeleDiag E))
        ((↑(frameGL H)⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _) *
          ((IsotropicSplitting.hyperbolic p V₀.gram).k).map (adeleDiag E)) =
        (↑(frameGL H)⁻¹ : Matrix (p ⊕ p) (p ⊕ p) _) := by
      rw [← mul_fromCols, hlk, Matrix.mul_one]
    funext i j
    rcases j with j | j
    · simpa [adelicFramesMatrix] using congr_fun₂ hmul i j
    · exact isEmptyElim j
  rw [adelicFrames, hmat, prodEquiv_submatrix]
  exact Prod.ext
    (by simp only [Matrix.prodEquiv_apply, map_fst_inv_frameGL]; rfl)
    (by simp only [Matrix.prodEquiv_apply, map_snd_inv_frameGL]; rfl)

/-- The adelic frames of the splitting that removes `q` hyperbolic planes from `H_q ⊕ V` are the
block sum of the inverse frame of `H_q` and `1`. -/
theorem adelicFrames_removePlanes (q : Type*) [Fintype q] [DecidableEq q]
    (V : FramedHermitianSpace E s₀) :
    adelicFrames ((FramedHermitianSpace.hyperbolic q hc hε).sum V) V
        (removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram) =
      (fromBlocks (↑(FramedHermitianSpace.hyperbolic q hc hε).frame.1⁻¹ :
          Matrix (q ⊕ q) (q ⊕ q) (InfiniteAdeleRing E)) 0 0 1,
        fromBlocks (↑(FramedHermitianSpace.hyperbolic q hc hε).frame.2⁻¹ :
          Matrix (q ⊕ q) (q ⊕ q) 𝔸ᶠ[E]) 0 0 1) := by
  let H := FramedHermitianSpace.hyperbolic (E := E) q hc hε
  have hmat :
      adelicFramesMatrix (H.sum V) V
          (removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram) =
        fromBlocks (↑(frameGL H)⁻¹ : Matrix (q ⊕ q) (q ⊕ q) _) 0 0 1 := by
    have hlk : fromCols
        ((↑(frameGL (H.sum V))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) _) *
          (removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).l.map (adeleDiag E))
        ((↑(frameGL (H.sum V))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) _) *
          (removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).k.map (adeleDiag E)) =
        fromRows (↑(frameGL H)⁻¹ : Matrix (q ⊕ q) (q ⊕ q) _) 0 := by
      have h1 : fromCols
          ((removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).l.map (adeleDiag E))
          ((removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).k.map (adeleDiag E)) =
          fromRows (1 : Matrix (q ⊕ q) (q ⊕ q) _) 0 := by
        rw [removePlanes_l, removePlanes_k, fromRows_map, fromRows_map, fromRows_map, fromRows_map,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
        ext ((i | i) | i) (j | j) : 2 <;> simp [Matrix.one_apply]
      rw [← mul_fromCols, h1, coe_inv_frameGL_sum, fromBlocks_mul_fromRows]
      simp
    have hι : (↑(frameGL (H.sum V))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) _) *
        (removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).ι.map (adeleDiag E) *
          (frameGL V : Matrix n₀ n₀ _) =
        fromRows 0 1 := by
      rw [coe_inv_frameGL_sum, removePlanes_ι, fromRows_map,
        Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
        fromBlocks_mul_fromRows, fromRows_mul]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
        Units.inv_mul]
    rw [adelicFramesMatrix, hlk, hι, fromCols_fromRows_eq_fromBlocks]
  rw [adelicFrames, hmat]
  simp only [prodEquiv_fromBlocks, prodEquiv_zero, prodEquiv_one]
  exact Prod.ext
    (by simp only [Matrix.prodEquiv_apply, map_fst_inv_frameGL]; rfl)
    (by simp only [Matrix.prodEquiv_apply, map_snd_inv_frameGL]; rfl)

/-- The adelic frames of `D.splitOff` over `H_q ⊕ V₀` are obtained from those of `D` by permuting
the columns and right-multiplying by the block sum of `1`, the frame of `H_q`, and `1`. -/
theorem adelicFrames_splitOff (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting A A₀ (p ⊕ q)) :
    adelicFrames V ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀) D.splitOff =
      let σ := ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
        (Equiv.sumAssoc _ _ _)).symm
      ((adelicFrames V V₀ D).1.submatrix id σ *
          fromBlocks 1 0 0
            (fromBlocks ((FramedHermitianSpace.hyperbolic q hc hε).frame.1 :
              Matrix (q ⊕ q) (q ⊕ q) (InfiniteAdeleRing E)) 0 0 1),
        (adelicFrames V V₀ D).2.submatrix id σ *
          fromBlocks 1 0 0
            (fromBlocks ((FramedHermitianSpace.hyperbolic q hc hε).frame.2 :
              Matrix (q ⊕ q) (q ⊕ q) 𝔸ᶠ[E]) 0 0 1)) := by
  let σ := ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
    (Equiv.sumAssoc _ _ _)).symm
  let H := FramedHermitianSpace.hyperbolic (E := E) q hc hε
  have hmat : adelicFramesMatrix V (H.sum V₀) D.splitOff =
      (adelicFramesMatrix V V₀ D).submatrix id σ *
        fromBlocks 1 0 0 (fromBlocks (frameGL H : Matrix (q ⊕ q) (q ⊕ q) _) 0 0 1) := by
    have hsplit : (adelicFramesMatrix V V₀ D).submatrix id σ =
        fromCols
          (fromCols ((↑(frameGL V)⁻¹ : Matrix n n _) * D.splitOff.l.map (adeleDiag E))
            ((↑(frameGL V)⁻¹ : Matrix n n _) * D.splitOff.k.map (adeleDiag E)))
          (fromCols
            (fromCols
              ((↑(frameGL V)⁻¹ : Matrix n n _) * (D.l.submatrix id Sum.inr).map (adeleDiag E))
              ((↑(frameGL V)⁻¹ : Matrix n n _) * (D.k.submatrix id Sum.inr).map (adeleDiag E)))
            ((↑(frameGL V)⁻¹ : Matrix n n _) * D.ι.map (adeleDiag E) *
              (frameGL V₀ : Matrix n₀ n₀ _))) := by
      ext i ((j | j) | ((j | j) | j)) : 2 <;> simp [adelicFramesMatrix, σ, Matrix.mul_apply]
    rw [hsplit]
    simp only [adelicFramesMatrix, splitOff_ι, fromCols_map, mul_fromCols, coe_frameGL_sum,
      fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc]
  rw [adelicFrames, hmat]
  simp only [prodEquiv_mul, prodEquiv_submatrix, prodEquiv_fromBlocks, prodEquiv_one,
    prodEquiv_zero]
  exact Prod.ext
    (by simp only [Matrix.prodEquiv_apply, map_fst_frameGL]; rfl)
    (by simp only [Matrix.prodEquiv_apply, map_snd_frameGL]; rfl)

/-- **Framed factorization through plane removal**: composing the transported splitting from
`IsBaseAdapted.splitOff` with the transported splitting from `isBaseAdapted_removePlanes` recovers
`D`. For an equivalence `e : n₁ ⊕ q ≃ p`, applying this to `D.reindex e.symm` recovers
`D.reindex e.symm`. -/
theorem splitOff_copy_comp_removePlanes_copy
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    (D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)) :
    (D.splitOff.copy (A₀' := ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀).gram) rfl
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic])).comp
      ((removePlanes (R := E) q V₀.isHermitian_gram V₀.isUnit_gram).copy
        (A' := ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀).gram)
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic]) rfl) =
      D := by
  have h := D.splitOff_comp_removePlanes
  ext1
  · simpa only [comp_k, copy_k, copy_ι] using congrArg IsotropicSplitting.k h
  · simpa only [comp_l, copy_l, copy_ι] using congrArg IsotropicSplitting.l h
  · simpa only [comp_ι, copy_ι] using congrArg IsotropicSplitting.ι h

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
  rw [isBaseAdapted_iff, adelicFrames_copy, adelicFrames_hyperbolic]
  exact (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO hεO).submatrix
    (Equiv.refl _) (Equiv.sumEmpty (p ⊕ p) n₀).injective

/-- **The splitting that removes the planes is base-adapted**: the splitting of `H_q ⊕ V` over `V`
along `q`, with `l` the first and `k` the second copy of `q` in `H_q`, for integral `c` and `ε`. -/
theorem isBaseAdapted_removePlanes (q : Type*) [Fintype q] [DecidableEq q]
    (V : FramedHermitianSpace E s₀) :
    IsBaseAdapted ((FramedHermitianSpace.hyperbolic q hc hε).sum V) V
      ((removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).copy
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic]) rfl) := by
  rw [isBaseAdapted_iff, adelicFrames_copy, adelicFrames_removePlanes]
  exact (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic q hc hε hcO hεO).fromBlocks
    (IsOrthoIntegral.one (n := n₀))

/-- **Splitting off hyperbolic planes keeps a splitting base-adapted**: if `D` is a base-adapted
splitting of `V` over `V₀` along `p ⊕ q`, then `D.splitOff` (transported to the Gram matrix of
`H_q ⊕ V₀`) is a base-adapted splitting of `V` over `H_q ⊕ V₀` along `p`, for integral `c` and `ε`.
Composing this transported splitting with the transported plane-removal splitting recovers `D`
(`TauCeti.IsotropicSplitting.splitOff_copy_comp_removePlanes_copy`, following
`TauCeti.IsotropicSplitting.splitOff_comp_removePlanes`); for `e : n₁ ⊕ q ≃ p`, applying this to
`D.reindex e.symm` via `TauCeti.IsotropicSplitting.IsBaseAdapted.reindex` recovers
`D.reindex e.symm`. -/
theorem IsBaseAdapted.splitOff {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)} (hD : IsBaseAdapted V V₀ D) :
    IsBaseAdapted V ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀)
      (D.splitOff.copy rfl
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic])) := by
  rw [isBaseAdapted_iff, adelicFrames_copy, adelicFrames_splitOff hc hε]
  have h := ((isBaseAdapted_iff.mp hD).submatrix (Equiv.refl n)
    ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
      (Equiv.sumAssoc _ _ _)).symm.injective).mul
    ((IsOrthoIntegral.one (n := p ⊕ p)).fromBlocks
      ((FramedHermitianSpace.isOrthoIntegral_frame_hyperbolic q hc hε hcO hεO).fromBlocks
        (IsOrthoIntegral.one (n := n₀))))
  simpa only [Equiv.coe_refl] using h

end TauCeti.IsotropicSplitting
