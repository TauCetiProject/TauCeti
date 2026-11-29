/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Hyperbolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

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

/-- The **adelic frames** `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` of a splitting `D = (k, l, ι)` of a space
`V = (J, x)` over a space `V₀ = (J₀, x₀)`, side by side, assembled from `D.infiniteSplitting` and
`D.finiteSplitting`. -/
def adelicFrames (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) :
    Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E] :=
  (fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι,
    fromCols (fromCols D.finiteSplitting.l D.finiteSplitting.k) D.finiteSplitting.ι)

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
  simp only [adelicFrames, infiniteSplitting_l, infiniteSplitting_k, infiniteSplitting_ι,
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
  simp only [adelicFrames, finiteSplitting_l, finiteSplitting_k, finiteSplitting_ι,
    Matrix.coe_units_inv, Matrix.mul_assoc]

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

/-! ### Shared ring-level frame algebra -/

section RingHelper

variable {R : Type*} [CommRing R]

private def framedCols (f : E →+* R) (x : GL n R) (x₀ : GL n₀ R) (D : IsotropicSplitting A A₀ p) :
    Matrix n ((p ⊕ p) ⊕ n₀) R :=
  fromCols
    (fromCols ((↑x⁻¹ : Matrix n n R) * D.l.map f) ((↑x⁻¹ : Matrix n n R) * D.k.map f))
    ((↑x⁻¹ : Matrix n n R) * D.ι.map f * (x₀ : Matrix n₀ n₀ R))

private theorem framedCols_swap (f : E →+* R) (x : GL n R) (x₀ : GL n₀ R)
    (D : IsotropicSplitting A A₀ p) :
    framedCols f x x₀ D.swap = (framedCols f x x₀ D).submatrix id (Sum.map Sum.swap id) := by
  funext i j
  rcases j with (j | j) | j <;> simp [framedCols]

private theorem framedCols_reindex {p' : Type*} [Fintype p'] [DecidableEq p'] (f : E →+* R)
    (x : GL n R) (x₀ : GL n₀ R) (D : IsotropicSplitting A A₀ p) (e : p ≃ p') :
    framedCols f x x₀ (D.reindex e) =
      (framedCols f x x₀ D).submatrix id
        (Equiv.sumCongr (Equiv.sumCongr e.symm e.symm) (Equiv.refl n₀)) := by
  ext i ((j | j) | j) : 2 <;> simp [framedCols, Matrix.mul_apply]

private theorem framedCols_comp (f : E →+* R) (x : GL n R) (x₁ : GL n₁ R) (x₀ : GL n₀ R)
    (D₁ : IsotropicSplitting A A₁ p) (D₂ : IsotropicSplitting A₁ A₀ q) :
    framedCols f x x₀ (D₁.comp D₂) =
      (framedCols f x x₁ D₁ * fromBlocks 1 0 0 (framedCols f x₁ x₀ D₂)).submatrix id
        ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
          (Equiv.sumAssoc _ _ _)) := by
  have hmul :
      framedCols f x x₁ D₁ * fromBlocks 1 0 0 (framedCols f x₁ x₀ D₂) =
        fromCols
          (fromCols ((↑x⁻¹ : Matrix n n R) * D₁.l.map f) ((↑x⁻¹ : Matrix n n R) * D₁.k.map f))
          (fromCols
            (fromCols ((↑x⁻¹ : Matrix n n R) * (D₁.ι.map f * D₂.l.map f))
              ((↑x⁻¹ : Matrix n n R) * (D₁.ι.map f * D₂.k.map f)))
            ((↑x⁻¹ : Matrix n n R) * (D₁.ι.map f * (D₂.ι.map f * (x₀ : Matrix n₀ n₀ R))))) := by
    simp only [framedCols, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
      zero_add, mul_fromCols, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc x₁.val, Units.mul_inv, Matrix.one_mul]
  rw [hmul]
  funext i j
  rcases j with ((a | b) | (a | b)) | c <;>
    simp [framedCols, fromCols_map, mul_fromCols, Matrix.map_mul, Matrix.mul_assoc]

private theorem framedCols_hyperbolic [IsEmpty n₀] (f : E →+* R) (x : GL (p ⊕ p) R) (x₀ : GL n₀ R)
    (A₀ : Matrix n₀ n₀ E) :
    framedCols f x x₀ (IsotropicSplitting.hyperbolic p A₀) =
      (↑x⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀) := by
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
  · simpa [framedCols] using congr_fun₂ hmul i j
  · exact isEmptyElim j

private theorem framedCols_removePlanes (f : E →+* R) (xH : GL (q ⊕ q) R) (x : GL n₀ R)
    (hA₀ : A₀.IsHermitian) (hu : IsUnit A₀) :
    framedCols f (fromBlocksGL (xH, x)) x (removePlanes (R := E) q hA₀ hu) =
      fromBlocks (↑xH⁻¹ : Matrix (q ⊕ q) (q ⊕ q) R) 0 0 1 := by
  have hinv : (↑(fromBlocksGL (xH, x))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) =
      fromBlocks (↑xH⁻¹ : Matrix (q ⊕ q) (q ⊕ q) R) 0 0 (↑x⁻¹ : Matrix n₀ n₀ R) := by
    rw [← map_inv, Prod.inv_mk, coe_fromBlocksGL]
  have h1 : fromCols ((removePlanes (R := E) q hA₀ hu).l.map f)
      ((removePlanes (R := E) q hA₀ hu).k.map f) = fromRows (1 : Matrix (q ⊕ q) (q ⊕ q) R) 0 := by
    rw [removePlanes_l, removePlanes_k, fromRows_map, fromRows_map, fromRows_map, fromRows_map,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
    ext ((i | i) | i) (j | j) : 2 <;> simp [Matrix.one_apply]
  have hlk : fromCols ((↑(fromBlocksGL (xH, x))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) *
        (removePlanes (R := E) q hA₀ hu).l.map f)
      ((↑(fromBlocksGL (xH, x))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) *
        (removePlanes (R := E) q hA₀ hu).k.map f) =
      fromRows (↑xH⁻¹ : Matrix (q ⊕ q) (q ⊕ q) R) 0 := by
    rw [← mul_fromCols, h1, hinv, fromBlocks_mul_fromRows]
    simp
  have hι : (↑(fromBlocksGL (xH, x))⁻¹ : Matrix ((q ⊕ q) ⊕ n₀) ((q ⊕ q) ⊕ n₀) R) *
      (removePlanes (R := E) q hA₀ hu).ι.map f * (x : Matrix n₀ n₀ R) = fromRows 0 1 := by
    rw [hinv, removePlanes_ι, fromRows_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Units.inv_mul]
  rw [framedCols, hlk, hι, fromCols_fromRows_eq_fromBlocks]

private theorem framedCols_splitOff (f : E →+* R) (x : GL n R) (xH : GL (q ⊕ q) R) (x₀ : GL n₀ R)
    (D : IsotropicSplitting A A₀ (p ⊕ q)) :
    framedCols f x (fromBlocksGL (xH, x₀)) D.splitOff =
      (framedCols f x x₀ D).submatrix id
          ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
            (Equiv.sumAssoc _ _ _)).symm *
        fromBlocks 1 0 0 (fromBlocks (xH : Matrix (q ⊕ q) (q ⊕ q) R) 0 0 1) := by
  let σ := ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
    (Equiv.sumAssoc _ _ _)).symm
  have hsplit : (framedCols f x x₀ D).submatrix id σ =
      fromCols
        (fromCols ((↑x⁻¹ : Matrix n n R) * D.splitOff.l.map f)
          ((↑x⁻¹ : Matrix n n R) * D.splitOff.k.map f))
        (fromCols
          (fromCols ((↑x⁻¹ : Matrix n n R) * (D.l.submatrix id Sum.inr).map f)
            ((↑x⁻¹ : Matrix n n R) * (D.k.submatrix id Sum.inr).map f))
          ((↑x⁻¹ : Matrix n n R) * D.ι.map f * (x₀ : Matrix n₀ n₀ R))) := by
    ext i ((j | j) | ((j | j) | j)) : 2 <;> simp [framedCols, σ, Matrix.mul_apply]
  rw [hsplit]
  simp only [framedCols, splitOff_ι, fromCols_map, mul_fromCols, coe_fromBlocksGL,
    fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]

end RingHelper

/-! ### Exchanging the frames -/

/-- The adelic frames of `D.swap` are those of `D` with the two frame blocks exchanged. -/
theorem adelicFrames_swap (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram p) :
    adelicFrames V V₀ D.swap =
      ((adelicFrames V V₀ D).1.submatrix id (Sum.map Sum.swap id),
        (adelicFrames V V₀ D).2.submatrix id (Sum.map Sum.swap id)) :=
  Prod.ext
    (by simpa only [adelicFrames_fst, framedCols] using
      framedCols_swap (algebraMap E _) V.frame.1 V₀.frame.1 D)
    (by simpa only [adelicFrames_snd, framedCols] using
      framedCols_swap (algebraMap E _) V.frame.2 V₀.frame.2 D)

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
  Prod.ext
    (by simpa only [adelicFrames_fst, framedCols] using
      framedCols_reindex (algebraMap E _) V.frame.1 V₀.frame.1 D e)
    (by simpa only [adelicFrames_snd, framedCols] using
      framedCols_reindex (algebraMap E _) V.frame.2 V₀.frame.2 D e)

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
    (V₀ : FramedHermitianSpace E s₀) (D₁ : IsotropicSplitting V.gram V₁.gram p)
    (D₂ : IsotropicSplitting V₁.gram V₀.gram q) :
    adelicFrames V V₀ (D₁.comp D₂) =
      let σ := (Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
        (Equiv.sumAssoc _ _ _)
      (((adelicFrames V V₁ D₁).1 * fromBlocks 1 0 0 (adelicFrames V₁ V₀ D₂).1).submatrix id σ,
        ((adelicFrames V V₁ D₁).2 *
          fromBlocks 1 0 0 (adelicFrames V₁ V₀ D₂).2).submatrix id σ) :=
  Prod.ext
    (by simpa only [adelicFrames_fst, framedCols] using
      framedCols_comp (algebraMap E _) V.frame.1 V₁.frame.1 V₀.frame.1 D₁ D₂)
    (by simpa only [adelicFrames_snd, framedCols] using
      framedCols_comp (algebraMap E _) V.frame.2 V₁.frame.2 V₀.frame.2 D₁ D₂)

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
        ((IsotropicSplitting.hyperbolic p V₀.gram).copy
          (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) =
      ((↑(FramedHermitianSpace.hyperbolic p hc hε).frame.1⁻¹ :
          Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀),
        (↑(FramedHermitianSpace.hyperbolic p hc hε).frame.2⁻¹ :
          Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]).submatrix id (Equiv.sumEmpty (p ⊕ p) n₀)) :=
  Prod.ext
    (by
      rw [adelicFrames_fst]
      simpa only [framedCols, copy_l, copy_k, copy_ι] using
        framedCols_hyperbolic (algebraMap E _)
          (FramedHermitianSpace.hyperbolic p hc hε).frame.1 V₀.frame.1 V₀.gram)
    (by
      rw [adelicFrames_snd]
      simpa only [framedCols, copy_l, copy_k, copy_ι] using
        framedCols_hyperbolic (algebraMap E _)
          (FramedHermitianSpace.hyperbolic p hc hε).frame.2 V₀.frame.2 V₀.gram)

/-- The adelic frames of the splitting that removes `q` hyperbolic planes from `H_q ⊕ V` are the
block sum of the inverse frame of `H_q` and `1`. -/
theorem adelicFrames_removePlanes (q : Type*) [Fintype q] [DecidableEq q]
    (V : FramedHermitianSpace E s₀) :
    adelicFrames ((FramedHermitianSpace.hyperbolic q hc hε).sum V) V
        ((removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).copy
          (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic]) rfl) =
      (fromBlocks (↑(FramedHermitianSpace.hyperbolic q hc hε).frame.1⁻¹ :
          Matrix (q ⊕ q) (q ⊕ q) (InfiniteAdeleRing E)) 0 0 1,
        fromBlocks (↑(FramedHermitianSpace.hyperbolic q hc hε).frame.2⁻¹ :
          Matrix (q ⊕ q) (q ⊕ q) 𝔸ᶠ[E]) 0 0 1) :=
  Prod.ext
    (by
      rw [adelicFrames_fst, FramedHermitianSpace.frame_sum]
      simpa only [framedCols, copy_l, copy_k, copy_ι] using
        framedCols_removePlanes (algebraMap E _)
          (FramedHermitianSpace.hyperbolic q hc hε).frame.1 V.frame.1
          V.isHermitian_gram V.isUnit_gram)
    (by
      rw [adelicFrames_snd, FramedHermitianSpace.frame_sum]
      simpa only [framedCols, copy_l, copy_k, copy_ι] using
        framedCols_removePlanes (algebraMap E _)
          (FramedHermitianSpace.hyperbolic q hc hε).frame.2 V.frame.2
          V.isHermitian_gram V.isUnit_gram)

/-- The adelic frames of `D.splitOff` over `H_q ⊕ V₀` are obtained from those of `D` by permuting
the columns and right-multiplying by the block sum of `1`, the frame of `H_q`, and `1`. -/
theorem adelicFrames_splitOff (V : FramedHermitianSpace E s) (V₀ : FramedHermitianSpace E s₀)
    (D : IsotropicSplitting V.gram V₀.gram (p ⊕ q)) :
    adelicFrames V ((FramedHermitianSpace.hyperbolic q hc hε).sum V₀)
        (D.splitOff.copy rfl
          (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic])) =
      let σ := ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
        (Equiv.sumAssoc _ _ _)).symm
      ((adelicFrames V V₀ D).1.submatrix id σ *
          fromBlocks 1 0 0
            (fromBlocks ((FramedHermitianSpace.hyperbolic q hc hε).frame.1 :
              Matrix (q ⊕ q) (q ⊕ q) (InfiniteAdeleRing E)) 0 0 1),
        (adelicFrames V V₀ D).2.submatrix id σ *
          fromBlocks 1 0 0
            (fromBlocks ((FramedHermitianSpace.hyperbolic q hc hε).frame.2 :
              Matrix (q ⊕ q) (q ⊕ q) 𝔸ᶠ[E]) 0 0 1)) :=
  Prod.ext
    (by
      rw [adelicFrames_fst, adelicFrames_fst, FramedHermitianSpace.frame_sum]
      simpa only [framedCols, copy_l, copy_k, copy_ι] using
        framedCols_splitOff (algebraMap E _) V.frame.1
          (FramedHermitianSpace.hyperbolic q hc hε).frame.1 V₀.frame.1 D)
    (by
      rw [adelicFrames_snd, adelicFrames_snd, FramedHermitianSpace.frame_sum]
      simpa only [framedCols, copy_l, copy_k, copy_ι] using
        framedCols_splitOff (algebraMap E _) V.frame.2
          (FramedHermitianSpace.hyperbolic q hc hε).frame.2 V₀.frame.2 D)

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
  rw [isBaseAdapted_iff, adelicFrames_hyperbolic]
  exact (FramedHermitianSpace.isOrthoIntegral_inv_frame_hyperbolic p hc hε hcO hεO).submatrix
    (Equiv.refl _) (Equiv.sumEmpty (p ⊕ p) n₀).injective

/-- **The splitting that removes the planes is base-adapted**: the splitting of `H_q ⊕ V` over `V`
along `q`, with `l` the first and `k` the second copy of `q` in `H_q`, for integral `c` and `ε`. -/
theorem isBaseAdapted_removePlanes (q : Type*) [Fintype q] [DecidableEq q]
    (V : FramedHermitianSpace E s₀) :
    IsBaseAdapted ((FramedHermitianSpace.hyperbolic q hc hε).sum V) V
      ((removePlanes (R := E) q V.isHermitian_gram V.isUnit_gram).copy
        (by rw [FramedHermitianSpace.gram_sum, FramedHermitianSpace.gram_hyperbolic]) rfl) := by
  rw [isBaseAdapted_iff, adelicFrames_removePlanes]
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
  rw [isBaseAdapted_iff, adelicFrames_splitOff hc hε]
  have h := ((isBaseAdapted_iff.mp hD).submatrix (Equiv.refl n)
    ((Equiv.sumCongr (Equiv.sumSumSumComm p q p q) (Equiv.refl n₀)).trans
      (Equiv.sumAssoc _ _ _)).symm.injective).mul
    ((IsOrthoIntegral.one (n := p ⊕ p)).fromBlocks
      ((FramedHermitianSpace.isOrthoIntegral_frame_hyperbolic q hc hε hcO hεO).fromBlocks
        (IsOrthoIntegral.one (n := n₀))))
  simpa only [Equiv.coe_refl] using h

end TauCeti.IsotropicSplitting
