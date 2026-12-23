/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralWitt
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.AdeleMatrix

/-!
# Block-diagonal points of an orthogonal sum modulo the integral subgroup

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, `Ô` its
integral finite adeles and `K₀` the integral subgroup of the finite adelic unitary group `G_f` of
rank `m + n`. For `g ∈ G_f` and a unitary matrix `a` of rank `m`, this file shows that `g` lies in
`diag(a, d) K₀` for some unitary `d` of rank `n` if and only if the `m` columns `g⁻¹ (a; 0)` have
entries in `Ô`.

For the local data of the theta correspondence, the terms of the theta kernel of an orthogonal sum
`V ⊕ V′` that belong to the summand `V` vanish unless the finite part of such a matrix `g⁻¹ (a; 0)`
is integral. By the criterion, if the datum is fixed by `K₀`, the remaining values are those at
points whose finite part is block diagonal. Similarly, if the right columns of `h⁻¹` are integral
for a point `h` of `G(s ⊕ s′)`, then `diag(u, 1) h` has integral finite part for some `u ∈ G(s)`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.exists_eq_fromBlocksGL_mul_iff`: the criterion in `G_f`.
* `TauCeti.adelicUnitaryGroup.exists_finitePart_eq_sumHom_mul_iff`: the criterion for the finite
  part of a point of the adelic unitary group `G(s ⊕ s′)` and the block-diagonal embedding of
  `G(s) × G(s′)`.
* `TauCeti.adelicUnitaryGroup.exists_finitePart_sumHom_mul_mem`: if the right columns of `h⁻¹` are
  integral, `diag(u, 1) h` has integral finite part for some `u`.

## References

Adapted from `New.Exchange.exists_blockSumOne_mul_mem_stdLevel` in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There only the
implication from integral columns is stated, for a matrix `a = Y k` with `k ∈ GL_m(Ô)`; here it is
an equivalence, and the first block of the block-diagonal point is `a` itself.

The statement on the right columns is adapted from `New.SiegelWeil.exists_movedFrame_eq` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the same repository and commit. There the spaces are
definite standard spaces; here the signs are arbitrary.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing MatrixGroups

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ζ₄ ζ₇ : E}

/-- For unitary matrices `g` and `a`, the columns `g⁻¹ (a; 0)` are orthonormal. -/
private theorem conjTranspose_mul_self_inv_mul_fromRows_eq_one
    (g : finiteAdelicUnitaryGroup E (ι ⊕ κ)) (a : finiteAdelicUnitaryGroup E ι) :
    (((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹.val : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
        fromRows ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E]))ᴴ *
      (((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹.val : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
        fromRows ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E])) = 1 := by
  have hg : ((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹.val : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E])ᴴ *
      ((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹.val : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) = 1 :=
    mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (inv_mem g.property))
  have ha : ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])ᴴ * ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) = 1 :=
    mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 a.property)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (fromRows _ _), hg,
    Matrix.one_mul]
  simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, ha]

/-- **Block-diagonal points modulo `K₀`.** Let the CM field `E` contain a primitive fourth and a
primitive seventh root of unity. A finite adelic unitary matrix `g` of rank `m + n` is of the form
`diag(a, d) k` with `d` unitary and `k ∈ K₀` if and only if the columns `g⁻¹ (a; 0)` are
integral. -/
theorem finiteAdelicUnitaryGroup.exists_eq_fromBlocksGL_mul_iff (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (g : finiteAdelicUnitaryGroup E (ι ⊕ κ))
    (a : finiteAdelicUnitaryGroup E ι) :
    (∃ d : finiteAdelicUnitaryGroup E κ, ∃ k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ),
        (g : GL (ι ⊕ κ) 𝔸ᶠ[E]) = fromBlocksGL ((a : GL ι 𝔸ᶠ[E]), (d : GL κ 𝔸ᶠ[E])) * k) ↔
      ∀ (i : ι ⊕ κ) (j : ι),
        ((((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
          fromRows ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E])) i j ∈
            integralAdeles (𝓞 E) E := by
  -- `(a; 0)` is the first block of columns of `diag(a, d)`.
  have h_cols (d : GL κ 𝔸ᶠ[E]) :
      fromRows ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E]) =
        (fromBlocksGL ((a : GL ι 𝔸ᶠ[E]), d) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) * fromRows 1 0 := by
    simp [fromBlocks_mul_fromRows]
  constructor
  · rintro ⟨d, k, hk, hg⟩ i j
    have h := mem_integralAdelicUnitaryGroup_iff.1 (inv_mem hk) i (Sum.inl j)
    -- `g⁻¹ (a; 0)` is the first block of columns of `g⁻¹ diag(a, d) = k⁻¹`.
    have h_inv : (g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ * fromBlocksGL ((a : GL ι 𝔸ᶠ[E]), (d : GL κ 𝔸ᶠ[E])) =
        (k : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ := by
      rw [hg, _root_.mul_inv_rev, inv_mul_cancel_right]
    rw [h_cols d, ← Matrix.mul_assoc, ← Units.val_mul, h_inv]
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · intro hZ
    set Z : Matrix (ι ⊕ κ) ι 𝔸ᶠ[E] :=
      (((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
        fromRows ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E]) with hZ_def
    -- Witt's theorem over `Ô`: some `k ∈ K₀` has first columns `Z`.
    obtain ⟨k, hk, hkZ⟩ := exists_mem_integralAdelicUnitaryGroup_toCols₁_eq h₄ h₇ hZ
      (conjTranspose_mul_self_inv_mul_fromRows_eq_one g a)
    -- So `u = diag(a, 1)⁻¹ g k` has the first columns of `1`, and is `diag(1, d)`.
    let u : GL (ι ⊕ κ) 𝔸ᶠ[E] :=
      (fromBlocksGL ((a : GL ι 𝔸ᶠ[E]), (1 : GL κ 𝔸ᶠ[E])))⁻¹ *
        ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) * (k : GL (ι ⊕ κ) 𝔸ᶠ[E]))
    have hu : u ∈ unitaryGroupOf (fromBlocks (1 : Matrix ι ι 𝔸ᶠ[E]) 0 0 (1 : Matrix κ κ 𝔸ᶠ[E])) :=
      mul_mem (inv_mem (fromBlocksGL_mem_unitaryGroupOf_iff.2
        ⟨unitaryGroupOf_one.ge a.property, one_mem _⟩))
        (by rw [fromBlocks_one]; exact unitaryGroupOf_one.ge (g * k).property)
    have hu_cols : (u : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₁ = fromRows 1 0 := by
      -- The first columns of `g k` are `g Z = (a; 0)`, which are also those of `diag(a, 1)`.
      have h_gk : ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) * (k : GL (ι ⊕ κ) 𝔸ᶠ[E])).val.toCols₁ =
          fromRows ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E]) := by
        simp only [Units.val_mul, toCols₁_mul, hkZ, hZ_def, ← Matrix.mul_assoc, Units.mul_inv,
          Matrix.one_mul]
      rw [Units.val_mul, toCols₁_mul, h_gk, h_cols 1]
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    obtain ⟨d, hd⟩ := (unitaryGroupOf.mem_range_fromBlocksInr_iff isRegular_one.left
      (g := ⟨u, hu⟩)).2 hu_cols
    refine ⟨⟨d, unitaryGroupOf_one.le d.property⟩, k⁻¹, inv_mem hk, ?_⟩
    have h_mul : ((a : GL ι 𝔸ᶠ[E]), (d : GL κ 𝔸ᶠ[E])) =
        ((a : GL ι 𝔸ᶠ[E]), (1 : GL κ 𝔸ᶠ[E])) * ((1 : GL ι 𝔸ᶠ[E]), (d : GL κ 𝔸ᶠ[E])) := by simp
    rw [h_mul, map_mul, ← unitaryGroupOf.coe_fromBlocksInr, hd, Subgroup.coe_inv,
      mul_inv_cancel_left, mul_inv_cancel_right]

/-- **Block-diagonal points of `G(s ⊕ s′)` modulo `K₀`.** Let the CM field `E` contain a primitive
fourth and a primitive seventh root of unity, and let `g ∈ G(s ⊕ s′)` and `a ∈ G(s)` be adelic
points. The finite part of `g` is that of `diag(a, d)` times an element of `K₀`, for some
`d ∈ G(s′)`, if and only if the finite part of the columns `g⁻¹ (a; 0)` is integral. -/
theorem adelicUnitaryGroup.exists_finitePart_eq_sumHom_mul_iff {s : ι → ℤˣ} {s' : κ → ℤˣ}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (g : adelicUnitaryGroup E (Sum.elim s s')) (a : adelicUnitaryGroup E s) :
    (∃ d : adelicUnitaryGroup E s', ∃ k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ),
        finitePart E _ g = finitePart E _ (sumHom E s s' (a, d)) * k) ↔
      ∀ (i : ι ⊕ κ) (j : ι),
        ((((g : GL (ι ⊕ κ) (InfiniteAdeleRing E) × GL (ι ⊕ κ) 𝔸ᶠ[E]).2⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
            Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
          fromRows ((a : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E])
            (0 : Matrix κ ι 𝔸ᶠ[E])) i j ∈ integralAdeles (𝓞 E) E := by
  have h := finiteAdelicUnitaryGroup.exists_eq_fromBlocksGL_mul_iff h₄ h₇ (finitePart E _ g)
    (finitePart E _ a)
  simp only [coe_finitePart] at h
  rw [← h]
  constructor
  · rintro ⟨d, k, hk, hg⟩
    exact ⟨finitePart E _ d, k, hk, by simpa using congrArg Subtype.val hg⟩
  · rintro ⟨d, k, hk, hg⟩
    exact ⟨ofFinite E s' d, k, hk, Subtype.ext (by simpa using hg)⟩

/-- **Integral right columns.** Let `E` contain a primitive fourth and a primitive seventh root of
unity. If the finite parts of the right columns of `h⁻¹` are integral, then `diag(u, 1) h` has
integral finite part for some `u ∈ G(s)`. -/
theorem adelicUnitaryGroup.exists_finitePart_sumHom_mul_mem {s : ι → ℤˣ} {s' : κ → ℤˣ}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (h : adelicUnitaryGroup E (Sum.elim s s'))
    (hh : ∀ i j, (toAdeleMatrix E _ h⁻¹ i (Sum.inr j)).2 ∈ integralAdeles (𝓞 E) E) :
    ∃ u : adelicUnitaryGroup E s,
      finitePart E _ (sumHom E s s' (u, 1) * h) ∈ integralAdelicUnitaryGroup E (ι ⊕ κ) := by
  let g := finitePart E _ h⁻¹
  let Z : Matrix (ι ⊕ κ) κ 𝔸ᶠ[E] := ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₂
  have hZ (i : ι ⊕ κ) (j : κ) : Z i j ∈ integralAdeles (𝓞 E) E := by
    simpa [Z, g] using hh i j
  have hZZ : Zᴴ * Z = 1 := by
    have hg : ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E])ᴴ *
        ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) = 1 :=
      mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property)
    refine Matrix.ext fun i j ↦ ?_
    simpa [Z, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hg (Sum.inr i) (Sum.inr j)
  -- By Witt's theorem over `Ô`, `Z` is the right block of columns of an integral `k`.
  obtain ⟨k, hk, hkZ⟩ := exists_mem_integralAdelicUnitaryGroup_toCols₂_eq h₄ h₇ hZ hZZ
  -- `a` has the real part of `h⁻¹` and the finite part `k`, hence the same right columns.
  let a := h⁻¹ * ofFinite E _ (g⁻¹ * k)
  have ha : finitePart E _ a = k := by simp [a, g]
  have h_cols : (toAdeleMatrix E _ h⁻¹).toCols₂ = (toAdeleMatrix E _ a).toCols₂ := by
    refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
    · simp only [toCols₂_apply, fst_toAdeleMatrix_apply]
      simp [a]
    · have := congrFun₂ hkZ i j
      rw [← ha] at this
      simpa [Z, g] using this.symm
  obtain ⟨u, hu⟩ := (toCols₂_toAdeleMatrix_eq_iff_exists_inv_mul_eq_sumHom _ _).1 h_cols
  refine ⟨u⁻¹, ?_⟩
  have : sumHom E s s' (u⁻¹, 1) * h = a⁻¹ := by
    rw [show ((u⁻¹, 1) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') = (u, 1)⁻¹ by simp,
      map_inv, ← hu]
    group
  rw [this, map_inv, ha]
  exact inv_mem hk

end TauCeti

section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

section Integral

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ζ₄ ζ₇ : E}

/-- If the columns `H⁻¹ (Y k; 0)` are integral, for `Y` unitary and `k ∈ GL_ι(Ô)`, then some
block diagonal `diag(u₁, u₂)` moves `H` into `K₀`. -/
theorem finiteAdelicUnitaryGroup.exists_sumHom_mul_mem_of_integral (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (H : finiteAdelicUnitaryGroup E (ι ⊕ κ))
    (Y : finiteAdelicUnitaryGroup E ι) {k : GL ι 𝔸ᶠ[E]}
    (hk : k ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range)
    (hH : ∀ i j, ((((H : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
        Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
        fromRows (((Y : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * (k : Matrix ι ι 𝔸ᶠ[E]))
          (0 : Matrix κ ι 𝔸ᶠ[E])) i j ∈ integralAdeles (𝓞 E) E) :
    ∃ u₀ : finiteAdelicUnitaryGroup E ι × finiteAdelicUnitaryGroup E κ,
      finiteAdelicUnitaryGroup.sumHom E ι κ u₀ * H ∈ integralAdelicUnitaryGroup E (ι ⊕ κ) := by
  obtain ⟨k', rfl⟩ := hk
  -- the columns `H⁻¹ (Y; 0)` are those of `H⁻¹ (Y k; 0)` times `k⁻¹`
  have h_cols : ∀ i j, ((((H : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
      Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
        fromRows ((Y : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E])) i j ∈
          integralAdeles (𝓞 E) E := by
    intro i j
    have h_eq : (((H : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
        Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
        fromRows ((Y : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E]) =
          ((((H : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
            fromRows (((Y : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
              ((FiniteAdeleRing.integralGL E ι k' : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]))
              (0 : Matrix κ ι 𝔸ᶠ[E])) *
            ((((FiniteAdeleRing.integralGL E ι k')⁻¹ : GL ι 𝔸ᶠ[E])) : Matrix ι ι 𝔸ᶠ[E]) := by
      rw [Matrix.mul_assoc, fromRows_mul, Matrix.zero_mul, Matrix.mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [h_eq, Matrix.mul_apply]
    exact Subalgebra.sum_mem _ fun l _ ↦ Subalgebra.mul_mem _ (hH i l)
      (by rw [FiniteAdeleRing.integralGL_inv_apply]; exact SetLike.coe_mem _)
  obtain ⟨d, k₀, hk₀, hH_eq⟩ :=
    (finiteAdelicUnitaryGroup.exists_eq_fromBlocksGL_mul_iff h₄ h₇ H Y).2 h_cols
  refine ⟨(Y⁻¹, d⁻¹), ?_⟩
  have h_mul : finiteAdelicUnitaryGroup.sumHom E ι κ (Y⁻¹, d⁻¹) * H = k₀ := by
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, finiteAdelicUnitaryGroup.coe_sumHom, hH_eq, ← mul_assoc,
      ← map_mul]
    simp only [InvMemClass.coe_inv, Prod.mk_mul_mk, inv_mul_cancel, mul_eq_right]
    rw [← Prod.one_eq_mk, map_one]
  exact h_mul ▸ hk₀

end Integral

end TauCeti

end
