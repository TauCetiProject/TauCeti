/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralWitt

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
points whose finite part is block diagonal.

## Main results

* `TauCeti.exists_mem_integralAdelicUnitaryGroup_toCols₁_eq`: orthonormal integral columns are the
  first columns of an element of `K₀`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_eq_fromBlocksGL_mul_iff`: the criterion in `G_f`.
* `TauCeti.adelicUnitaryGroup.exists_finitePart_eq_sumHom_mul_iff`: the criterion for the finite
  part of a point of the adelic unitary group `G(s ⊕ s′)` and the block-diagonal embedding of
  `G(s) × G(s′)`.

## References

Adapted from `New.Exchange.exists_blockSumOne_mul_mem_stdLevel` in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There only the
implication from integral columns is stated, for a matrix `a = Y k` with `k ∈ GL_m(Ô)`; here it is
an equivalence, and the first block of the block-diagonal point is `a` itself.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing MatrixGroups

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ζ₄ ζ₇ : E}

/-- **Orthonormal integral columns are first columns of `K₀`.** Let the CM field `E` contain a
primitive fourth and a primitive seventh root of unity. If `Z` is a matrix of `m` columns over the
finite adeles with entries in `Ô` and `Zᴴ * Z = 1`, then some `k` in the integral subgroup `K₀` of
the finite adelic unitary group of rank `m + n` has `Z` as its first block of columns. -/
theorem exists_mem_integralAdelicUnitaryGroup_toCols₁_eq (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {Z : Matrix (ι ⊕ κ) ι 𝔸ᶠ[E]}
    (hZ : ∀ i j, Z i j ∈ integralAdeles (𝓞 E) E) (hZZ : Zᴴ * Z = 1) :
    ∃ k ∈ integralAdelicUnitaryGroup E (ι ⊕ κ),
      (((k : finiteAdelicUnitaryGroup E (ι ⊕ κ)) : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
        Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₁ = Z := by
  set X : Matrix (ι ⊕ κ) ι 𝔸ᶠ[E] := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₁ with hX_def
  have hX (i : ι ⊕ κ) (j : ι) : X i j ∈ integralAdeles (𝓞 E) E := by
    rw [hX_def, toCols₁_apply, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have hXX : Xᴴ * X = 1 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp [hX_def, Matrix.mul_apply, Matrix.one_apply]
    · simp [hX_def, Matrix.mul_apply, Matrix.one_apply, hij, hij.symm]
  obtain ⟨k, hk, hkZ⟩ := exists_mem_integralAdelicUnitaryGroup_mul_eq_of_forall_mem h₄ h₇ hX hZ
    (fun j i ↦ star_mem_integralAdeles_iff.2 (hX i j))
    (fun j i ↦ star_mem_integralAdeles_iff.2 (hZ i j)) hXX hZZ (hXX.trans hZZ.symm)
  exact ⟨k, hk, by rw [← hkZ, hX_def, ← toCols₁_mul, Matrix.mul_one]⟩

/-- **Block-diagonal points modulo `K₀`.** Let the CM field `E` contain a primitive fourth and a
primitive seventh root of unity. A finite adelic unitary matrix `g` of rank `m + n` is of the form
`diag(a, d) k` with `d` unitary and `k ∈ K₀` if and only if the columns `g⁻¹ (a; 0)` are integral.

If `g = diag(a, d) k`, these columns are the first `m` columns of `k⁻¹`. Conversely, they are
orthonormal, so by Witt's theorem over the integral finite adeles they are the first `m` columns of
some `k ∈ K₀`. Then `diag(a, 1)⁻¹ g k` fixes the first `m` basis vectors, so it is `diag(1, d)`. -/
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
    rw [hg, h_cols d, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (fromRows 1 0), Units.inv_mul, Matrix.one_mul]
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · intro hZ
    set Z : Matrix (ι ⊕ κ) ι 𝔸ᶠ[E] :=
      (((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹ : GL (ι ⊕ κ) 𝔸ᶠ[E]) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) *
        fromRows ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) (0 : Matrix κ ι 𝔸ᶠ[E]) with hZ_def
    -- The columns `Z` are orthonormal, like the first columns of `1`.
    have hg : ((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹.val : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E])ᴴ *
        ((g : GL (ι ⊕ κ) 𝔸ᶠ[E])⁻¹.val : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]) = 1 :=
      mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (inv_mem g.property))
    have ha : ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])ᴴ * ((a : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) = 1 :=
      mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 a.property)
    have hZZ : Zᴴ * Z = 1 := by
      rw [hZ_def, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (fromRows _ _),
        hg, Matrix.one_mul]
      simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, ha]
    -- Witt's theorem over `Ô`: some `k ∈ K₀` has first columns `Z`.
    obtain ⟨k, hk, hkZ⟩ := exists_mem_integralAdelicUnitaryGroup_toCols₁_eq h₄ h₇ hZ hZZ
    -- So `u = diag(a, 1)⁻¹ g k` has the first columns of `1`, and is `diag(1, d)`.
    let u : GL (ι ⊕ κ) 𝔸ᶠ[E] :=
      (fromBlocksGL ((a : GL ι 𝔸ᶠ[E]), (1 : GL κ 𝔸ᶠ[E])))⁻¹ *
        ((g : GL (ι ⊕ κ) 𝔸ᶠ[E]) * (k : GL (ι ⊕ κ) 𝔸ᶠ[E]))
    have hu : u ∈ unitaryGroupOf (fromBlocks (1 : Matrix ι ι 𝔸ᶠ[E]) 0 0 (1 : Matrix κ κ 𝔸ᶠ[E])) :=
      mul_mem (inv_mem (fromBlocksGL_mem_unitaryGroupOf_iff.2
        ⟨unitaryGroupOf_one.ge a.property, one_mem _⟩))
        (by rw [fromBlocks_one]; exact unitaryGroupOf_one.ge (g * k).property)
    have hu_cols : (u : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝔸ᶠ[E]).toCols₁ = fromRows 1 0 := by
      rw [Units.val_mul, Units.val_mul, toCols₁_mul, toCols₁_mul, hkZ, hZ_def,
        ← Matrix.mul_assoc (g : GL (ι ⊕ κ) 𝔸ᶠ[E]).val, Units.mul_inv, Matrix.one_mul, h_cols 1,
        ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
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

end TauCeti
