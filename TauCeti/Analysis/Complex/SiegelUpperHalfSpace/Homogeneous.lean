/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
public import TauCeti.LinearAlgebra.Matrix.Realify
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary

/-!
# The Siegel upper half space as a homogeneous space of `Sp_{2g}(ℝ)`

The real symplectic group `Sp_{2g}(ℝ) = TauCeti.GLSymplectic (Fin g) ℝ` acts on the Siegel upper
half space `H_g` (`TauCeti.SiegelUpperHalfSpace g`) through its inclusion in `GSp⁺_{2g}(ℝ)`. This
file shows that the action is transitive and computes the stabilizer of the base point `i·1`
(`TauCeti.SiegelUpperHalfSpace.basePoint`), so that `H_g ≅ Sp_{2g}(ℝ) / U(g)`.

*Transitivity.* Write `Ω ∈ H_g` as `Ω = X + i Y` with `X`, `Y` real symmetric and `Y` positive
definite, and factor `Y = C Cᵀ` with `C` invertible. The Levi element `m(C) = diag(C, C⁻ᵀ)` sends
`i·1` to `C (i·1) Cᵀ = i Y`, and the translation `[[1, X], [0, 1]]` then sends `i Y` to
`X + i Y = Ω` (`TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq`). Hence both
`Sp_{2g}(ℝ)` and `GSp⁺_{2g}(ℝ)` act pretransitively.

*The stabilizer.* A real block matrix `M = [[A, B], [C, D]]` with `C i + D` invertible fixes `i·1`
exactly when `A i + B = i (C i + D)`, that is when `D = A` and `C = -B`
(`TauCeti.siegelAction_I_smul_one_eq_iff`). The automorphy factor at the base point is
`j(M, i·1) = C i + D`, whose realification `x + i y ↦ (x, y)` (`Matrix.realify`) is
`[[D, -C], [C, D]]` (`TauCeti.realify_siegelFactor_I_smul_one`). So an element `k` of the
stabilizer is the realification of `j(k, i·1) = A - i B`, and the symplectic condition on `k`
is the unitarity of `j(k, i·1)` (`Matrix.realify_mem_symplecticGroup_iff`). This gives the group
isomorphism `k ↦ j(k, i·1)` from the stabilizer of `i·1` in `Sp_{2g}(ℝ)` onto the unitary group
`U(g)`, with inverse the realification
(`TauCeti.SiegelUpperHalfSpace.stabilizerBasePointEquiv`). Inside `GL_{2g}(ℝ)` the stabilizer is
therefore the group `Sp_{2g}(ℝ) ∩ O(2g)` of orthogonal symplectic matrices
(`TauCeti.SiegelUpperHalfSpace.map_subtype_stabilizer_basePoint`), a maximal compact subgroup of
`Sp_{2g}(ℝ)` (`TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`).

## Main definitions

* `TauCeti.SiegelUpperHalfSpace.basePoint`: the base point `i·1` of `H_g`.
* The instance `MulAction (TauCeti.GLSymplectic (Fin g) ℝ) (TauCeti.SiegelUpperHalfSpace g)`, with
  `TauCeti.SiegelUpperHalfSpace.coe_GLSymplectic_smul`.
* `TauCeti.SiegelUpperHalfSpace.stabilizerBasePointEquiv`: the stabilizer of `i·1` in
  `Sp_{2g}(ℝ)` is isomorphic to `U(g)` through `k ↦ j(k, i·1)`.

## Main results

* `TauCeti.SiegelUpperHalfSpace.exists_smul_basePoint_eq`: every point of `H_g` is `γ · (i·1)`
  for some `γ ∈ Sp_{2g}(ℝ)`; the `MulAction.IsPretransitive` instances for `Sp_{2g}(ℝ)` and
  `GSp⁺_{2g}(ℝ)` follow.
* `TauCeti.siegelAction_I_smul_one_eq_iff`: a real block matrix with invertible automorphy factor
  at `i·1` fixes `i·1` exactly when `D = A` and `C = -B`.
* `TauCeti.SiegelUpperHalfSpace.mem_stabilizer_basePoint_iff`: the stabilizer of `i·1` in
  `Sp_{2g}(ℝ)` consists of the matrices `[[A, B], [-B, A]]`.
* `TauCeti.SiegelUpperHalfSpace.siegelFactor_basePoint_mem_unitaryGroup`: on the stabilizer, the
  automorphy factor `j(k, i·1)` is unitary.
* `TauCeti.SiegelUpperHalfSpace.map_subtype_stabilizer_basePoint`: in `GL_{2g}(ℝ)`, the stabilizer
  of `i·1` is `Sp_{2g}(ℝ) ∩ O(2g)`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §2: the transitivity of `Sp_{2g}(ℝ)` on `H_g` and the stabilizer
  `U(g)` of `i·1`.
* C. L. Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), 1–86.
-/

public section

open Matrix Complex

namespace TauCeti

variable {g : ℕ}

/-! ### The automorphy factor at `i·1` and its fixed-point condition -/

section BasePoint

/-- The numerator of the action at `i·1` is `A i + B`. -/
theorem siegelNumerator_I_smul_one (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    siegelNumerator M (I • 1) =
      I • M.toBlocks₁₁.map ((↑) : ℝ → ℂ) + M.toBlocks₁₂.map ((↑) : ℝ → ℂ) := by
  rw [siegelNumerator_def, Matrix.mul_smul, Matrix.mul_one, toBlocks₁₁_map, toBlocks₁₂_map]

/-- The automorphy factor at `i·1` is `j(M, i·1) = C i + D`. -/
theorem siegelFactor_I_smul_one (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    siegelFactor M (I • 1) =
      I • M.toBlocks₂₁.map ((↑) : ℝ → ℂ) + M.toBlocks₂₂.map ((↑) : ℝ → ℂ) := by
  rw [siegelFactor_def, Matrix.mul_smul, Matrix.mul_one, toBlocks₂₁_map, toBlocks₂₂_map]

/-- **The realification of the automorphy factor at `i·1`.** The real and imaginary parts of
`j(M, i·1) = C i + D` are `D` and `C`, so its realification is `[[D, -C], [C, D]]`. -/
theorem realify_siegelFactor_I_smul_one (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    (siegelFactor M (I • 1)).realify =
      fromBlocks M.toBlocks₂₂ (-M.toBlocks₂₁) M.toBlocks₂₁ M.toBlocks₂₂ := by
  ext (i | i) (j | j) <;> simp [siegelFactor_I_smul_one]

/-- **The fixed-point condition at `i·1`.** A real block matrix `M = [[A, B], [C, D]]` whose
automorphy factor `C i + D` is invertible fixes `i·1` exactly when `D = A` and `C = -B`. -/
theorem siegelAction_I_smul_one_eq_iff {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hM : IsUnit (siegelFactor M (I • 1)).det) :
    siegelAction M (I • 1) = I • 1 ↔
      M.toBlocks₂₂ = M.toBlocks₁₁ ∧ M.toBlocks₂₁ = -M.toBlocks₁₂ := by
  -- `P Q⁻¹ = i·1` means `P = i Q`, that is `A i + B = -C + D i`; compare real and imaginary parts.
  have hfix : siegelAction M (I • 1) = I • 1 ↔
      siegelNumerator M (I • 1) = I • siegelFactor M (I • 1) := by
    rw [siegelAction_def]
    constructor
    · intro h
      calc siegelNumerator M (I • 1)
          = siegelNumerator M (I • 1) * (siegelFactor M (I • 1))⁻¹ * siegelFactor M (I • 1) :=
            (nonsing_inv_mul_cancel_right _ _ hM).symm
        _ = I • siegelFactor M (I • 1) := by rw [h, Matrix.smul_mul, Matrix.one_mul]
    · intro h
      rw [h, Matrix.smul_mul, mul_nonsing_inv _ hM]
  rw [hfix, siegelNumerator_I_smul_one, siegelFactor_I_smul_one]
  simp only [← Matrix.ext_iff, ← forall_and]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  simp only [Complex.ext_iff, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, Matrix.neg_apply]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

end BasePoint

namespace SiegelUpperHalfSpace

/-! ### The base point -/

/-- The matrix `i·1` lies in the Siegel upper half space: it is symmetric with imaginary part
`1`. -/
theorem I_smul_one_mem : I • (1 : Matrix (Fin g) (Fin g) ℂ) ∈ SiegelUpperHalfSpace g := by
  have him : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  exact mem_siegelUpperHalfSpace_iff.2 ⟨by simp, him ▸ PosDef.one⟩

/-- The **base point** `i·1` of the Siegel upper half space. -/
def basePoint : SiegelUpperHalfSpace g :=
  ⟨I • 1, I_smul_one_mem⟩

@[simp]
theorem coe_basePoint :
    ((basePoint : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) = I • 1 :=
  (rfl)

/-! ### The action of the real symplectic group -/

/-- The real symplectic group `Sp_{2g}(ℝ)` acts on the Siegel upper half space through its
inclusion in `GSp⁺_{2g}(ℝ)`, by `γ · Ω = (A Ω + B) (C Ω + D)⁻¹`. -/
noncomputable instance : MulAction (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  MulAction.compHom _ (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ))

/-- An element of `Sp_{2g}(ℝ)` acts as its image in `GSp⁺_{2g}(ℝ)`. -/
@[simp]
theorem inclusion_smul (γ : GLSymplectic (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ • Ω = γ • Ω :=
  (rfl)

/-- The underlying matrix of `γ · Ω`, for `γ ∈ Sp_{2g}(ℝ)`, is `(A Ω + B) (C Ω + D)⁻¹`. -/
@[simp]
theorem coe_GLSymplectic_smul (γ : GLSymplectic (Fin g) ℝ) (Ω : SiegelUpperHalfSpace g) :
    ((γ • Ω : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ) =
      siegelAction (γ : GL (Fin g ⊕ Fin g) ℝ) Ω :=
  (rfl)

/-! ### Transitivity -/

/-- **`Sp_{2g}(ℝ)` acts transitively on the Siegel upper half space.** Every `Ω = X + i Y` in
`H_g` is `γ · (i·1)` with `γ = [[1, X], [0, 1]] · diag(C, C⁻ᵀ)` for any invertible `C` with
`C Cᵀ = Y`. -/
theorem exists_smul_basePoint_eq (Ω : SiegelUpperHalfSpace g) :
    ∃ γ : GLSymplectic (Fin g) ℝ, γ • basePoint = Ω := by
  set X := (Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.re
  obtain ⟨C, hC⟩ := (posDef_im Ω.property).exists_generalLinearGroup_mul_transpose_eq
  have hX : Xᵀ = X := by
    rw [← transpose_map, transpose_eq Ω.property]
  -- The translation `[[1, X], [0, 1]]`, an element of `Sp_{2g}(ℝ)`.
  set n : GLSymplectic (Fin g) ℝ := (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℝ).symm
    ⟨fromBlocks 1 X 0 1, SymplecticGroup.fromBlocks_upper_mem hX⟩
  -- `m(C)` sends `i·1` to `C (i·1) Cᵀ = i Y`, and `n` then adds `X`.
  have hm : ((GLSymplectic.leviHom C • basePoint : SiegelUpperHalfSpace g) :
      Matrix (Fin g) (Fin g) ℂ) = I • (Ω.val.map Complex.im).map ((↑) : ℝ → ℂ) := by
    rw [← inclusion_smul, coe_leviHom_smul, coe_basePoint, ← hC]
    simp [transpose_map]
  refine ⟨n * GLSymplectic.leviHom C, Subtype.ext ?_⟩
  rw [mul_smul, coe_GLSymplectic_smul, hm]
  ext i j
  apply Complex.ext <;> simp [n, X]

instance : MulAction.IsPretransitive (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  (MulAction.isPretransitive_iff_base basePoint).2 exists_smul_basePoint_eq

instance : MulAction.IsPretransitive (GSpPos (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  MulAction.IsPretransitive.of_compHom
    (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ))

/-! ### The stabilizer of the base point -/

/-- **The stabilizer of the base point.** An element `k = [[A, B], [C, D]]` of `Sp_{2g}(ℝ)` fixes
`i·1` exactly when `D = A` and `C = -B`. -/
theorem mem_stabilizer_basePoint_iff {k : GLSymplectic (Fin g) ℝ} :
    k ∈ MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g) ↔
      ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₂ =
          ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₁₁ ∧
        ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₂₁ =
          -((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).toBlocks₁₂ := by
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, coe_GLSymplectic_smul, coe_basePoint]
  exact siegelAction_I_smul_one_eq_iff (SiegelUpperHalfSpace.isUnit_det_siegelFactor
    (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) k) basePoint)

variable {k : GLSymplectic (Fin g) ℝ}

/-- An element `k` of the stabilizer of `i·1` is the realification of its automorphy factor
`j(k, i·1) = A - i B`. -/
theorem realify_siegelFactor_basePoint
    (hk : k ∈ MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
    (siegelFactor (k : GL (Fin g ⊕ Fin g) ℝ) (I • 1)).realify =
      ((k : GL (Fin g ⊕ Fin g) ℝ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) := by
  obtain ⟨hD, hC⟩ := mem_stabilizer_basePoint_iff.1 hk
  conv_rhs => rw [← fromBlocks_toBlocks ((k : GL (Fin g ⊕ Fin g) ℝ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)]
  rw [realify_siegelFactor_I_smul_one, hD, hC, neg_neg]

/-- **The automorphy factor is unitary on the stabilizer**: for `k` in the stabilizer of `i·1`
in `Sp_{2g}(ℝ)`, `j(k, i·1)` lies in `U(g)`. -/
theorem siegelFactor_basePoint_mem_unitaryGroup
    (hk : k ∈ MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
    siegelFactor (k : GL (Fin g ⊕ Fin g) ℝ) (I • 1) ∈ unitaryGroup (Fin g) ℂ := by
  rw [← realify_mem_symplecticGroup_iff, realify_siegelFactor_basePoint hk,
    ← GLSymplectic.mem_iff_mem_symplecticGroup]
  exact k.property

/-- The realification of a unitary matrix lies in `Sp_{2g}(ℝ)`. -/
private theorem realify_toUnits_mem (u : unitaryGroup (Fin g) ℂ) :
    GeneralLinearGroup.realify (Fin g) ℂ (Unitary.toUnits u) ∈ GLSymplectic (Fin g) ℝ := by
  rw [GLSymplectic.mem_iff_mem_symplecticGroup, GeneralLinearGroup.coe_realify,
    Unitary.val_toUnits_apply, realify_mem_symplecticGroup_iff]
  exact u.property

/-- The automorphy factor at `i·1` of the realification of a matrix is that matrix. -/
private theorem siegelFactor_realify_I_smul_one (u : Matrix (Fin g) (Fin g) ℂ) :
    siegelFactor u.realify (I • 1) = u := by
  ext i j
  apply Complex.ext <;> simp [siegelFactor_I_smul_one, toBlocks₂₁, toBlocks₂₂]

/-- **The stabilizer of `i·1` in `Sp_{2g}(ℝ)` is the unitary group `U(g)`.** The isomorphism sends
`k = [[A, B], [-B, A]]` to its automorphy factor `j(k, i·1) = A - i B`; its inverse is the
realification `Matrix.realify`. -/
noncomputable def stabilizerBasePointEquiv :
    MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g) ≃*
      unitaryGroup (Fin g) ℂ where
  toFun k := ⟨siegelFactor ((k : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) (I • 1),
    siegelFactor_basePoint_mem_unitaryGroup k.property⟩
  invFun u := ⟨⟨GeneralLinearGroup.realify (Fin g) ℂ (Unitary.toUnits u), realify_toUnits_mem u⟩, by
    rw [mem_stabilizer_basePoint_iff]
    refine ⟨?_, ?_⟩ <;> ext i j <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]⟩
  left_inv k := by
    refine Subtype.ext <| Subtype.ext <| Units.ext ?_
    simp only [GeneralLinearGroup.coe_realify, Unitary.val_toUnits_apply]
    exact realify_siegelFactor_basePoint k.property
  right_inv u := Subtype.ext <| by
    simp only [GeneralLinearGroup.coe_realify, Unitary.val_toUnits_apply]
    exact siegelFactor_realify_I_smul_one _
  map_mul' k l := by
    -- Both sides realify to `k l`, and realification is injective and multiplicative.
    refine Subtype.ext <| Matrix.realify_injective ?_
    simp only [Submonoid.coe_mul, realify_mul]
    rw [realify_siegelFactor_basePoint (k * l).property, realify_siegelFactor_basePoint k.property,
      realify_siegelFactor_basePoint l.property, Subgroup.coe_mul, Subgroup.coe_mul,
      Units.val_mul]

@[simp]
theorem coe_stabilizerBasePointEquiv_apply
    (k : MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
    (stabilizerBasePointEquiv k : Matrix (Fin g) (Fin g) ℂ) =
      siegelFactor ((k : GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) (I • 1) :=
  (rfl)

/-- The element of the stabilizer of `i·1` corresponding to `u ∈ U(g)` is the realification
`[[Re u, -Im u], [Im u, Re u]]` of `u`. -/
@[simp]
theorem coe_stabilizerBasePointEquiv_symm_apply (u : unitaryGroup (Fin g) ℂ) :
    ((((stabilizerBasePointEquiv.symm u :
        MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :
          GLSymplectic (Fin g) ℝ) : GL (Fin g ⊕ Fin g) ℝ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = (u : Matrix (Fin g) (Fin g) ℂ).realify :=
  (GeneralLinearGroup.coe_realify _).trans (congrArg Matrix.realify (Unitary.val_toUnits_apply u))

/-- **The stabilizer of `i·1` is `Sp_{2g}(ℝ) ∩ O(2g)`**: inside `GL_{2g}(ℝ)`, the elements of
`Sp_{2g}(ℝ)` fixing the base point are exactly the orthogonal symplectic matrices. -/
theorem map_subtype_stabilizer_basePoint :
    (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)).map
        (GLSymplectic (Fin g) ℝ).subtype =
      GLSymplectic (Fin g) ℝ ⊓ unitarySubgroup (GL (Fin g ⊕ Fin g) ℝ) := by
  -- Both sides are the realifications of `U(g)`, by `stabilizerBasePointEquiv`.
  rw [← GeneralLinearGroup.range_realify_comp_toUnits]
  ext M
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨stabilizerBasePointEquiv ⟨k, hk⟩, Units.ext <| by
      simp [realify_siegelFactor_basePoint hk]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨stabilizerBasePointEquiv.symm u, (stabilizerBasePointEquiv.symm u).property,
      Units.ext <| by simp⟩

end SiegelUpperHalfSpace

end TauCeti
