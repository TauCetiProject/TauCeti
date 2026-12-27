/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.GraphAutomorphism
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible

/-!
# The standard representation restricted to the special linear group

This file restricts the standard representation of `GL n k` along the canonical inclusion of
`SL n k`. Over a commutative ring, the standard and dual characters are the traces of the
matrix and its inverse, respectively.

The contragredient of the standard representation is the standard representation twisted by the
pinned graph automorphism `θ(g) = Q (gᵀ)⁻¹ Q⁻¹` of `SL_{r+1}`
(`TauCeti.stdSLRepCompTypeAGraphAutomorphismEquiv`). Over an algebraically closed field, two
homomorphisms into `SL n k` have equivalent standard representations exactly when they are
conjugate by one element of `SL n k` (`TauCeti.nonempty_equiv_comp_stdSLRep_iff`): an intertwiner
is an invertible matrix, and dividing it by an `n`-th root of its determinant puts it in `SL n k`.
Consequently the standard representation of `σ` is the dual of that of `σ'` exactly when `σ` is
conjugate to the graph twist of `σ'` (`TauCeti.nonempty_equiv_comp_stdSLDualRep_iff`). By Schur's
lemma, an element of `SL n k` commuting with a homomorphism whose standard representation is
irreducible is central (`TauCeti.mem_center_of_forall_commute_of_isIrreducible_comp_stdSLRep`).

## Main definitions

* `TauCeti.stdSLRep` is the standard representation of `SL n k`.
* `TauCeti.stdSLFDRep` is its finite-dimensional bundled form.
* `TauCeti.stdSLDualRep` is its contragredient.
* `TauCeti.stdSLRepCompTypeAGraphAutomorphismEquiv`: the standard representation twisted by the
  graph automorphism is the contragredient.

## Main results

* `TauCeti.detChar_stdSLRep`: the standard representation of `SL n k` has trivial determinant.
* `TauCeti.nonempty_equiv_comp_stdSLRep_iff`: over an algebraically closed field, homomorphisms
  into `SL n k` with equivalent standard representations are conjugate.
* `TauCeti.nonempty_equiv_comp_stdSLDualRep_iff`: over an algebraically closed field, the
  standard representation of `σ` is the dual of that of `σ'` exactly when `σ` is conjugate to the
  graph twist of `σ'`.
* `TauCeti.mem_center_of_forall_commute_of_isIrreducible_comp_stdSLRep`: over an algebraically
  closed field, an element of `SL n k` commuting with a homomorphism with irreducible standard
  representation is central.
-/

public section

open Matrix

universe u

namespace TauCeti

variable (k : Type u) (n : ℕ)

section CommRing

variable [CommRing k]

/-- The standard representation of `SL n k`, restricting `stdRep` along its inclusion. -/
def stdSLRep : Representation k (Matrix.SpecialLinearGroup (Fin n) k) (Fin n → k) :=
  (stdRep k n).comp Matrix.SpecialLinearGroup.toGL

/-- The standard special-linear action is multiplication by the underlying matrix. -/
@[simp]
theorem stdSLRep_apply (g : Matrix.SpecialLinearGroup (Fin n) k) :
    stdSLRep k n g = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) k) := by
  simpa only [stdSLRep, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
    stdRep_apply k n (Matrix.SpecialLinearGroup.toGL g)

/-- Evaluation of the standard special-linear action is matrix-vector multiplication. -/
theorem stdSLRep_apply_apply (g : Matrix.SpecialLinearGroup (Fin n) k) (v : Fin n → k) :
    stdSLRep k n g v = (g : Matrix (Fin n) (Fin n) k) *ᵥ v := by
  rw [stdSLRep_apply, Matrix.mulVecLin_apply]

/-- The standard representation of `SL n k` is faithful. -/
theorem stdSLRep_injective : Function.Injective (stdSLRep k n) := by
  intro g h gh
  apply Matrix.SpecialLinearGroup.toGL_injective
  apply stdRep_injective k n
  simpa only [stdSLRep, MonoidHom.comp_apply] using gh

/-- The standard representation of `SL n k`, bundled as an object of `FDRep`. -/
noncomputable abbrev stdSLFDRep : FDRep k (Matrix.SpecialLinearGroup (Fin n) k) :=
  FDRep.of (stdSLRep k n)

/-- The dual, or contragredient, of the standard representation of `SL n k`. -/
noncomputable def stdSLDualRep :
    Representation k (Matrix.SpecialLinearGroup (Fin n) k) (Module.Dual k (Fin n → k)) :=
  (stdSLRep k n).dual

/-- The dual special-linear action is the transpose of the inverse matrix action. -/
@[simp]
theorem stdSLDualRep_apply (g : Matrix.SpecialLinearGroup (Fin n) k) :
    stdSLDualRep k n g =
      Module.Dual.transpose (R := k)
        (Matrix.mulVecLin
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k)) := by
  rw [stdSLDualRep, Representation.dual_apply, stdSLRep_apply]

/-- The dual standard representation of `SL n k` is the dual of the standard representation. -/
theorem stdSLDualRep_eq_dual : stdSLDualRep k n = (stdSLRep k n).dual :=
  (rfl)

/-- The dual standard representation of `SL n k`, bundled as an object of `FDRep`. -/
noncomputable abbrev stdSLDualFDRep : FDRep k (Matrix.SpecialLinearGroup (Fin n) k) :=
  FDRep.of (stdSLDualRep k n)

/-- The standard representation of `SL n k` has trivial determinant character. -/
@[simp]
theorem detChar_stdSLRep : (stdSLRep k n).detChar = 1 :=
  MonoidHom.ext fun g => Units.ext <| by
    rw [Representation.coe_detChar_apply, stdSLRep_apply, Matrix.det_mulVecLin, g.prop,
      one_apply, Units.val_one]

/-- **The contragredient of the standard representation is its twist by the graph automorphism.**
The graph automorphism `θ(g) = Q (gᵀ)⁻¹ Q⁻¹` of `SL_{r+1}`, for the signed reversal matrix `Q`, acts
on `k^{r+1}` like the contragredient: `v ↦ (Qᵀ v ⬝ᵥ ·)` intertwines the two. -/
noncomputable def stdSLRepCompTypeAGraphAutomorphismEquiv (r : ℕ) :
    Representation.Equiv
      ((stdSLRep k (r + 1)).comp
        (Matrix.SpecialLinearGroup.typeAGraphAutomorphism r k).toMonoidHom)
      (stdSLDualRep k (r + 1)) :=
  let Q : Matrix (Fin (r + 1)) (Fin (r + 1)) k := typeAGraphConjugator r k
  have hQ : Qᵀ * Q = 1 := by
    rw [← typeAGraphConjugator_inv_eq_transpose, ← Matrix.coe_units_inv, Units.inv_mul]
  let L : (Fin (r + 1) → k) ≃ₗ[k] Fin (r + 1) → k :=
    .ofLinearMap Qᵀ.mulVecLin Q.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, hQ, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, mul_eq_one_comm.1 hQ, Matrix.mulVecLin_one])
  .mk (L.trans (dotProductEquiv k (Fin (r + 1)))) fun g => by
    -- The matrix identity behind equivariance.
    have hg : Qᵀ * (Matrix.SpecialLinearGroup.typeAGraphAutomorphism r k g :
        Matrix (Fin (r + 1)) (Fin (r + 1)) k) =
        (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k).adjugateᵀ * Qᵀ := by
      rw [Matrix.SpecialLinearGroup.coe_typeAGraphAutomorphism, Matrix.mul_assoc,
        ← Matrix.mul_assoc, hQ, Matrix.one_mul]
    refine LinearMap.ext fun v => LinearMap.ext fun u => ?_
    simp [L, stdSLDualRep_apply, Module.Dual.transpose_apply, Matrix.mulVec_mulVec, hg,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- The equivalence `TauCeti.stdSLRepCompTypeAGraphAutomorphismEquiv` sends `v` to the linear form
`u ↦ Qᵀ v ⬝ᵥ u`, for the signed reversal matrix `Q`. -/
@[simp]
theorem stdSLRepCompTypeAGraphAutomorphismEquiv_apply (r : ℕ) (v u : Fin (r + 1) → k) :
    stdSLRepCompTypeAGraphAutomorphismEquiv k r v u =
      ((typeAGraphConjugator r k : Matrix (Fin (r + 1)) (Fin (r + 1)) k)ᵀ *ᵥ v) ⬝ᵥ u :=
  (rfl)

/-- The character of the standard representation of `SL n k` is the matrix trace. -/
@[simp]
theorem char_stdSLRep (g : Matrix.SpecialLinearGroup (Fin n) k) :
    (stdSLRep k n).character g = Matrix.trace (g : Matrix (Fin n) (Fin n) k) := by
  simpa only [stdSLRep, Representation.character, MonoidHom.comp_apply,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
    char_stdRep k n (Matrix.SpecialLinearGroup.toGL g)

/-- The dual standard character of `SL n k` is the trace of the inverse matrix. -/
@[simp]
theorem char_stdSLDualRep (g : Matrix.SpecialLinearGroup (Fin n) k) :
    (stdSLDualRep k n).character g =
      Matrix.trace ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  rw [stdSLDualRep, Representation.char_dual, char_stdSLRep]

end CommRing

section Field

variable [Field k]

/-- The character of the bundled standard representation of `SL n k` is the matrix trace. -/
@[simp]
theorem char_stdSLFDRep (g : Matrix.SpecialLinearGroup (Fin n) k) :
    (stdSLFDRep k n).character g = Matrix.trace (g : Matrix (Fin n) (Fin n) k) := by
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character] using char_stdSLRep k n g

/-- The bundled dual standard character of `SL n k` is the inverse matrix trace. -/
@[simp]
theorem char_stdSLDualFDRep (g : Matrix.SpecialLinearGroup (Fin n) k) :
    (stdSLDualFDRep k n).character g =
      Matrix.trace ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character] using char_stdSLDualRep k n g

variable {k n} in
/-- **Homomorphisms into `SL n k` with equivalent standard representations are conjugate**, over an
algebraically closed field: an intertwiner is an invertible matrix `M`, and `c⁻¹ M` has
determinant one for an `n`-th root `c` of `det M`. -/
theorem nonempty_equiv_comp_stdSLRep_iff [IsAlgClosed k] {Γ : Type*} [Monoid Γ]
    {σ σ' : Γ →* Matrix.SpecialLinearGroup (Fin n) k} :
    Nonempty (Representation.Equiv ((stdSLRep k n).comp σ) ((stdSLRep k n).comp σ')) ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin n) k, ∀ γ, MulAut.conj A (σ γ) = σ' γ := by
  constructor
  · rintro ⟨φ⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, fun γ => Subtype.ext (Subsingleton.elim _ _)⟩
    set M := LinearMap.toMatrix' φ.toLinearMap
    -- `M` intertwines the two families of matrices.
    have hM (γ : Γ) : M * (σ γ : Matrix (Fin n) (Fin n) k) = σ' γ * M := by
      have := congrArg LinearMap.toMatrix' (φ.toIntertwiningMap.isIntertwining' γ)
      simpa [M, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin] using this
    have hdet : M.det ≠ 0 := by
      rw [LinearMap.det_toMatrix']
      exact (LinearEquiv.isUnit_det' φ.toLinearEquiv).ne_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq M.det (Nat.pos_of_ne_zero hn)
    let A : Matrix.SpecialLinearGroup (Fin n) k := ⟨c⁻¹ • M, by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hc, inv_mul_cancel₀ hdet]⟩
    have hA : (A : Matrix (Fin n) (Fin n) k) = c⁻¹ • M := rfl
    refine ⟨A, fun γ => ?_⟩
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hA, Matrix.smul_mul,
      Matrix.mul_smul, hM]
  · rintro ⟨A, hA⟩
    refine ⟨.mk (Matrix.SpecialLinearGroup.toLin' A) fun γ => LinearMap.ext fun v => ?_⟩
    have hA' : (A : Matrix (Fin n) (Fin n) k) * (σ γ : Matrix (Fin n) (Fin n) k) =
        (σ' γ : Matrix (Fin n) (Fin n) k) * A := by
      have h := hA γ
      rw [MulAut.conj_apply] at h
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
        ← mul_inv_eq_iff_eq_mul.mp h]
    simp [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.mulVec_mulVec, hA']

variable {k} in
/-- **A standard representation is the dual of another exactly when the homomorphisms are
conjugate up to the graph automorphism**: over an algebraically closed field, for
`σ σ' : Γ → SL_{r+1}(k)` the standard representation of `σ` is equivalent to the dual of that of
`σ'` exactly when one element of `SL_{r+1}(k)` conjugates `θ ∘ σ'` to `σ`, where `θ` is the
pinned graph automorphism. For `σ = σ'` this characterizes self-dual standard representations. -/
theorem nonempty_equiv_comp_stdSLDualRep_iff [IsAlgClosed k] {r : ℕ} {Γ : Type*} [Monoid Γ]
    {σ σ' : Γ →* Matrix.SpecialLinearGroup (Fin (r + 1)) k} :
    Nonempty (Representation.Equiv ((stdSLRep k (r + 1)).comp σ)
        ((stdSLDualRep k (r + 1)).comp σ')) ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin (r + 1)) k,
        ∀ γ, MulAut.conj A (Matrix.SpecialLinearGroup.typeAGraphAutomorphism r k (σ' γ)) = σ γ := by
  have e : Representation.Equiv ((stdSLRep k (r + 1)).comp
      ((Matrix.SpecialLinearGroup.typeAGraphAutomorphism r k).toMonoidHom.comp σ'))
      ((stdSLDualRep k (r + 1)).comp σ') := by
    rw [← MonoidHom.comp_assoc]
    exact (stdSLRepCompTypeAGraphAutomorphismEquiv k r).res σ'
  refine ⟨fun ⟨φ⟩ => nonempty_equiv_comp_stdSLRep_iff.1 ⟨e.trans φ.symm⟩, fun h => ?_⟩
  obtain ⟨φ⟩ := (nonempty_equiv_comp_stdSLRep_iff
    (σ := (Matrix.SpecialLinearGroup.typeAGraphAutomorphism r k).toMonoidHom.comp σ')).2 h
  exact ⟨φ.symm.trans e⟩

variable {k n} in
/-- **Schur's lemma in `SL n k`**: over an algebraically closed field, an element of `SL n k`
commuting with the image of a homomorphism with irreducible standard representation is central. -/
theorem mem_center_of_forall_commute_of_isIrreducible_comp_stdSLRep [IsAlgClosed k] {Γ : Type*}
    [Monoid Γ] {σ : Γ →* Matrix.SpecialLinearGroup (Fin n) k}
    [Representation.IsIrreducible ((stdSLRep k n).comp σ)] {A : Matrix.SpecialLinearGroup (Fin n) k}
    (hA : ∀ γ, Commute (σ γ) A) : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) k) := by
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul
    (ρ := (stdSLRep k n).comp σ) (Matrix.mulVecLin (A : Matrix (Fin n) (Fin n) k)) fun γ v => by
      simp only [MonoidHom.comp_apply, stdSLRep_apply_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec]
      exact congrArg
        (fun B : Matrix.SpecialLinearGroup (Fin n) k => (B : Matrix (Fin n) (Fin n) k) *ᵥ v)
        (hA γ).eq.symm
  have hAc : (A : Matrix (Fin n) (Fin n) k) = c • 1 :=
    Matrix.toLin'.injective <| LinearMap.ext fun v => by simpa using hc v
  refine Subgroup.mem_center_iff.2 fun B => Subtype.ext ?_
  simp [hAc]

end Field

end TauCeti
