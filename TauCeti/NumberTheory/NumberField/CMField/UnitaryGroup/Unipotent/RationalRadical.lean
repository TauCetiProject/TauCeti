/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Charpoly.Quotient
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Charpoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CuspFrame

/-!
# Rational points of the unipotent radical of a cusp

Let `V` be a framed hermitian space of signs `s` with Gram matrix `J` and adelic frame `x`, and let
`X` be a matrix over `E` with `X* J X = 0`, whose columns span the isotropic subspace `A`. The
adelic unipotent radical of `x⁻¹ X` (`TauCeti.adelicUnipotentRadical`) is the unipotent radical of
the cusp given by `A`. This file shows what its rational points do over `E`: such a point `ν` fixes
`X`, and does not change the pairing `⟨w, v⟩ = w* J v` of vectors orthogonal to `A`. So `ν - 1` maps
every vector into `A^⊥` and `A^⊥` into `A`, and `ν` fixes `A` pointwise; hence for a rational point
`γ` keeping `A`, `ν γ` keeps `A` and has the characteristic polynomial of `γ`
(`LinearMap.charpoly_comp_eq_charpoly`). The sums over the rational points keeping `A` with a given
set of characteristic polynomials are therefore invariant under the rational radical, which is how
the decay of 5.4 (d) applies to them in the proof of the kernel bound 7.3 (d).

It also records that, when `X* J Y = 0` and `Y e + f X* J = 1`, `A^⊥` is spanned by the columns
of `Y`.

## Main results

* `TauCeti.FramedHermitianSpace.mul_eq_of_rationalEmbedding_mem_adelicUnipotentRadical`: a
  rational point of the radical fixes `X`.
* `dotProduct_gram_mulVec_eq_of_rationalEmbedding_mem_adelicUnipotentRadical` (in
  `TauCeti.FramedHermitianSpace`): it does not change the pairing on `A^⊥`.
* `TauCeti.FramedHermitianSpace.mul_mem_charpolyPreimage_inter_iff`: left multiplication by it
  preserves the set of rational points that keep `A` and have characteristic polynomial in `S`.
* `TauCeti.FramedHermitianSpace.orthogonalBilin_span_range_col_eq`: `A^⊥` is spanned by the
  columns of `Y`.

## Attribution

Adapted from `New.mul_eq_self_of_mem_dilationGroup`, `New.gram_mul_eq_of_mem_dilationGroup`,
`New.mem_spanStabilizer_of_mem_dilationGroup`, `New.orthogonal_mul` and `New.charpoly_radical_mul`
in `src/Lib/Adelic/TraceFormula/IsotropicStabiliser.lean`, and from the invariance step `h_keeps` of
`New.Space.exists_norm_partialKernel_spanStabilizer_le` in
`src/Lib/Adelic/TraceFormula/Convergence.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the radical is the group of real
dilations of a cusp frame; here it is the adelic unipotent radical of `x⁻¹ X`, and the
characteristic polynomial comes from main's `LinearMap.charpoly_comp_eq_charpoly`.
-/

public section

open Matrix NumberField Polynomial
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- If `X ≠ 0`, the infinite part `x_∞⁻¹ X` of `x⁻¹ X` is not zero. -/
theorem map_fst_adelicFrameInvMul_ne_zero {X : Matrix ι ι E}
    (hX : X ≠ 0) : (V.adelicFrameInvMul X).map Prod.fst ≠ 0 := by
  intro h
  rw [map_fst_adelicFrameInvMul] at h
  have h' : X.map (algebraMap E (InfiniteAdeleRing E)) = 0 := by
    have := congrArg ((V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) * ·) h
    simpa only [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul, Matrix.mul_zero] using this
  exact hX (Matrix.ext fun i j ↦ (algebraMap E (InfiniteAdeleRing E)).injective
    (by simpa using congr_fun₂ h' i j))

/-- A rational point `ν` whose embedding lies in the adelic unipotent radical of `x⁻¹ X` fixes
`X`. -/
theorem mul_eq_of_rationalEmbedding_mem_adelicUnipotentRadical {p : Type*}
    {X : Matrix ι p E} {ν : unitaryGroupOf V.gram}
    (hν : V.rationalEmbedding ν ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X)) :
    ((ν : GL ι E) : Matrix ι ι E) * X = X := by
  have h_fix := (mem_unipotentRadical_iff.1 (mem_adelicUnipotentRadical_iff.1 hν).1).2.1
  rw [map_fst_adelicFrameInvMul, coe_rationalEmbedding] at h_fix
  have h_mul := congrArg (fun A ↦ (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) * A) h_fix
  have h_det : IsUnit (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)).det :=
    (isUnit_iff_isUnit_det _).1 V.frame.1.isUnit
  simp only [Units.val_mul, GeneralLinearGroup.coe_inv, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h_det] at h_mul
  refine Matrix.map_injective (algebraMap E (InfiniteAdeleRing E)).injective ?_
  simpa [Matrix.map_mul] using h_mul

/-- A rational point `ν` whose embedding lies in the adelic unipotent radical of `x⁻¹ X` does not
change the pairing `⟨w, v⟩` of vectors orthogonal to the columns of `X`. -/
theorem dotProduct_gram_mulVec_eq_of_rationalEmbedding_mem_adelicUnipotentRadical {p : Type*}
    {X : Matrix ι p E} {ν : unitaryGroupOf V.gram}
    (hν : V.rationalEmbedding ν ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X))
    {v w : ι → E} (hv : (Xᴴ * V.gram) *ᵥ v = 0) (hw : (Xᴴ * V.gram) *ᵥ w = 0) :
    star w ⬝ᵥ V.gram *ᵥ (((ν : GL ι E) : Matrix ι ι E) *ᵥ v) = star w ⬝ᵥ V.gram *ᵥ v := by
  have hcol {u : ι → E} (hu : (Xᴴ * V.gram) *ᵥ u = 0) :
      ((V.adelicFrameInvMul X).map Prod.fst)ᴴ *
        (diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
          (V.adelicFrameInvMul (replicateCol Unit u)).map Prod.fst) = 0 := by
    rw [← Matrix.mul_assoc, map_fst_adelicFrameInvMul, map_fst_adelicFrameInvMul,
      V.pairing_rationalFrameCoords_fst]
    have : Xᴴ * V.gram * replicateCol Unit u = 0 := by
      ext i j
      simpa [replicateCol, Matrix.mul_apply, mulVec, dotProduct] using congr_fun hu i
    rw [this, Matrix.map_zero _ (map_zero _)]
  have hgv : (((V.rationalEmbedding ν : adelicUnitaryGroup E s) :
      GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) *
        (V.adelicFrameInvMul (replicateCol Unit v)).map Prod.fst =
        (V.adelicFrameInvMul (((ν : GL ι E) : Matrix ι ι E) * replicateCol Unit v)).map
          Prod.fst := by
    simp only [coe_rationalEmbedding, map_fst_adelicFrameInvMul, Units.val_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)), Units.mul_inv,
      Matrix.one_mul, Matrix.map_mul]
    -- The matrix of `GeneralLinearGroup.map f γ` is `γ.map f` by definition.
    rfl
  have h := conjTranspose_mul_mul_mul_eq_of_mem_unipotentRadical
    (mem_adelicUnipotentRadical_iff.1 hν).1 (hcol hv) (hcol hw)
  rw [hgv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, map_fst_adelicFrameInvMul,
    map_fst_adelicFrameInvMul, map_fst_adelicFrameInvMul, V.pairing_rationalFrameCoords_fst,
    V.pairing_rationalFrameCoords_fst] at h
  have hm := Matrix.map_injective (algebraMap E (InfiniteAdeleRing E)).injective h
  simp only [← replicateCol_mulVec, conjTranspose_replicateCol] at hm
  simpa only [replicateCol_apply, ← mulVec_mulVec, replicateRow_mulVec_eq_const,
    Function.const_apply] using congr_fun₂ hm () ()

/-- If `X* J Y = 0` and `Y e + f X* J = 1`, the orthogonal of the span of the columns of `X` is
the span of the columns of `Y`. -/
theorem orthogonalBilin_span_range_col_eq {X Y e f : Matrix ι ι E} (hXY : Xᴴ * V.gram * Y = 0)
    (hsplit : Y * e + f * (Xᴴ * V.gram) = 1) :
    (Submodule.span E (Set.range X.col)).orthogonalBilin V.gramForm =
      Submodule.span E (Set.range Y.col) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [← V.ker_conjTranspose_mul_gram, LinearMap.mem_ker, mulVecLin_apply] at hv
    have : v = Y *ᵥ (e *ᵥ v) := by
      have hf : (f * (Xᴴ * V.gram)) *ᵥ v = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
      conv_lhs => rw [← one_mulVec v, ← hsplit]
      rw [add_mulVec, hf, add_zero, mulVec_mulVec]
    rw [this, ← range_mulVecLin]
    exact ⟨_, rfl⟩
  · rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, ← V.ker_conjTranspose_mul_gram, LinearMap.mem_ker, mulVecLin_apply,
      ← col_mul_eq_mulVec_col, hXY, col_zero, Pi.zero_apply]

/-- The vectors of `V`'s lattice of length at most `r` in the span of the columns of `X` span it,
if the columns of `X` are such vectors. -/
theorem span_short_eq_span_range_col {p : Type*} {X : Matrix ι p E}
    {r : ℝ} (hXL : ∀ j, X.col j ∈ V.lattice) (hXr : ∀ j, V.vectorLength (X.col j) ≤ r) :
    Submodule.span E {y ∈ Submodule.span E (Set.range X.col) | y ∈ V.lattice ∧
      V.vectorLength y ≤ r} = Submodule.span E (Set.range X.col) :=
  le_antisymm (Submodule.span_le.2 fun _ hy ↦ hy.1) (Submodule.span_mono (by
    rintro _ ⟨j, rfl⟩
    exact ⟨Submodule.subset_span ⟨j, rfl⟩, hXL j, hXr j⟩))

/-- A matrix `γ` of the unitary group of `J` that keeps a subspace `A` keeps its orthogonal. -/
theorem mulVec_mem_orthogonalBilin {A : Submodule E (ι → E)}
    {γ : unitaryGroupOf V.gram} (hγ : ∀ v ∈ A, ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈ A)
    {v : ι → E} (hv : v ∈ A.orthogonalBilin V.gramForm) :
    ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈ A.orthogonalBilin V.gramForm := by
  -- `γ` is injective on `A`, hence onto `A`.
  let g : A →ₗ[E] A := ((γ : GL ι E) : Matrix ι ι E).mulVecLin.restrict hγ
  have hinj : Function.Injective g := fun a b hab ↦ Subtype.ext <| by
    have h1 : ((γ : GL ι E) : Matrix ι ι E) *ᵥ (a : ι → E) =
        ((γ : GL ι E) : Matrix ι ι E) *ᵥ (b : ι → E) := congrArg Subtype.val hab
    have h2 := congrArg ((((γ : GL ι E)⁻¹ : GL ι E) : Matrix ι ι E) *ᵥ ·) h1
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using h2
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨a, ha⟩
  have hb' : ((γ : GL ι E) : Matrix ι ι E) *ᵥ (b : ι → E) = a := congrArg Subtype.val hb
  rw [← hb', gramForm_apply, (mem_unitaryGroupOf_iff_forall_dotProduct.1 γ.property) b v,
    ← gramForm_apply]
  exact hv _ b.property

/-- **The rational radical keeps the points that keep the cusp, and their polynomials.** Let
`X* J X = 0`, let `A` be the span of the columns of `X`, and let `ν` be a rational point whose
embedding lies in the adelic unipotent radical of `x⁻¹ X`. For every rational point `γ`, `ν γ`
keeps `A` and has characteristic polynomial in `S` exactly when `γ` does. -/
theorem mul_mem_charpolyPreimage_inter_iff {X : Matrix ι ι E}
    {ν : unitaryGroupOf V.gram}
    (hν : V.rationalEmbedding ν ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X))
    (S : Set E[X]) (γ : unitaryGroupOf V.gram) :
    ν * γ ∈ V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)} ↔
      γ ∈ V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)} := by
  set A := Submodule.span E (Set.range X.col)
  set Q := A.orthogonalBilin V.gramForm
  set N : Matrix ι ι E := ((ν : GL ι E) : Matrix ι ι E)
  have hcoe (γ : unitaryGroupOf V.gram) : (((ν * γ : unitaryGroupOf V.gram) : GL ι E) :
      Matrix ι ι E) = N * ((γ : GL ι E) : Matrix ι ι E) := by
    simp [N]
  have hNX := V.mul_eq_of_rationalEmbedding_mem_adelicUnipotentRadical hν
  -- `ν` fixes `A` pointwise
  have hNA (v) (hv : v ∈ A) : N *ᵥ v = v := by
    obtain ⟨u, rfl⟩ : v ∈ LinearMap.range X.mulVecLin := by rwa [range_mulVecLin]
    simp only [mulVecLin_apply, mulVec_mulVec]
    -- `hNX` with `N` folded.
    rw [show N * X = X from hNX]
  have hmemA (w : ι → E) : N *ᵥ w ∈ A ↔ w ∈ A := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [hNA w h]; exact h⟩
    have hinv : (((ν⁻¹ : unitaryGroupOf V.gram) : GL ι E) : Matrix ι ι E) * N = 1 := by
      simp [N]
    have h1 : (((ν⁻¹ : unitaryGroupOf V.gram) : GL ι E) : Matrix ι ι E) *ᵥ (N *ᵥ w) = N *ᵥ w := by
      conv_lhs => rw [← hNA _ h]
      rw [mulVec_mulVec, hinv, one_mulVec]
    rw [mulVec_mulVec, hinv, one_mulVec] at h1
    exact h1 ▸ h
  have hstab : (∀ v ∈ A, (N * ((γ : GL ι E) : Matrix ι ι E)) *ᵥ v ∈ A) ↔
      ∀ v ∈ A, ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈ A := by
    simp only [← mulVec_mulVec, hmemA]
  have hunit := mem_unitaryGroupOf_iff_forall_dotProduct.1 ν.property
  -- `ν - 1` maps everything into `Q` and `Q` into `A`
  have hNQ (v) : N *ᵥ v - v ∈ Q := fun a ha ↦ by
    rw [map_sub, sub_eq_zero, gramForm_apply, gramForm_apply]
    calc star a ⬝ᵥ V.gram *ᵥ (N *ᵥ v) = star (N *ᵥ a) ⬝ᵥ V.gram *ᵥ (N *ᵥ v) := by rw [hNA a ha]
      _ = star a ⬝ᵥ V.gram *ᵥ v := hunit a v
  have hNQA (v) (hv : v ∈ Q) : N *ᵥ v - v ∈ A := by
    rw [← A.orthogonalBilin_orthogonalBilin_eq V.isRefl_gramForm V.nondegenerate_gramForm.1]
    intro w hw
    rw [map_sub, sub_eq_zero, gramForm_apply, gramForm_apply]
    have hker {u : ι → E} (hu : u ∈ Q) : (Xᴴ * V.gram) *ᵥ u = 0 := by
      have := (V.ker_conjTranspose_mul_gram X).ge hu
      rwa [LinearMap.mem_ker, mulVecLin_apply] at this
    exact V.dotProduct_gram_mulVec_eq_of_rationalEmbedding_mem_adelicUnipotentRadical hν
      (hker hv) (hker hw)
  have hpoly (γ : unitaryGroupOf V.gram) (hγ : ∀ v ∈ A, ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈ A) :
      (N * ((γ : GL ι E) : Matrix ι ι E)).charpoly = ((γ : GL ι E) : Matrix ι ι E).charpoly := by
    rw [charpoly_mul_comm, ← charpoly_mulVecLin, ← charpoly_mulVecLin ((γ : GL ι E) :
      Matrix ι ι E), mulVecLin_mul]
    exact LinearMap.charpoly_comp_eq_charpoly (W := A) (W' := Q) hγ
      (fun v hv ↦ V.mulVec_mem_orthogonalBilin hγ hv) hNQ hNQA hNA
  simp only [Set.mem_inter_iff, mem_charpolyPreimage_iff, Set.mem_ofPred_eq, hcoe, hstab]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hpoly γ h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(hpoly γ h2).symm ▸ h1, h2⟩⟩

end TauCeti.FramedHermitianSpace
