/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Charpoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnipotentRadical.Charpoly

/-!
# Rational points of the unipotent radical of a cusp

Let `V` be a framed hermitian space of signs `s` with Gram matrix `J` and adelic frame `x`, and let
`X` be a matrix over `E` whose columns span the subspace `A`; the case of interest is
`X* J X = 0`, when `A` is isotropic and defines a cusp, but the statements here do not need it.
The adelic unipotent radical of `x⁻¹ X` (`TauCeti.adelicUnipotentRadical`) is then the unipotent
radical of that cusp. This file shows that its rational points `ν` lie in the unipotent radical
`Matrix.unipotentRadical J X` over `E`: `ν` fixes `X` and does not change the pairing
`⟨w, v⟩ = w* J v` of vectors orthogonal to `A`. Hence for a rational point `γ`, `ν γ` keeps `A` and
has characteristic polynomial in a set `S` exactly when `γ` does
(`Matrix.charpoly_mul_eq_of_mem_unipotentRadical`). The sums over the rational points keeping `A`
with characteristic polynomial in `S` are therefore invariant under the rational points of the
radical, so the decay of cusp forms along the radical applies to them when bounding the automorphic
kernel.

## Main results

* `TauCeti.FramedHermitianSpace.mul_eq_of_rationalEmbedding_mem_adelicUnipotentRadical`: a
  rational point of the radical fixes `X`.
* `mem_unipotentRadical_of_rationalEmbedding_mem_adelicUnipotentRadical` (in
  `TauCeti.FramedHermitianSpace`): it lies in `Matrix.unipotentRadical J X`.
* `TauCeti.FramedHermitianSpace.mul_mem_charpolyPreimage_inter_iff`: left multiplication by it
  preserves the set of rational points that keep `A` and have characteristic polynomial in `S`.

## Attribution

Adapted from `New.mul_eq_self_of_mem_dilationGroup`, `New.gram_mul_eq_of_mem_dilationGroup` and
`New.mem_spanStabilizer_of_mem_dilationGroup` in
`src/Lib/Adelic/TraceFormula/IsotropicStabiliser.lean`, and from the invariance step `h_keeps` of
`New.Space.exists_norm_partialKernel_spanStabilizer_le` in
`src/Lib/Adelic/TraceFormula/Convergence.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the radical is the group of real
dilations of a cusp frame; here it is the adelic unipotent radical of `x⁻¹ X`.
-/

public section

open Matrix NumberField Polynomial
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- A rational point `ν` whose embedding lies in the adelic unipotent radical of `x⁻¹ X` fixes
`X`. -/
theorem mul_eq_of_rationalEmbedding_mem_adelicUnipotentRadical {p : Type*}
    {X : Matrix ι p E} {ν : unitaryGroupOf V.gram}
    (hν : V.rationalEmbedding ν ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X)) :
    ((ν : GL ι E) : Matrix ι ι E) * X = X :=
  V.map_fst_adelicFrameInvMul_injective <| (V.map_fst_adelicFrameInvMul_mul ν X).trans
    (mem_unipotentRadical_iff.1 (mem_adelicUnipotentRadical_iff.1 hν).1).2.1

/-- **Rational points of the radical lie in the radical over `E`.** A rational point `ν` whose
embedding lies in the adelic unipotent radical of `x⁻¹ X` lies in the unipotent radical of `X` for
`J`: it fixes `X` and does not change the pairing `⟨w, v⟩` of vectors orthogonal to the columns of
`X`. -/
theorem mem_unipotentRadical_of_rationalEmbedding_mem_adelicUnipotentRadical {p : Type*}
    {X : Matrix ι p E} {ν : unitaryGroupOf V.gram}
    (hν : V.rationalEmbedding ν ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X)) :
    (ν : GL ι E) ∈ unipotentRadical V.gram X := by
  refine mem_unipotentRadical_iff.2 ⟨ν.property,
    V.mul_eq_of_rationalEmbedding_mem_adelicUnipotentRadical hν, fun v w hv hw ↦ ?_⟩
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
  have h := conjTranspose_mul_mul_mul_eq_of_mem_unipotentRadical
    (mem_adelicUnipotentRadical_iff.1 hν).1 (hcol hv) (hcol hw)
  rw [← V.map_fst_adelicFrameInvMul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    map_fst_adelicFrameInvMul, map_fst_adelicFrameInvMul, map_fst_adelicFrameInvMul,
    V.pairing_rationalFrameCoords_fst, V.pairing_rationalFrameCoords_fst] at h
  have hm := Matrix.map_injective (algebraMap E (InfiniteAdeleRing E)).injective h
  simp only [← replicateCol_mulVec, conjTranspose_replicateCol] at hm
  simpa only [replicateCol_apply, ← mulVec_mulVec, replicateRow_mulVec_eq_const,
    Function.const_apply] using congr_fun₂ hm () ()

/-- **The rational radical keeps the points that keep the cusp, and their polynomials.** Let `A`
be the span of the columns of `X`, and let `ν` be a rational point whose embedding lies in the
adelic unipotent radical of `x⁻¹ X`. For every rational point `γ`, `ν γ` keeps `A` and has
characteristic polynomial in `S` exactly when `γ` does. -/
theorem mul_mem_charpolyPreimage_inter_iff {p : Type*} [Finite p] {X : Matrix ι p E}
    {ν : unitaryGroupOf V.gram}
    (hν : V.rationalEmbedding ν ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X))
    (S : Set E[X]) (γ : unitaryGroupOf V.gram) :
    ν * γ ∈ V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)} ↔
      γ ∈ V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)} := by
  have hu := V.mem_unipotentRadical_of_rationalEmbedding_mem_adelicUnipotentRadical hν
  have hcoe : (((ν * γ : unitaryGroupOf V.gram) : GL ι E) : Matrix ι ι E) =
      ((ν : GL ι E) : Matrix ι ι E) * ((γ : GL ι E) : Matrix ι ι E) := by
    simp
  have hpoly (hγ : ∀ v ∈ Submodule.span E (Set.range X.col),
      ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈ Submodule.span E (Set.range X.col)) :=
    charpoly_mul_eq_of_mem_unipotentRadical V.isHermitian_gram
      ((isUnit_iff_isUnit_det _).1 V.isUnit_gram) hu γ.property hγ
  simp only [Set.mem_inter_iff, mem_charpolyPreimage_iff, Set.mem_ofPred_eq, hcoe,
    ← mulVec_mulVec, mulVec_mem_span_range_col_iff_of_mem_unipotentRadical hu]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hpoly h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(hpoly h2).symm ▸ h1, h2⟩⟩

end TauCeti.FramedHermitianSpace
