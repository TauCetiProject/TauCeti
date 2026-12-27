/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
import TauCeti.RingTheory.MvPolynomial.JetPairing.Fischer.Basic

/-!
# Positive definiteness of the Fischer Gram matrix

The jet-pairing matrix of the standard bideterminant basis is positive definite over the real or
complex numbers: its quadratic form pairs a polynomial with its coefficientwise conjugate.

The comparison is classical contravariance (see Jantzen, *Representations of Algebraic Groups*,
II.8.17). The application to Fischer matrices of products of minors is described in
`New.weylGram_mul_fockPairing` in `Lib/GLn/SchurModule/GramMatrix.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

open MvPolynomial
open scoped Matrix ComplexOrder

namespace TauCeti.DualWeylModule

/-- Linear independence of the standard bideterminants makes their Fischer Gram matrix positive
definite over any `RCLike` field. The shape may have no tableaux in the given alphabet. -/
theorem posDef_jetPairingMatrix (𝕜 : Type*) [RCLike 𝕜] {N n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) : (jetPairingMatrix 𝕜 N μ hμ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨conjTranspose_jetPairingMatrix hμ, ?_⟩
  intro v hv
  let p : MvPolynomial (Fin N × Fin n) 𝕜 :=
    ∑ T, v T • bideterminant 𝕜 μ hμ (ssytFilling T)
  have hp : p ≠ 0 := by
    intro hp
    exact hv (funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_bideterminant_ssytFilling 𝕜 N μ hμ) _ hp))
  have h : (jetPairingMatrix 𝕜 N μ hμ).IsHermitian := conjTranspose_jetPairingMatrix hμ
  refine RCLike.pos_iff.mpr ⟨?_, RCLike.conj_eq_iff_im.mp (h.star_dotProduct_mulVec_comm v v)⟩
  rw [star_dotProduct_jetPairingMatrix_mulVec, ← fischerRe_apply]
  exact lt_of_le_of_ne (fischerRe_self_nonneg p) (Ne.symm (mt fischerRe_self_eq_zero.mp hp))

end TauCeti.DualWeylModule
