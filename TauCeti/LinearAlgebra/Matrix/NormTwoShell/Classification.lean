/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.RootPairing
public import TauCeti.LinearAlgebra.Matrix.PosSemidef.IntCast
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Gram.Spanning
import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Determinant
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced

/-!
# Gram classification of connected families of roots

A finite integral positive semidefinite matrix with diagonal two is a Gram matrix of generators
of a positive definite lattice. When the diagram is connected, the norm-two vectors form
an irreducible root system. A base identifies the lattice with a simply-laced root lattice.
This applies in particular to the matrix `2I + A` of a finite connected graph whose least
adjacency eigenvalue is at least `-2`.

`Matrix.PosSemidef.exists_dynkinType_gram` uses `Matrix.PosDef.normTwoShellRootPairing`,
Mathlib's `RootPairing.nonempty_base` and `TauCeti.existsUnique_dynkinType`. Uniqueness for
arbitrary spanning realizations follows from the rank and determinant of the lattice.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §§8.3.2–8.3.3.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Theorem 3.4.3.
-/

public section

open Matrix Set Submodule TauCeti

namespace Matrix.PosDef

variable {I : Type*} [Fintype I] {B : Matrix I I ℤ} (hB : B.PosDef)

/-- An irreducible norm-two shell spanning the integral lattice has simple roots that
generate the lattice and have the Gram matrix of a valid simply-laced Dynkin type. -/
theorem exists_cartanMatrix_of_normTwoShell {k : Type*} [Field k] [CharZero k]
    (hs : span ℤ B.normTwoShell = ⊤)
    (hirr : (hB.normTwoShellRootPairing k).IsIrreducible) :
    ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      ∃ U : Matrix I (Fin t.rank) ℤ, Uᴴ * B * U = t.cartanMatrix ∧
        span ℤ (range U.col) = ⊤ := by
  have := hB.finite_normTwoShell.to_subtype
  have := hB.isRootSystem_normTwoShellRootPairing k hs
  obtain ⟨b⟩ := (hB.normTwoShellRootPairing k).nonempty_base
  obtain ⟨t, ⟨ht, hb⟩, -⟩ := existsUnique_dynkinType b
  obtain ⟨e, he⟩ := (hasCartanType_iff b t).mp hb
  let v : b.support → I → ℤ := fun i ↦ i.val.val
  refine ⟨t, ht, (hb.isSimplyLaced_iff_of_valid ht).mp
    (hB.isSimplyLaced_cartanMatrix_normTwoShellRootPairing k b), (Matrix.of (v ∘ e.symm))ᵀ,
    ?_, ?_⟩
  · ext i j
    simpa only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
      pairingIn_normTwoShellRootPairing, Equiv.apply_symm_apply, conjTranspose_mul_mul_apply,
      star_trivial, col_transpose, row_of, Function.comp_apply, v] using he (e.symm i) (e.symm j)
  · rw [col_transpose, row_of, e.symm.surjective.range_comp]
    exact (hB.span_support_normTwoShellRootPairing k b).trans hs

end Matrix.PosDef

namespace Matrix.PosSemidef

/-- **Gram classification.** A finite positive semidefinite integral matrix with diagonal two
and connected diagram is the Gram matrix of a spanning family in the root lattice of
exactly one valid simply-laced Dynkin type. For a matrix known to be positive semidefinite
over the reals, use `Matrix.posSemidef_map_intCast_iff`. -/
theorem exists_dynkinType_gram {ι : Type*} [Finite ι] {M : Matrix ι ι ℤ}
    (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 2) (hconn : (diagramGraph M).Connected) :
    ∃! t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      ∃ f : ι → Fin t.rank → ℤ, (∀ i j, f i ⬝ᵥ t.cartanMatrix *ᵥ f j = M i j) ∧
        span ℤ (range f) = ⊤ := by
  obtain ⟨B, F, hB, hgram, hF⟩ := hM.exists_posDef_eq_conjTranspose_mul_mul
  have hpair (i j : ι) : F.col i ⬝ᵥ B *ᵥ F.col j = M i j := by
    simpa only [conjTranspose_mul_mul_apply, star_trivial] using congrFun (congrFun hgram.symm i) j
  let e : ι → B.normTwoShell := fun i ↦
    ⟨F.col i, mem_normTwoShell.mpr ((hpair i i).trans (hdiag i))⟩
  have hs : span ℤ B.normTwoShell = ⊤ :=
    top_unique (hF ▸ span_mono (range_subset_iff.mpr fun i ↦ (e i).property))
  have hroot : span ℚ (range ((hB.normTwoShellRootPairing ℚ).root ∘ e)) = ⊤ := by
    rw [PosDef.coe_root_normTwoShellRootPairing]
    exact span_range_piAlgebraMap_eq_top ℚ hF
  have hirr := hB.isIrreducible_normTwoShellRootPairing_of_span_eq_top ℚ e hroot (by
    have he : (Matrix.of fun i j ↦ (e i).val ⬝ᵥ B *ᵥ (e j).val) = M := Matrix.ext hpair
    rwa [he])
  obtain ⟨t, ht, hst, U, hU, hspan⟩ := hB.exists_cartanMatrix_of_normTwoShell hs hirr
  -- Lift the original generators to simple-root coordinates.
  rw [← range_mulVecLin] at hspan
  have hsurj := LinearMap.range_eq_top.mp hspan
  rw [coe_mulVecLin] at hsurj
  choose f hf using fun i ↦ hsurj (F.col i)
  have hC := posDef_map_intCast_iff.mp hst.posDef_map_intCast_cartanMatrix
  have hinj := U.mulVecLin_injective_of_conjTranspose_mul_mul_eq hU hC.mulVec_injective
  have hgen : span ℤ (range f) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := U.mulVecLin) hinj
    rw [Submodule.map_span, ← range_comp, Submodule.map_top, hspan,
      coe_mulVecLin, Function.comp_def, funext hf]
    exact hF
  have hp (i j : ι) : f i ⬝ᵥ t.cartanMatrix *ᵥ f j = M i j := by
    rw [← hU, conjTranspose_eq_transpose_of_trivial, dotProduct_transpose_mul_mul_mulVec,
      hf, hf, hpair]
  refine ⟨t, ⟨ht, hst, f, hp, hgen⟩, ?_⟩
  rintro u ⟨hu, hsu, g, hg, hgen'⟩
  exact DynkinType.eq_of_gram_eq hu ht hsu hst hgen' hgen fun i j ↦
    (hg i j).trans (hp i j).symm

end Matrix.PosSemidef
