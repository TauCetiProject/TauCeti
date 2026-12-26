/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.NormTwoShell.RootPairing
public import TauCeti.LinearAlgebra.Matrix.Gram.Spanning
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Determinant
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced

/-!
# Gram classification of connected families of roots

An integral positive semidefinite matrix with diagonal two is a Gram matrix of generators
of a positive definite lattice. When the diagram is connected, the norm-two vectors form
an irreducible root system. A base identifies the lattice with a simply-laced root lattice.
This applies in particular to the matrix `2I + A` of a connected graph whose least adjacency
eigenvalue is at least `-2`.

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

variable {I J : Type*} [Fintype I] {B : Matrix I I ℤ} (hB : B.PosDef)
  (K : Type*) [CommRing K] [CharZero K]

/-- The norm-two root system is irreducible if some integrally spanning family of shell
vectors has connected Gram diagram. The family may contain repeated roots. -/
theorem isIrreducible_normTwoShellRootPairing_of_span_eq_top (k : Type*) [Field k] [CharZero k]
    (e : J → B.normTwoShell)
    (hspan : span ℤ (range fun j ↦ (e j).val) = ⊤)
    (hconn : (diagramGraph (Matrix.of fun i j ↦ (e i).val ⬝ᵥ B *ᵥ (e j).val)).Connected) :
    (hB.normTwoShellRootPairing k).IsIrreducible := by
  let P := hB.normTwoShellRootPairing k
  have hs : span ℤ B.normTwoShell = ⊤ :=
    top_unique (hspan ▸ span_mono (range_subset_iff.mpr fun j ↦ (e j).property))
  have := hB.isRootSystem_normTwoShellRootPairing k hs
  have hr : span k (range (P.root ∘ e)) = ⊤ := by
    have he : P.root ∘ e = fun j ↦ Pi.algebraMap I ℤ k (e j).val := by
      ext j i
      simp [P, piAlgebraMap_apply]
    rw [he]
    exact span_range_piAlgebraMap_eq_top k hspan
  -- Coroots are obtained by applying the same linear map to every root.
  let L := (Pi.algebraMap I ℤ k).comp B.mulVecLin
  have hc' (a : B.normTwoShell) : P.coroot a = L a.val := by
    ext i
    simp [P, L, piAlgebraMap_apply]
  have hc : P.coroot ∘ e = L ∘ (fun j ↦ (e j).val) := funext fun j ↦ hc' (e j)
  refine RootPairing.isIrreducible_of_connected_diagramGraph_pairingIn e hr ?_ ?_
  · rw [eq_top_iff, ← RootPairing.IsRootSystem.span_coroot_eq_top (P := P), span_le]
    rintro _ ⟨a, rfl⟩
    rw [hc', hc, range_comp]
    apply Submodule.span_le_restrictScalars ℤ k
    rw [← Submodule.map_span, hspan, Submodule.map_top]
    exact LinearMap.mem_range_self L _
  · simpa only [P, pairingIn_normTwoShellRootPairing] using hconn

/-- In any base of the norm-two root pairing, the underlying integer vectors of the
simple roots generate the same lattice as the entire shell. -/
theorem span_support_normTwoShellRootPairing (b : (hB.normTwoShellRootPairing K).Base) :
    span ℤ (range fun i : b.support ↦ i.val.val) = span ℤ B.normTwoShell := by
  let L := Pi.algebraMap I ℤ K
  have hr : ⇑(hB.normTwoShellRootPairing K).root = L ∘ Subtype.val := by
    ext a i
    simp [L, piAlgebraMap_apply]
  apply Submodule.map_injective_of_injective (piAlgebraMap_injective (κ := I) (R := ℤ) K)
  have h := b.span_int_root_support
  rw [hr, range_comp, Subtype.range_val, image_comp] at h
  rw [Submodule.map_span, Submodule.map_span]
  simpa only [← Function.comp_def, range_comp, Subtype.range_coe_subtype, Finset.setOfPred_mem, L]
    using h

/-- Every base of a norm-two shell has simply-laced Cartan matrix. -/
theorem isSimplyLaced_cartanMatrix_normTwoShellRootPairing [IsDomain K]
    (b : (hB.normTwoShellRootPairing K).Base) : b.cartanMatrix.IsSimplyLaced := by
  have := hB.finite_normTwoShell.to_subtype
  intro i j hij
  have hne : i.val.val ≠ -j.val.val := by
    intro he
    apply b.root_ne_neg_of_ne i.property j.property (mt Subtype.ext hij)
    ext x
    simp [he]
  have hle := b.cartanMatrix_le_zero_of_ne i j hij
  have hge := hB.neg_one_le_dotProduct_mulVec i.val.property j.val.property hne
  simp only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    pairingIn_normTwoShellRootPairing] at hle ⊢
  omega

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

namespace TauCeti.DynkinType

/-- The pairings of an integrally spanning family determine the valid simply-laced type,
even if the generators are dependent. -/
theorem eq_of_gram_eq {ι : Type*} {t u : DynkinType} (ht : t.Valid)
    (hu : u.Valid) (hst : t.IsSimplyLaced) (hsu : u.IsSimplyLaced)
    {f : ι → Fin t.rank → ℤ} {g : ι → Fin u.rank → ℤ}
    (hf : span ℤ (range f) = ⊤) (hg : span ℤ (range g) = ⊤)
    (heq : ∀ i j, f i ⬝ᵥ t.cartanMatrix *ᵥ f j = g i ⬝ᵥ u.cartanMatrix *ᵥ g j) :
    t = u := by
  have h := (posDef_map_intCast_iff.mp hst.posDef_map_intCast_cartanMatrix)
  have h' := (posDef_map_intCast_iff.mp hsu.posDef_map_intCast_cartanMatrix)
  obtain ⟨hr, hd⟩ := h.card_eq_and_det_eq_of_gram_eq (F := (Matrix.of f)ᵀ)
    (G := (Matrix.of g)ᵀ) h' (by rwa [col_transpose, row_of]) (by rwa [col_transpose, row_of])
    (by ext i j; simpa only [conjTranspose_mul_mul_apply, star_trivial, col_transpose, row_of]
      using heq i j)
  refine eq_of_valid_of_rank_eq_of_det_eq_of_occCount_eq ht hu (by simpa using hr) hd ?_
  simp [rootLength_eq_one_of_isSimplyLaced hst,
    rootLength_eq_one_of_isSimplyLaced hsu]

end TauCeti.DynkinType

namespace Matrix.PosSemidef

/-- **Gram classification.** A positive semidefinite integral matrix with diagonal two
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
  have hirr := hB.isIrreducible_normTwoShellRootPairing_of_span_eq_top ℚ e hF (by
    have he : (Matrix.of fun i j ↦ (e i).val ⬝ᵥ B *ᵥ (e j).val) = M := Matrix.ext hpair
    rwa [he])
  obtain ⟨t, ht, hst, U, hU, hspan⟩ := hB.exists_cartanMatrix_of_normTwoShell hs hirr
  -- Lift the original generators to simple-root coordinates.
  rw [← range_mulVecLin, LinearMap.range_eq_top, coe_mulVecLin] at hspan
  choose f hf using fun i ↦ hspan (F.col i)
  have hinj : Function.Injective U.mulVec := by
    have hC := posDef_map_intCast_iff.mp hst.posDef_map_intCast_cartanMatrix
    rw [← hU] at hC
    intro x y hxy
    apply hC.mulVec_injective
    simp only [← mulVec_mulVec, hxy]
  have hgen : span ℤ (range f) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := U.mulVecLin) hinj
    rw [Submodule.map_span, ← range_comp, Submodule.map_top, LinearMap.range_eq_top.mpr hspan,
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
