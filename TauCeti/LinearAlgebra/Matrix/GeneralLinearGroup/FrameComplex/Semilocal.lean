/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.Module.Submodule.Union
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.Ideal.Operations

/-!
# Acyclicity of the frame complex over semilocal rings with infinite residue fields

Let `R` be a commutative ring with finitely many maximal ideals, all of whose residue fields are
infinite, such as an infinite field or a local ring with infinite residue field. Then the augmented
complex of unimodular frames of `Rⁿ` is exact in every degree `p < n`
(`TauCeti.frameSystem_chainComplex_exactAt_of_lt`). In van der Kallen's indexing, which puts the
frames of length `j + 1` in degree `j`, the frame complex is `(n - 2)`-acyclic. This is the
acyclicity which Suslin's spectral sequence for `GL_n` over such a ring needs, and the case
`s = 0` of van der Kallen's acyclicity theorem for rings of stable range `SR_(s+2)`, which a
semilocal ring satisfies; the hypothesis on the residue fields gives the shorter proof below.

The proof cones off cycles. Finitely many frames with fewer than `n` columns admit a common vector
in general position, prepending to each of them as a frame
(`TauCeti.exists_forall_of_vecCons_mem_unimodularFrames`), and prepending such a vector is a
contracting homotopy on the chains it is defined on
(`TauCeti.ColumnSystem.chainComplex_exactAt_of_exists_vecCons_mem`). For a frame `A` with left
inverse `B`, the vector `v` prepends to `A` as a frame as soon as `(1 - A B) v` is unimodular, that
is, lies outside `𝔪 Rⁿ` for every maximal ideal `𝔪`. Modulo `𝔪`, the projection `1 - A B` is
nonzero, since `A B` has rank at most the number of columns of `A`, so the vectors `v` violating
this for a given `𝔪` and `A` form a proper submodule containing `𝔪 Rⁿ`. Finitely many of these are
avoided at once when the residue fields are infinite
(`Submodule.exists_forall_notMem_of_smul_top_le`).

The hypothesis on the residue fields serves the proof, not the statement: over a finite field a
cycle may involve every vector, so that no vector in general position exists, while van der
Kallen's theorem gives the same range for every semilocal ring. The range is sharp: over a field
with `n = 1`, the difference of two nonzero scalars is a cycle in degree `1`, and there are no
frames with two columns to bound it.

Over any semilocal ring, `GL n R` acts transitively on the frames with `p` columns
(`TauCeti.isPretransitive_frameSystem`), every frame completing to a basis. So each term of the
frame complex is a transitive permutation representation, whose group homology Shapiro's lemma
computes from the stabiliser of one frame.

## Main results

* `TauCeti.isPretransitive_frameSystem`: over a semilocal ring, `GL n R` acts transitively on the
  frames of `Rⁿ` with `p` columns.
* `TauCeti.exists_forall_of_vecCons_mem_unimodularFrames`: over a semilocal ring with infinite
  residue fields, finitely many frames of `Rⁿ` with fewer than `n` columns admit a common vector
  prepending to each of them as a frame.
* `TauCeti.frameSystem_chainComplex_exactAt_of_lt`: over such a ring, the augmented complex of
  unimodular frames of `Rⁿ` is exact in every degree `p < n`.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Theorem 2.6 and Remark 2.7.3.
* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375.
* Yu. P. Nesterenko and A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n]

/-- Over a semilocal ring, `GL n R` acts transitively on the unimodular frames of `Rⁿ` with `p`
columns: every frame completes to a basis. -/
instance isPretransitive_frameSystem [Finite (MaximalSpectrum R)] [DecidableEq n] (p : ℕ) :
    MulAction.IsPretransitive (GL n R) ((frameSystem R n).carrier p) where
  exists_smul_eq A A' := by
    obtain ⟨B, hB⟩ : (A : Matrix n (Fin p) R) ∈ unimodularFrames R n (Fin p) := by
      simpa using A.property
    obtain ⟨B', hB'⟩ : (A' : Matrix n (Fin p) R) ∈ unimodularFrames R n (Fin p) := by
      simpa using A'.property
    obtain ⟨g, hg⟩ := exists_smul_eq_of_mul_eq_one hB hB'
    exact ⟨g, Subtype.ext (by simpa using hg)⟩

/-- **Vectors in general position.** Over a semilocal ring whose residue fields are all infinite,
finitely many unimodular frames `Aᵢ` of `Rⁿ` with fewer than `n` columns admit a common vector `v`
which prepends to each of them as a frame `(v, Aᵢ)`. -/
theorem exists_forall_of_vecCons_mem_unimodularFrames [Finite (MaximalSpectrum R)]
    [∀ 𝔪 : MaximalSpectrum R, Infinite (R ⧸ 𝔪.asIdeal)] {ι : Type*} [Finite ι] {p : ℕ}
    (hp : p < Fintype.card n) {A : ι → Matrix n (Fin p) R}
    (hA : ∀ i, A i ∈ unimodularFrames R n (Fin p)) :
    ∃ v : n → R, ∀ i, (of fun r ↦ vecCons (v r) (A i r)) ∈ unimodularFrames R n (Fin (p + 1)) := by
  classical
  choose B hB using hA
  -- `v` prepends to `Aᵢ` as soon as `(1 - Aᵢ Bᵢ) v` lies outside `𝔪 Rⁿ` for every `𝔪`
  let P (i : ι) : Matrix n n R := 1 - A i * B i
  let N (x : MaximalSpectrum R × ι) : Submodule R (n → R) :=
    Submodule.comap (P x.2).mulVecLin (x.1.asIdeal • ⊤)
  have hN (x : MaximalSpectrum R × ι) : N x ≠ ⊤ := by
    obtain ⟨𝔪, i⟩ := x
    intro hx
    -- otherwise `1 - Aᵢ Bᵢ` vanishes modulo `𝔪`, and `Aᵢ Bᵢ = 1` there exceeds the rank of `Aᵢ`
    let f := Ideal.Quotient.mk 𝔪.asIdeal
    have hP : f.mapMatrix (P i) = 0 := by
      ext r c
      have hc : Pi.single c 1 ∈ N (𝔪, i) := hx ▸ Submodule.mem_top
      have := (Pi.basisFun R n).mem_smul_top_iff.1 (Submodule.mem_comap.1 hc) r
      simpa [N, mulVec_single_one, Ideal.Quotient.eq_zero_iff_mem, f] using this
    have hP' : 1 = (A i).map f * (B i).map f := by
      simpa [P, sub_eq_zero, Matrix.map_sub, Matrix.map_one, Matrix.map_mul] using hP
    have hrank := ((A i).map f).rank_mul_le_left ((B i).map f)
    rw [← hP', rank_one] at hrank
    have := hrank.trans ((A i).map f).rank_le_card_width
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_smul_top_le N (fun x ↦ x.1.asIdeal)
    (fun x ↦ Submodule.smul_top_le_comap_smul_top _ _) hN
  refine ⟨v, fun i ↦ ?_⟩
  obtain ⟨g, hg⟩ := TauCeti.Module.isUnimodular_pi_iff.1
    (TauCeti.Module.isUnimodular_pi_iff_forall_notMem_smul_top.2 fun I hI h ↦
      hv (⟨I, hI⟩, i) (Submodule.mem_comap.2 h) : Module.IsUnimodular R (P i *ᵥ v))
  refine of_vecCons_mem_unimodularFrames (hB i) (f := g ᵥ* P i) ?_ ?_
  · simp [P, vecMul_vecMul, Matrix.sub_mul, Matrix.mul_assoc, hB i]
  · rw [← dotProduct_mulVec, dotProduct_comm]
    exact hg

/-- **Acyclicity of the frame complex over a semilocal ring with infinite residue fields.** The
augmented complex of unimodular frames of `Rⁿ` is exact in every degree `p < n`, that is, its
reduced homology vanishes in degrees `≤ n - 2` in van der Kallen's indexing. -/
theorem frameSystem_chainComplex_exactAt_of_lt [Finite (MaximalSpectrum R)]
    [∀ 𝔪 : MaximalSpectrum R, Infinite (R ⧸ 𝔪.asIdeal)] [DecidableEq n] (k : Type*) [Ring k]
    {p : ℕ} (hp : p < Fintype.card n) : ((frameSystem R n).chainComplex k).ExactAt p :=
  (frameSystem R n).chainComplex_exactAt_of_exists_vecCons_mem k fun s ↦
    (exists_forall_of_vecCons_mem_unimodularFrames hp
      (A := fun A : s ↦ ((A : (frameSystem R n).carrier p) : Matrix n (Fin p) R))
      fun A ↦ by simpa using (A : (frameSystem R n).carrier p).property).imp
        fun _ hv A hA ↦ by simpa using hv ⟨A, hA⟩

end TauCeti
