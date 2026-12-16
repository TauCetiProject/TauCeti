/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Scalar stabilizers of split point lattices

At places where a point lattice splits along an orthogonal decomposition, one can scale one
summand by an integral norm-one idele trivial outside those places and their conjugates.
It suffices to test that the projection onto the other summand preserves the lattice at the
original places. Self-adjointness in the moved frame transports the test to the conjugate places.
The resulting element is integral in the moved frame and trivial off that union.

The stabilizer assertion follows `New.Grading.LatticeSplitsAt.conj_scalarFin_mem` in
`grh/src/New/UpperBound/Seesaw/Sandwich.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Sandwich.lean
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- Let `P` be an idempotent self-adjoint for the finite Gram form. Suppose `1 - P` preserves
the point lattice on `S`. An integral norm-one scalar acting on the image of `P` and fixing
its kernel gives an integral unitary element in the moved frame, trivial outside `S` and its
conjugate, provided the scalar is trivial there. -/
theorem exists_mem_integralAdelicUnitaryGroup_inf_supportedOn_of_projection
    (V : FramedHermitianSpace E s) (g : finiteAdelicUnitaryGroup E ι)
    (S : Set (HeightOneSpectrum (𝓞 E))) {P : Matrix ι ι 𝔸ᶠ[E]} (hP₂ : IsIdempotentElem P)
    (hP : Pᴴ * V.gram.map (algebraMap E 𝔸ᶠ[E]) = V.gram.map (algebraMap E 𝔸ᶠ[E]) * P)
    (hL : ∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) S • ((1 - P) *ᵥ y) ∈ V.finiteLattice g)
    (u : unitary 𝔸ᶠ[E]) (hu : (u : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hsupp : ∀ v ∉ S ∪ conjPlace ⁻¹' S, (u : 𝔸ᶠ[E]) v = 1) :
    ∃ h : finiteAdelicUnitaryGroup E ι,
      (h : GL ι 𝔸ᶠ[E]).val = 1 + ((u : 𝔸ᶠ[E]) - 1) •
        ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P * (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E])) ∧
      h ∈ integralAdelicUnitaryGroup E ι ⊓
        finiteAdelicUnitaryGroup.supportedOn E ι (S ∪ conjPlace ⁻¹' S) := by
  let F : GL ι 𝔸ᶠ[E] := V.frame.2 * g
  let M := (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P * (F : Matrix ι ι 𝔸ᶠ[E])
  have hM : M.IsHermitian :=
    (F.isHermitian_inv_mul_mul_iff (V.star_mul_gram_mul_finiteFrame g)).2 hP
  have hM₂ : IsIdempotentElem M := by
    simpa only [GeneralLinearGroup.innerAut_apply, inv_inv, M] using
      hP₂.map (GeneralLinearGroup.innerAut F⁻¹)
  have hentries := (V.indicatorOne_smul_mulVec_mem_finiteLattice_iff g S P).1
    ((V.indicatorOne_smul_one_sub_mulVec_mem_finiteLattice_iff g S P).1 hL)
  have hlocal (v) (hv : v ∈ S ∪ conjPlace ⁻¹' S) (i j : ι) :
      M i j v ∈ v.adicCompletionIntegers E := by
    rcases hv with hv | hv
    · exact hentries v hv i j
    · rw [← v.conjPlace_conjPlace, ← hM.eq, conjTranspose_apply,
        FiniteAdeleRing.star_apply_conjPlace]
      exact (HeightOneSpectrum.adicCompletionCongr_mem_adicCompletionIntegers_iff _).2
        (hentries v.conjPlace hv j i)
  have hproj : IsStarProjection M := ⟨hM₂, isHermitian_iff_isSelfAdjoint.1 hM⟩
  let A : unitary (Matrix ι ι 𝔸ᶠ[E]) :=
    ⟨_, hproj.smul_add_one_sub_mem_unitary u.property⟩
  let h : finiteAdelicUnitaryGroup E ι := unitarySubgroupUnitsEquiv.symm A
  have hA : (h : GL ι 𝔸ᶠ[E]).val = 1 + ((u : 𝔸ᶠ[E]) - 1) • M := calc
    _ = (u : 𝔸ᶠ[E]) • M + (1 - M) := val_unitarySubgroupUnitsEquiv_symm_apply_coe A
    _ = _ := by rw [sub_smul, one_smul, add_sub_left_comm]
  have hentry (v : HeightOneSpectrum (𝓞 E)) (i j : ι) :
      ((h : GL ι 𝔸ᶠ[E]).val i j) v =
        (1 : Matrix ι ι (v.adicCompletion E)) i j + ((u : 𝔸ᶠ[E]) v - 1) * M i j v := by
    simp only [hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, FiniteAdeleRing.add_apply,
      FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have hoff (v) (hv : v ∉ S ∪ conjPlace ⁻¹' S) (i j : ι) :
      (h : GL ι 𝔸ᶠ[E]).val i j v = (1 : Matrix ι ι (v.adicCompletion E)) i j := by
    rw [hentry, hsupp v hv, sub_self, zero_mul, add_zero]
  refine ⟨h, hA, ⟨mem_integralAdelicUnitaryGroup_iff.2 fun i j ↦ ?_,
    finiteAdelicUnitaryGroup.mem_supportedOn_iff.2 fun v hv ↦ ?_⟩⟩
  · refine FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_
    have hone : (1 : Matrix ι ι (v.adicCompletion E)) i j ∈ v.adicCompletionIntegers E := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    by_cases hv : v ∈ S ∪ conjPlace ⁻¹' S
    · rw [hentry]
      exact add_mem hone (mul_mem (sub_mem (FiniteAdeleRing.mem_integralAdeles.1 hu v) (one_mem _))
        (hlocal v hv i j))
    · rwa [hoff v hv i j]
  · refine GeneralLinearGroup.ext fun i j ↦ ?_
    simpa only [finiteAdelicUnitaryGroup.proj_apply, Units.val_one] using hoff v hv i j

/-- For a graded Gram matrix, the moved-frame conjugate of the scalar on the first block
is integral and supported on `S` and its conjugate if the projection to the string block
preserves the point lattice on `S` and the integral norm-one scalar is trivial off that union. -/
theorem frameEquiv_gradedInclusion_scalarHom_mem_integralAdelicUnitaryGroup_inf_supportedOn
    {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {t : X ⊕ Fin n → ℤˣ}
    (V : FramedHermitianSpace E t) (g : finiteAdelicUnitaryGroup E (X ⊕ Fin n))
    {N : 𝔸ᶠ[E]} (hgram : V.gram.map (algebraMap E 𝔸ᶠ[E]) = gradedGram X n N)
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (hL : ∀ y ∈ V.finiteLattice g, FiniteAdeleRing.indicatorOne (K := E) S •
      (fromBlocks (0 : Matrix X X 𝔸ᶠ[E]) 0 0 (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[E]) *ᵥ y) ∈
        V.finiteLattice g)
    (u : unitary 𝔸ᶠ[E]) (hu : (u : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hsupp : ∀ v ∉ S ∪ conjPlace ⁻¹' S, (u : 𝔸ᶠ[E]) v = 1) :
    Subgroup.inclusion (unitaryGroupOf_one.le)
      (unitaryGroupOf.frameEquiv (hgram ▸ V.star_mul_gram_mul_finiteFrame g)
        (gradedInclusion X n N (UnitaryGroup.scalarHom X 𝔸ᶠ[E] u))) ∈
      integralAdelicUnitaryGroup E (X ⊕ Fin n) ⊓
        finiteAdelicUnitaryGroup.supportedOn E (X ⊕ Fin n) (S ∪ conjPlace ⁻¹' S) := by
  let P := fromBlocks (1 : Matrix X X 𝔸ᶠ[E]) 0 0 (0 : Matrix (Fin n) (Fin n) 𝔸ᶠ[E])
  have hP₂ : IsIdempotentElem P :=
    IsIdempotentElem.fromBlocks_zero₁₂_zero₂₁ IsIdempotentElem.one IsIdempotentElem.zero
  have hP : Pᴴ * V.gram.map (algebraMap E 𝔸ᶠ[E]) = V.gram.map (algebraMap E 𝔸ᶠ[E]) * P := by
    rw [hgram, gradedGram_eq_fromBlocks]
    simp [P, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hcompl : 1 - P = fromBlocks 0 0 0 (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[E]) := by
    apply sub_eq_iff_eq_add.mpr
    dsimp only [P]
    rw [fromBlocks_add]
    simp
  obtain ⟨h, hh, hmem⟩ := V.exists_mem_integralAdelicUnitaryGroup_inf_supportedOn_of_projection
    g S hP₂ hP (by simpa only [hcompl] using hL) u hu hsupp
  let a := gradedInclusion X n N (UnitaryGroup.scalarHom X 𝔸ᶠ[E] u)
  let k := Subgroup.inclusion (unitaryGroupOf_one.le)
    (unitaryGroupOf.frameEquiv (hgram ▸ V.star_mul_gram_mul_finiteFrame g) a)
  -- Identify the scalar in the moved frame with the witness from the projection theorem.
  suffices heq : h = k by
    rw [heq] at hmem
    exact hmem
  apply Subtype.ext
  apply Units.ext
  rw [hh]
  -- Before the change of frame, the graded scalar scales the first block and fixes the string.
  have hblock : ((a : GL (X ⊕ Fin n) 𝔸ᶠ[E]) : Matrix (X ⊕ Fin n) (X ⊕ Fin n) 𝔸ᶠ[E]) =
      1 + ((u : 𝔸ᶠ[E]) - 1) • P := by
    simp only [a, coe_gradedInclusion, UnitaryGroup.coe_scalarHom]
    have hscalar : (1 : Matrix X X 𝔸ᶠ[E]) + ((u : 𝔸ᶠ[E]) - 1) • 1 =
        scalar X (u : 𝔸ᶠ[E]) := calc
      _ = (1 + ((u : 𝔸ᶠ[E]) - 1)) • (1 : Matrix X X 𝔸ᶠ[E]) := by rw [add_smul, one_smul]
      _ = _ := by simp [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
    dsimp only [P]
    rw [fromBlocks_smul, ← fromBlocks_one, fromBlocks_add]
    simp [hscalar]
  let F : GL (X ⊕ Fin n) 𝔸ᶠ[E] := V.frame.2 * g
  -- Conjugation is an algebra automorphism, so it only changes the projection in this formula.
  symm
  calc
    _ = GeneralLinearGroup.innerAut F⁻¹ ((a : GL (X ⊕ Fin n) 𝔸ᶠ[E]) :
          Matrix (X ⊕ Fin n) (X ⊕ Fin n) 𝔸ᶠ[E]) := by
      simp only [k, Subgroup.coe_inclusion, unitaryGroupOf.coe_frameEquiv, Units.val_mul,
        GeneralLinearGroup.innerAut_apply, inv_inv, F]
    _ = _ := by rw [hblock, map_add, map_one, map_smul, GeneralLinearGroup.innerAut_apply, inv_inv]

end TauCeti.FramedHermitianSpace
