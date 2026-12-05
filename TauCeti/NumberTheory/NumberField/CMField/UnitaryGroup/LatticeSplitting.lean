/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projection

/-!
# Scalar stabilizers of split point lattices

At a finite place where a point lattice splits along an orthogonal decomposition, one can
scale one summand by an integral norm-one idele supported on that place and its conjugate.
It suffices to test that the projection onto the other summand preserves the lattice at the
given place. Self-adjointness in the moved frame then transports the test to the conjugate place.
This gives an integral element in the stabilizer coordinates, with unchanged support.

The stabilizer assertion follows `New.Grading.LatticeSplitsAt.conj_scalarFin_mem` in
`grh/src/New/UpperBound/Seesaw/Sandwich.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Sandwich.lean
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- A matrix that is self-adjoint for the finite Gram form is Hermitian in the moved
finite frame. -/
theorem isHermitian_conj_finiteFrame (g : finiteAdelicUnitaryGroup E ι) {P : Matrix ι ι 𝔸ᶠ[E]}
    (hP : Pᴴ * V.gram.map (algebraMap E 𝔸ᶠ[E]) = V.gram.map (algebraMap E 𝔸ᶠ[E]) * P) :
    ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P *
      (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E])).IsHermitian := by
  let F : GL ι 𝔸ᶠ[E] := V.frame.2 * g
  let J := V.gram.map (algebraMap E 𝔸ᶠ[E])
  have hJ : J.IsHermitian := V.isHermitian_gram.map (algebraMap E 𝔸ᶠ[E]) algebraMap_star_comm
  have hF : (F : Matrix ι ι 𝔸ᶠ[E])ᴴ * J * F = 1 :=
    star_mul_mul_mul_eq_of_mem_unitaryGroupOf V.star_mul_gram_mul_snd
      (unitaryGroupOf_one.ge g.property)
  have hinv : (F : Matrix ι ι 𝔸ᶠ[E])ᴴ * J = ↑F⁻¹ := by
    calc
      _ = ((F : Matrix ι ι 𝔸ᶠ[E])ᴴ * J * F) * ↑F⁻¹ := by
        rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = _ := by rw [hF, Matrix.one_mul]
  have hJP : (J * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hJ.eq]
    exact hP
  have hframe : V.frame.2 * (g : GL ι 𝔸ᶠ[E]) = F := rfl
  rw [hframe, ← hinv, Matrix.mul_assoc _ J P]
  exact isHermitian_conjTranspose_mul_mul _ hJP

/-- A matrix preserves the lattice on the part supported at `w` precisely when its matrix in the
moved finite frame has integral entries at `w`. Here the projection on that part is implemented
by multiplication with the adele supported at `w` and equal to one there. -/
theorem finiteLattice_indicatorOne_mulVec_mem_iff (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) (P : Matrix ι ι 𝔸ᶠ[E]) :
    (∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) {w} • (P *ᵥ y) ∈ V.finiteLattice g) ↔
    ∀ i j, ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P *
      (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E])) i j w ∈ w.adicCompletionIntegers E := by
  let F : GL ι 𝔸ᶠ[E] := V.frame.2 * g
  let M : Matrix ι ι 𝔸ᶠ[E] := (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P * (F : Matrix ι ι 𝔸ᶠ[E])
  have hcoords (z : ι → 𝔸ᶠ[E]) :
      (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        (FiniteAdeleRing.indicatorOne (K := E) {w} • (P *ᵥ ((F : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))) =
        FiniteAdeleRing.indicatorOne (K := E) {w} • (M *ᵥ z) := by
    simp only [mulVec_smul, mulVec_mulVec, M, Matrix.mul_assoc]
  constructor
  · intro h i j
    have hcol := (V.mem_finiteLattice_iff g _).1
      (h _ (V.mulVec_single_one_mem_finiteLattice g j)) i
    rw [hcoords, mulVec_single_one, Pi.smul_apply, smul_eq_mul] at hcol
    have hv := FiniteAdeleRing.mem_integralAdeles.1 hcol w
    rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.indicatorOne_apply_of_mem
      (Set.mem_singleton w), one_mul] at hv
    exact hv
  · intro h y hy
    let z := (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y
    have hyz : (F : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z = y := by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rw [← hyz, V.mem_finiteLattice_iff]
    intro i
    rw [hcoords, Pi.smul_apply, smul_eq_mul]
    refine FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_
    rcases eq_or_ne v w with rfl | hv
    · rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.indicatorOne_apply_of_mem
        (Set.mem_singleton v), one_mul, mulVec, dotProduct, ← FiniteAdeleRing.proj_apply, map_sum]
      refine sum_mem fun j _ ↦ ?_
      rw [map_mul, FiniteAdeleRing.proj_apply, FiniteAdeleRing.proj_apply]
      exact mul_mem (h i j)
        (FiniteAdeleRing.mem_integralAdeles.1 ((V.mem_finiteLattice_iff g _).1 hy j) v)
    · rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.indicatorOne_apply_of_notMem
        (fun h ↦ hv (Set.mem_singleton_iff.1 h)), zero_mul]
      exact zero_mem _

/-- At a place, preservation of the point lattice by a projection is equivalent to preservation
by the complementary projection. The equivalence does not require idempotence. -/
theorem finiteLattice_indicatorOne_sub_mulVec_mem_iff (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) (P : Matrix ι ι 𝔸ᶠ[E]) :
    (∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) {w} • ((1 - P) *ᵥ y) ∈ V.finiteLattice g) ↔
    (∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) {w} • (P *ᵥ y) ∈ V.finiteLattice g) := by
  have h (Q : Matrix ι ι 𝔸ᶠ[E]) (y : ι → 𝔸ᶠ[E]) (hy : y ∈ V.finiteLattice g)
      (hQ : FiniteAdeleRing.indicatorOne (K := E) {w} • (Q *ᵥ y) ∈ V.finiteLattice g) :
      FiniteAdeleRing.indicatorOne (K := E) {w} • ((1 - Q) *ᵥ y) ∈ V.finiteLattice g := by
    let e : FiniteAdeleRing.integralAdeles (𝓞 E) E :=
      ⟨_, FiniteAdeleRing.indicatorOne_mem_integralAdeles {w}⟩
    have hy' := (V.finiteLattice g).smul_mem e hy
    simpa only [Subalgebra.smul_def, sub_mulVec, one_mulVec, smul_sub, e] using
      (V.finiteLattice g).sub_mem hy' hQ
  refine ⟨fun hP y hy ↦ ?_, fun hP y hy ↦ h P y hy (hP y hy)⟩
  simpa only [sub_sub_cancel] using h (1 - P) y hy (hP y hy)

/-- An integral norm-one scalar supported on `{w, w.conjPlace}`, acting on the image of `P`
and fixing its kernel, gives an integral unitary element in the moved frame if the complementary
projection preserves the part of the point lattice at `w`. The element is trivial away from the
same pair. -/
theorem exists_integral_scalar_on_projection (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) {P : Matrix ι ι 𝔸ᶠ[E]} (hP₂ : IsIdempotentElem P)
    (hP : Pᴴ * V.gram.map (algebraMap E 𝔸ᶠ[E]) = V.gram.map (algebraMap E 𝔸ᶠ[E]) * P)
    (hL : ∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) {w} • ((1 - P) *ᵥ y) ∈ V.finiteLattice g)
    (u : unitary 𝔸ᶠ[E]) (hu : (u : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hsupp : ∀ v ∉ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))), (u : 𝔸ᶠ[E]) v = 1) :
    ∃ h : finiteAdelicUnitaryGroup E ι,
      (h : GL ι 𝔸ᶠ[E]).val = 1 + ((u : 𝔸ᶠ[E]) - 1) •
        ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P * (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E])) ∧
      h ∈ integralAdelicUnitaryGroup E ι ⊓
        finiteAdelicUnitaryGroup.supportedOn E ι {w, w.conjPlace} := by
  let F : GL ι 𝔸ᶠ[E] := V.frame.2 * g
  let M : Matrix ι ι 𝔸ᶠ[E] := (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P * (F : Matrix ι ι 𝔸ᶠ[E])
  have hM : M.IsHermitian := V.isHermitian_conj_finiteFrame g hP
  have hM₂ : IsIdempotentElem M := by
    have hcancel : (F : Matrix ι ι 𝔸ᶠ[E]) * (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) = 1 := Units.mul_inv F
    simp only [IsIdempotentElem, M, Matrix.mul_assoc, ← Matrix.mul_assoc (F : Matrix ι ι 𝔸ᶠ[E])
      (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]), hcancel, Matrix.one_mul, ← Matrix.mul_assoc P P, hP₂.eq]
  have hlocal := (V.finiteLattice_indicatorOne_sub_mulVec_mem_iff g w P).1 hL
  have hw (i j : ι) : M i j w ∈ w.adicCompletionIntegers E :=
    (V.finiteLattice_indicatorOne_mulVec_mem_iff g w P).1 hlocal i j
  have hwbar (i j : ι) : M i j w.conjPlace ∈ w.conjPlace.adicCompletionIntegers E := by
    rw [← hM.eq, conjTranspose_apply, FiniteAdeleRing.star_apply_conjPlace]
    exact (HeightOneSpectrum.adicCompletionCongr_mem_adicCompletionIntegers_iff _).2 (hw j i)
  let A : unitary (Matrix ι ι 𝔸ᶠ[E]) := ⟨_, hM.one_add_sub_one_smul_mem_unitary hM₂ u⟩
  let h : finiteAdelicUnitaryGroup E ι := ⟨Unitary.toUnits A, by
    rw [mem_unitarySubgroup_iff, Units.unitary_eq, Submonoid.mem_comap]
    exact A.property⟩
  have hA : (h : GL ι 𝔸ᶠ[E]).val = 1 + ((u : 𝔸ᶠ[E]) - 1) • M := rfl
  have hout (v) (hv : v ∉ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))) (i j : ι) :
      ((h : GL ι 𝔸ᶠ[E]).val i j) v = (1 : Matrix ι ι (v.adicCompletion E)) i j := by
    simp only [hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, FiniteAdeleRing.add_apply,
      FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, hsupp v hv,
      sub_self, zero_mul, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨h, hA, ⟨mem_integralAdelicUnitaryGroup_iff.2 fun i j ↦ ?_,
    finiteAdelicUnitaryGroup.mem_supportedOn_iff.2 fun v hv ↦ ?_⟩⟩
  · refine FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_
    have hone : ((1 : Matrix ι ι 𝔸ᶠ[E]) i j) v ∈ v.adicCompletionIntegers E := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    by_cases hv : v ∈ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
    · have hlocal : M i j v ∈ v.adicCompletionIntegers E := by
        rcases Set.mem_insert_iff.1 hv with rfl | hv
        · exact hw i j
        · rw [Set.mem_singleton_iff.1 hv]
          exact hwbar i j
      rw [hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, FiniteAdeleRing.add_apply,
        FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]
      have hu' := sub_mem (FiniteAdeleRing.mem_integralAdeles.1 hu v) (one_mem _)
      exact add_mem hone (mul_mem hu' hlocal)
    · rw [hout v hv]
      simp only [Matrix.one_apply]; split_ifs <;> simp
  · refine GeneralLinearGroup.ext fun i j ↦ ?_
    rw [finiteAdelicUnitaryGroup.proj_apply, hout v hv]
    rfl

end TauCeti.FramedHermitianSpace
