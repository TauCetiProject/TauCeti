/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Manifold.Quotient.Lattice
import TauCeti.Algebra.Module.ZLattice.Coordinates
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Symplectic.Manifold.Moser.Surface

/-!
# Area forms on tori and flat tori of the same area

Let `L ⊆ ℂ` be a full lattice. The flat torus `ℂ / L` carries the quotient
`L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm` of the area form of `ℂ`, and its area is
the covolume of `L`. This file proves that the area is the only invariant of a symplectic form on a
torus: a nondegenerate two-form `σ` on a surface diffeomorphic to a torus is the pullback of the
area form of `ℂ / L'` by a diffeomorphism, for *every* full lattice `L'` whose covolume is the
absolute value of the integral of `σ`.

A linear map matching bases of the lattices is a diffeomorphism of the tori. It respects the areas
up to sign, and the sign is corrected by the linear automorphism of `ℂ / L'` which exchanges two
basis vectors of `L'`. Two area forms with the same integral on a closed connected surface are
related by a diffeomorphism, by Moser's theorem
(`TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_eq_of_integralTopForm_eq`).

## Main results

* `Submodule.abs_integralTopForm_orbitRelQuotientSymplecticForm`: the area of `ℂ / L` is the
  covolume of `L`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_diffeomorph_mpullback_orbitRelQuotient_eq`:
  a symplectic torus is symplectomorphic to every flat torus of the same area.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.2 (Moser's argument).
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti TauCeti.ComplexManifold
open scoped ContDiff Manifold

namespace Submodule

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The area of a flat torus.** The integral of the area form of `ℂ / L`, for either orientation,
is the covolume of `L` up to sign. -/
theorem abs_integralTopForm_orbitRelQuotientSymplecticForm
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) (AddAction.orbitRel.Quotient L ℂ) (Fin 2)) :
    |integralTopForm o (L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm).val| =
      ZLattice.covolume L := by
  let o₀ : Manifold.Orientation 𝓘(ℝ, ℂ) (AddAction.orbitRel.Quotient L ℂ) (Fin 2) :=
    (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
  have key : integralTopForm o₀ (L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm).val =
      ZLattice.covolume L := by
    obtain ⟨l, hl⟩ := o₀.exists_lift
    let b := Free.chooseBasis ℤ L
    have hb := L.bijOn_orbitRelQuotient_mk_fundamentalDomain b
    have hD := ZSpan.fundamentalDomain_measurableSet (b.ofZLatticeBasis ℝ)
    have hc : IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ)
        (L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm).val) :=
      isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
    have hor (x : AddAction.orbitRel.Quotient L ℂ) : o₀.orientationAt x = Complex.orientation :=
      orientationAt_reindex_complexManifoldOrientation_complex _ x
    have h := integralTopForm_eq_oriented_parametrization l Complex.basisOneI
      (L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm).val
      ((L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm).isSmoothForm.integrableTopForm
        hc Complex.basisOneI)
      (Q := _root_.Quotient.mk (AddAction.orbitRel L ℂ)) hD (Z := ∅)
      ((isNullSet_iff _ _).2 fun _ _ _ ↦ by simp)
      (by rw [hb.image_eq, compl_empty]) hb.injOn (fun _ ↦ ContinuousLinearEquiv.refl ℝ ℂ)
      (fun z _ ↦ L.hasMFDerivAt_orbitRelQuotient_mk z)
      (fun z _ ↦ by
        rw [← Manifold.Orientation.orientationAt_mk, hl, hor]
        exact Equiv.congr_fun (Orientation.map_refl _) _)
    rw [← hl, h.2, ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZLattice.isAddFundamentalDomain b volume)]
    -- The form takes the value `1` on the frame `(1, i)`.
    trans ∫ _ in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), (1 : ℝ) ∂Complex.basisOneI.addHaar
    · refine setIntegral_congr_fun hD fun z _ ↦ ?_
      have h₁ := L.eval₂_orbitRelQuotientSymplecticForm_mk stdComplexSymplecticForm z 1 Complex.I
      refine (congrArg _ (funext fun i ↦ ?_)).trans
        ((SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (h₁.trans (by simp)))
      exact congrFun Complex.coe_basisOneI i
    · simp [Complex.addHaar_basisOneI]
  rcases o.eq_or_eq_neg o₀ with rfl | rfl
  · rw [key, abs_of_pos (ZLattice.covolume_pos L volume)]
  · rw [integralTopForm_neg, abs_neg, key, abs_of_pos (ZLattice.covolume_pos L volume)]

variable (L' : Submodule ℤ ℂ) [DiscreteTopology L'] [IsZLattice ℝ L']

/-- Bases of two lattices `L` and `L'` induce a linear automorphism of `ℂ` carrying `L` onto `L'`,
and hence a diffeomorphism of the tori. -/
private def basisDiffeomorph {ι : Type*} (b : Basis ι ℤ L) (b' : Basis ι ℤ L') :
    AddAction.orbitRel.Quotient L ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L' ℂ :=
  let A : ℂ ≃ₗ[ℝ] ℂ := (b.ofZLatticeBasis ℝ L).equiv (b'.ofZLatticeBasis ℝ L') (Equiv.refl ι)
  L.orbitRelQuotientDiffeomorph L' (A.restrictScalars ℤ) (L.map_equiv_ofZLatticeBasis L' b b' _)
    A.toContinuousLinearEquiv.contDiff A.symm.toContinuousLinearEquiv.contDiff

/-- A flat torus has an area-reversing diffeomorphism, exchanging two basis vectors of the
lattice. -/
private theorem exists_diffeomorph_mpullback_eq_neg :
    ∃ R : AddAction.orbitRel.Quotient L ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L ℂ,
      SmoothForm.mpullback R R.contMDiff
          (L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm) =
        -L.orbitRelQuotientSymplecticForm stdComplexSymplecticForm := by
  let b : Basis (Fin 2) ℤ L := finBasisOfFinrankEq ℤ L
    ((ZLattice.rank ℝ L).trans Complex.finrank_real_complex)
  let c := b.reindex (Equiv.swap 0 1)
  let R := basisDiffeomorph L L b c
  let A : ℂ ≃ₗ[ℝ] ℂ := (b.ofZLatticeBasis ℝ L).equiv (c.ofZLatticeBasis ℝ L) (Equiv.refl _)
  -- The linear map exchanges two basis vectors, so it reverses the area form of `ℂ`.
  have hA (u v : ℂ) : stdComplexSymplecticForm (A u) (A v) = -stdComplexSymplecticForm u v := by
    have h : stdComplexSymplecticForm.toBilinForm.compl₁₂ A.toLinearMap A.toLinearMap =
        -stdComplexSymplecticForm.toBilinForm := by
      refine LinearMap.ext_basis (b.ofZLatticeBasis ℝ L) (b.ofZLatticeBasis ℝ L) fun i j ↦ ?_
      have hb (i : Fin 2) : A (b i : ℂ) = b (Equiv.swap 0 1 i) := by
        rw [← b.ofZLatticeBasis_apply ℝ L]
        exact (Basis.equiv_apply ..).trans (by simp [c])
      have h₀ : A (b 0 : ℂ) = b 1 := by simpa using hb 0
      have h₁ : A (b 1 : ℂ) = b 0 := by simpa using hb 1
      fin_cases i <;> fin_cases j <;> simp [h₀, h₁, mul_comm]
    exact congr($h u v)
  have hR (z : ℂ) : R (_root_.Quotient.mk (AddAction.orbitRel L ℂ) z) =
      _root_.Quotient.mk (AddAction.orbitRel L ℂ) (A z) := by
    have h := L.coe_orbitRelQuotientDiffeomorph (n := ∞) L (A.restrictScalars ℤ)
      (L.map_equiv_ofZLatticeBasis L b c _) A.toContinuousLinearEquiv.contDiff
      A.symm.toContinuousLinearEquiv.contDiff
    exact (congrFun h _).trans (L.orbitRelQuotientCongr_mk L _ _ z)
  refine ⟨R, SmoothForm.mpullback_addQuotientMk_injective (G := L) ?_⟩
  have hAs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ A := A.toContinuousLinearEquiv.contDiff.contMDiff
  rw [map_neg, L.mpullback_mk_orbitRelQuotientSymplecticForm,
    SmoothForm.mpullback_mpullback_of_comp_eq _ _ hAs
      isLocalDiffeomorph_addQuotientMk.contMDiff (funext hR),
    L.mpullback_mk_orbitRelQuotientSymplecticForm]
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A z = A.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact A.toContinuousLinearEquiv.fderiv
  rw [SmoothForm.eval₂_mpullback, hd]
  rw [SmoothBundleForm.eval₂_neg]
  exact (stdComplexSymplecticForm.constSmooth_apply ..).trans ((hA u v).trans
    (congrArg Neg.neg (stdComplexSymplecticForm.constSmooth_apply z u v).symm))

end Submodule

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {σ : SmoothTwoForm I M} (L L' : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology L'] [IsZLattice ℝ L']

/-- **A symplectic torus is symplectomorphic to every flat torus of the same area.** Let `σ` be a
nondegenerate two-form on a compact connected surface `M` diffeomorphic to a torus. If the covolume
of the full lattice `L'` is the absolute value of the integral of `σ`, there is a diffeomorphism
`f : M → ℂ / L'` which pulls the area form of `ℂ / L'` back to `σ`. -/
theorem IsNondegenerate.exists_diffeomorph_mpullback_orbitRelQuotient_eq
    (hσ : σ.IsNondegenerate) (e : M ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L ℂ)
    (o : Manifold.Orientation I M (Fin 2))
    (h : |integralTopForm o σ.val| = ZLattice.covolume L') :
    ∃ f : M ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L' ℂ,
      SmoothForm.mpullback f f.contMDiff
        (L'.orbitRelQuotientSymplecticForm stdComplexSymplecticForm) = σ := by
  let τ : SmoothTwoForm 𝓘(ℝ, ℂ) (AddAction.orbitRel.Quotient L' ℂ) :=
    L'.orbitRelQuotientSymplecticForm stdComplexSymplecticForm
  have hτ : τ.IsNondegenerate := (L'.isSymplectic_orbitRelQuotientSymplecticForm _).isNondegenerate
  have hrank (K : Submodule ℤ ℂ) [DiscreteTopology K] [IsZLattice ℝ K] : finrank ℤ K = 2 :=
    (ZLattice.rank ℝ K).trans Complex.finrank_real_complex
  let f := e.trans (L.basisDiffeomorph L' (finBasisOfFinrankEq ℤ L (hrank L))
    (finBasisOfFinrankEq ℤ L' (hrank L')))
  -- It is enough to find a diffeomorphism to `ℂ / L'` pulling the area form back to an area form
  -- with the same integral as `σ`.
  have key (g : M ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L' ℂ)
      (hg : integralTopForm o (SmoothForm.mpullback g g.contMDiff τ).val =
        integralTopForm o σ.val) :
      ∃ f : M ≃ₘ⟮I, 𝓘(ℝ, ℂ)⟯ AddAction.orbitRel.Quotient L' ℂ,
        SmoothForm.mpullback f f.contMDiff τ = σ := by
    obtain ⟨φ, hφ⟩ := exists_diffeomorph_mpullback_eq_of_integralTopForm_eq hσ
      (hτ.isNondegenerate_mpullback_of_isLocalDiffeomorph g.isLocalDiffeomorph) o hg
    exact ⟨φ.trans g, (SmoothForm.mpullback_trans φ g τ).trans hφ⟩
  -- The area is invariant under diffeomorphisms, up to sign.
  have habs : |integralTopForm o (SmoothForm.mpullback f f.contMDiff τ).val| =
      |integralTopForm o σ.val| := by
    let o' : Manifold.Orientation 𝓘(ℝ, ℂ) (AddAction.orbitRel.Quotient L' ℂ) (Fin 2) :=
      (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L' ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
    have hf : Topology.IsOpenEmbedding f := f.toHomeomorph.isOpenEmbedding
    have hr : _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) τ.val ⊆ range f :=
      f.surjective.range_eq ▸ subset_univ _
    rw [h, ← L'.abs_integralTopForm_orbitRelQuotientSymplecticForm o', SmoothForm.coe_mpullback]
    rcases f.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt (by simp) o o'
      with ho | ho
    · rw [hf.integralTopForm_mpullback_of_isOrientationPreservingAt ho hr]
    · rw [hf.integralTopForm_mpullback_of_isOrientationReversingAt ho hr, abs_neg]
  rcases abs_eq_abs.1 habs with h' | h'
  · exact key f h'
  · -- Composing with an area-reversing diffeomorphism of the flat torus corrects the sign.
    obtain ⟨R, hR⟩ := L'.exists_diffeomorph_mpullback_eq_neg
    refine key (f.trans R) ?_
    have hneg (α : SmoothTwoForm I M) :
        integralTopForm o (-α).val = -integralTopForm o α.val :=
      (congrArg (integralTopForm o) (neg_one_smul ℝ α.val).symm).trans
        ((integralTopForm_smul o _ _).trans (neg_one_mul _))
    rw [SmoothForm.mpullback_trans, hR, map_neg, hneg, h', neg_neg]

end TauCeti.SmoothTwoForm
