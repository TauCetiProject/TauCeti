/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
import TauCeti.Algebra.Homology.Embedding.TruncLE
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Scalar extension and truncation of complexes of modules

Inside the truncation range, an interior term is an original term and a boundary term is a
cycle module. Outside the range, the term is zero. When an integer-indexed cochain complex is
exact above `n` and its cycles above `n` are flat, the inclusion of its truncation at `n` stays a
quasi-isomorphism after arbitrary scalar extension. Only the quotient complex is used in this
comparison, so the terms in degrees `≤ n` need not be flat.

For a complex of flat modules, exactness modulo finitely generated ideals in each degree `> n + 1`
supplies the flat cycles above `n`. Over a Noetherian ring this allows the construction of a
bounded finite projective model when the source is bounded below and its cohomology is finite and
bounded above, even if the terms of the source are nonzero in arbitrarily high degrees.

## References

* `HomologicalComplex.flat_truncLE_X` and the scalar extension comparison adapt the flat
  truncation of Axel Delaval, Jie Xu, and
  Shitan Xu in the Jacobian formalization's
  [FlatCycles](https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/Algebra/Homology/CochainComplex/FlatCycles.lean)
  and [FlatTruncation](https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/Algebra/Homology/CochainComplex/FlatTruncation.lean).
-/

public section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace HomologicalComplex

variable {R : Type u} [CommRing R]

/-- Flatness of a term of the canonical truncation from above depends only on its corresponding
interior term or boundary cycle module, when the degree is in the image of the embedding. -/
theorem flat_truncLE_X {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex (ModuleCat.{v} R) c') (e : c.Embedding c') [e.IsTruncLE] (i' : ι')
    (hFlat : ∀ i, e.f i = i' → ¬ e.BoundaryLE i → Module.Flat R (K.X i'))
    (hCycle : ∀ i, e.f i = i' → e.BoundaryLE i → Module.Flat R (K.cycles i')) :
    Module.Flat R ((K.truncLE e).X i') := by
  classical
  by_cases h : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := h
    by_cases hb : e.BoundaryLE i
    · have := hCycle i hi hb
      exact Module.Flat.of_linearEquiv (K.truncLEXIsoCycles e hi hb).toLinearEquiv
    · have := hFlat i hi hb
      exact Module.Flat.of_linearEquiv (K.truncLEXIso e hi hb).toLinearEquiv
  · have hzero := (K.truncLE e).isZero_X_of_isStrictlySupported e i' (fun i hi ↦ h ⟨i, hi⟩)
    have := ModuleCat.subsingleton_of_isZero hzero
    exact Module.Flat.of_free

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- An integer-indexed canonical truncation from above is flat at `i` if the original term is
flat when `i < n` and the cycle module is flat when `i = n`. -/
theorem flat_truncLE_X (K : CochainComplex (ModuleCat.{v} R) ℤ) (n i : ℤ)
    (hFlat : i < n → Module.Flat R (K.X i))
    (hCycle : i = n → Module.Flat R (K.cycles i)) : Module.Flat R ((K.truncLE n).X i) := by
  refine HomologicalComplex.flat_truncLE_X K (ComplexShape.embeddingUpIntLE n) i ?_ ?_
  · intro j hj hboundary
    rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff] at hboundary
    simp only [ComplexShape.embeddingUpIntLE_f] at hj
    exact hFlat (by omega)
  · intro j hj hboundary
    rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff] at hboundary
    simp only [ComplexShape.embeddingUpIntLE_f] at hj
    exact hCycle (by omega)

/-- If `K` is exact and has flat cycles strictly above `n`, then the inclusion `K.truncLE n ⟶ K`
remains a quasi-isomorphism after arbitrary extension of scalars. -/
theorem quasiIso_extendScalars_ιTruncLE_of_flat_cycles
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) [K.IsLE n]
    (hFlat : ∀ i, n < i → Module.Flat R (K.cycles i))
    {S : Type v} [CommRing S] (f : R →+* S) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n)) := by
  let T := K.shortComplexTruncLE n
  let Q := T.X₃
  let F := ModuleCat.extendScalars f
  have hT := K.shortComplexTruncLE_shortExact n
  have hTi := (shortExact_iff_degreewise_shortExact T).1 hT
  have hQ : Q.Acyclic := hT.acyclic_X₃ inferInstance
  have h₀ (i : ℤ) (hi : i < n) : IsZero (Q.X i) := (hTi i).isIso_f_iff.1
    (isIso_ιTruncLE_f K _ (i := (n - i).toNat) (by simp; omega)
      (by rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff]; omega))
  have hZ₀ (i : ℤ) (hi : i ≤ n) : IsZero (Q.cycles i) := by
    have := epi_toCycles_of_exactAt (hQ i) (i := i - 1) (by simp)
    exact (h₀ (i - 1) (by omega)).of_epi (Q.toCycles (i - 1) i)
  have hZ (i : ℤ) : Module.Flat R (Q.cycles i) := by
    by_cases hi : n < i
    · have : Module.Flat R (T.X₂.cycles i) := hFlat i hi
      have hg (j : ℤ) (hj : n < j) : IsIso (T.g.f j) :=
        (hTi j).isIso_g_iff.2 ((K.truncLE n).isZero_of_isStrictlyLE n j hj)
      have : IsIso (T.g.f ((ComplexShape.up ℤ).next i)) := hg _ (by simp; omega)
      have : IsIso (cyclesMap T.g i) := ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
        ((shortComplexFunctor _ _ i).map T.g) (hg i hi) (by
          rw [shortComplexFunctor_map_τ₃]
          infer_instance)
      exact Module.Flat.of_linearEquiv (asIso (cyclesMap T.g i)).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero (hZ₀ i (le_of_not_gt hi))
      exact Module.Flat.of_free
  have hX (i : ℤ) : Module.Flat R (Q.X i) := by
    have := hZ i
    have := hZ (i + 1)
    have hS := Q.shortExact_mk_iCycles_toCycles i (i + 1) (by simp) (hQ (i + 1))
    exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
      |>.flat_of_injective_of_surjective hS.moduleCat_injective_f hS.moduleCat_surjective_g
  have hFT : (T.map (F.mapHomologicalComplex (.up ℤ))).ShortExact := by
    refine shortExact_of_degreewise_shortExact _ fun i ↦ ?_
    have := hX i
    exact (hTi i).map_extendScalars f
  exact hFT.quasiIso_f_iff.2 (acyclic_mapHomologicalComplex_extendScalars_of_flat_cycles f Q hZ hQ)

/-- Exactness modulo finitely generated ideals above degree `n + 1` suffices to preserve the
truncation inclusion under scalar extension if the complex is exact and flat above `n`. -/
theorem quasiIso_extendScalars_ιTruncLE_of_lTensor_quotient_exact
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) [K.IsLE n]
    (hFlat : ∀ i, n < i → Module.Flat R (K.X i))
    (hI : ∀ i : ℤ, n < i → ∀ ⦃I : Ideal R⦄, I.FG → Function.Exact
      ((K.d i (i + 1)).hom.lTensor (R ⧸ I))
      ((K.d (i + 1) (i + 1 + 1)).hom.lTensor (R ⧸ I)))
    {S : Type v} [CommRing S] (f : R →+* S) :
    QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map (K.ιTruncLE n)) :=
  K.quasiIso_extendScalars_ιTruncLE_of_flat_cycles n (fun i hi ↦
    have : K.IsLE i := (K.isLE_iff i).2 fun j hj ↦ K.exactAt_of_isLE n j (hi.trans hj)
    K.flat_cycles_of_isLE_of_lTensor_quotient_exact i
      (fun j hj _ ↦ hFlat j (hi.trans_le hj)) (hI i hi)) f

/-- A complex of flat modules with finitely generated cohomology over a Noetherian ring has a
finite projective model in degrees `[a, b]` if it vanishes below `a`, is exact above `b`, and
stays exact above `b + 1` modulo finitely generated ideals. The model compares to the original
complex by a quasi-isomorphism after arbitrary scalar extension. -/
theorem exists_quasiIso_finite_projective_of_isLE_of_lTensor_quotient_exact [IsNoetherianRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsLE b]
    (hFlat : ∀ i, Module.Flat R (K.X i)) (hK : ∀ i, Module.Finite R (K.homology i))
    (hI : ∀ i : ℤ, b < i → ∀ ⦃I : Ideal R⦄, I.FG → Function.Exact
      ((K.d i (i + 1)).hom.lTensor (R ⧸ I))
      ((K.d (i + 1) (i + 1 + 1)).hom.lTensor (R ⧸ I))) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (ψ : P ⟶ K), P.IsStrictlyGE a ∧
      P.IsStrictlyLE b ∧ (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
      QuasiIso ψ ∧ ∀ (S : Type v) [CommRing S] (f : R →+* S),
        QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map ψ) := by
  let L := K.truncLE b
  let ι := K.ιTruncLE b
  have hι : QuasiIso ι := (K.quasiIso_ιTruncLE_iff b).2 inferInstance
  have : L.IsStrictlyGE a := (L.isStrictlyGE_iff a).2 fun i hi ↦ by
    have : Mono (ι.f i) := ((shortExact_iff_degreewise_shortExact _).1
      (K.shortComplexTruncLE_shortExact b) i).mono_f
    exact (K.isZero_of_isStrictlyGE a i hi).of_mono (ι.f i)
  have hZ : Module.Flat R (K.cycles b) := by
    have : K.IsLE (b + 1) := (K.isLE_iff (b + 1)).2 fun j hj ↦
      K.exactAt_of_isLE b j (by omega)
    have h := K.flat_cycles_of_isLE_of_lTensor_quotient_exact (b + 1)
      (fun j _ _ ↦ hFlat j) (hI (b + 1) (by omega))
    exact K.flat_cycles_of_exactAt_of_flat_cycles (j := b + 1) (by omega)
      (fun j _ _ ↦ hFlat j) (fun j hj _ ↦ K.exactAt_of_isLE b j hj) h
  have hL (i : ℤ) : Module.Flat R (L.X i) :=
    K.flat_truncLE_X b i (fun _ ↦ hFlat i) (fun hi ↦ hi.symm ▸ hZ)
  have hLF (i : ℤ) : Module.Finite R (L.homology i) :=
    have := hK i
    Module.Finite.equiv (isoOfQuasiIsoAt ι i).symm.toLinearEquiv
  obtain ⟨P, ψ, hP₀, hP₁, hP, hψ, hψF⟩ := L.exists_quasiIso_finite_projective a b hL hLF
  refine ⟨P, ψ ≫ ι, hP₀, hP₁, hP, quasiIso_comp _ _, fun S _ f ↦ ?_⟩
  have := hψF S f
  have := K.quasiIso_extendScalars_ιTruncLE_of_lTensor_quotient_exact b (fun i _ ↦ hFlat i) hI f
  rw [Functor.map_comp]
  exact quasiIso_comp _ _

end CochainComplex
