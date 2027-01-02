/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PatchPresentation
public import TauCeti.RingTheory.Henselization.Separable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.PatchPolynomial
import TauCeti.FieldTheory.Minpoly.TorsionFree
import TauCeti.RingTheory.Henselization.SimpleRoot

/-!
# Embedding loci in the henselizations of valued fields

Let `F` be a field and `E/F` a finite extension. The valuations `w` of `F` for which `E`
embeds into the henselization of `F` at `w` form an open set for the patch topology on the
valuation spectrum of `F`. For an arbitrary extension `E/F`, this set is empty unless `E/F` is
separable. At a fixed valuation `w`, an embedding into its henselization exists exactly when
there is an embedding into every henselian valued extension in the universe of `F` whose
valuation subring restricts to that of `w`. In particular, the locus is independent of the
choice of henselization.

## Main results

* `TauCeti.ValuationSpectrum.isOpen_patchTopology_setOf_nonempty_algHom_henselizationField`:
  the embedding locus is patch open.
* `TauCeti.ValuationSpectrum.setOf_nonempty_algHom_henselizationField_eq_empty_of_not_isSeparable`:
  the embedding locus of an inseparable extension is empty.
* `nonempty_algHom_henselizationField_iff_forall_compatible_henselian_nonempty_algHom`
  in the `ValuationSubring` namespace gives independence of the henselization at a fixed valuation.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Lemma 3.9.
-/

public section

open IsLocalRing Polynomial IntermediateField

universe u v

namespace TauCeti.ValuationSpectrum

variable {F : Type u} [Field F]

variable {E : Type v} [Field E] [Algebra F E]

/-- **The embedding locus is patch open** (Dittmann–Pop, Lemma 3.9(1)). For a finite extension
`E/F`, the valuations `w` of `F` such that `E` embeds into the henselization of `F` at `w` form an
open set in the patch topology. -/
theorem isOpen_patchTopology_setOf_nonempty_algHom_henselizationField [FiniteDimensional F E] :
    @IsOpen (Spv F) (patchTopology F)
      {w : Spv F | Nonempty (E →ₐ[F] w.valuation.valuationSubring.HenselizationField)} := by
  let _ := patchTopology F
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨e⟩
  let V := w.valuation.valuationSubring
  let b := Module.finBasis F E
  obtain ⟨η, f, hf, h0, hd, hb⟩ :=
    V.exists_monic_aeval_eq_zero_isUnit_aeval_derivative_forall_mem_adjoin (fun i ↦ e (b i))
  let η' := algebraMap _ V.HenselizationField η
  let K : IntermediateField F V.HenselizationField := F⟮η'⟯
  have hK : K.toSubalgebra.toSubmodule.comap e.toLinearMap = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i ↦ by
      simpa only [Submodule.mem_comap, AlgHom.toLinearMap_apply, Subalgebra.mem_toSubmodule,
        IntermediateField.mem_toSubalgebra] using hb i
  let eK : E →ₐ[F] K := e.codRestrict K.toSubalgebra fun a ↦ by
    simpa only [Submodule.mem_comap, AlgHom.toLinearMap_apply, Subalgebra.mem_toSubmodule]
      using (hK ▸ Submodule.mem_top : a ∈ K.toSubalgebra.toSubmodule.comap e.toLinearMap)
  have hint : IsIntegral V η := ⟨f, hf, h0⟩
  have hη : IsIntegral F η' :=
    (hint.map (IsScalarTower.toAlgHom V _ V.HenselizationField)).tower_top
  let pV := minpoly V η
  let p := pV.map (algebraMap V F)
  have hp : minpoly F η' = p := minpoly.isIntegrallyClosed_eq_field_fractions F _ hint
  obtain ⟨x, hx, hxd⟩ :=
    TauCeti.Henselization.exists_eval_mem_maximalIdeal_and_isUnit_eval_derivative pV
      (by simpa only [pV, minpoly.aeval] using
        (maximalIdeal (TauCeti.Henselization.algebra (maximalIdeal V))).zero_mem)
      (TauCeti.minpoly.isUnit_aeval_derivative_minpoly_of_aeval_eq_zero hint h0 hd)
  have heval (r : V[X]) :
      (r.map (algebraMap V F)).eval (x : F) = algebraMap V F (r.eval x) := by
    rw [← ValuationSubring.algebraMap_apply V x, eval_map_apply]
  refine Filter.mem_of_superset
    ((isClopen_patchTopology_setOf_integral_approximate_simple_root
      p (x : F)).isOpen.mem_nhds ?_) ?_
  · refine ⟨fun n ↦ ?_, x.property, ?_, ?_⟩
    · simpa only [p, coeff_map, ValuationSubring.algebraMap_apply] using (pV.coeff n).property
    · simpa only [p, heval, ValuationSubring.algebraMap_apply,
        ValuationSubring.coe_mem_nonunits_iff] using hx
    · simpa only [p, derivative_map, heval, ValuationSubring.algebraMap_apply] using
        (ValuationSubring.valuation_eq_one_iff V _).mp hxd
  · -- Hensel's lemma gives a root at every valuation in the neighbourhood.
    rintro w' ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨y, hy⟩ :=
      ValuationSubring.exists_root_henselizationField_of_eval_mem_nonunits
        w'.valuation.valuationSubring p h₁ h₂ h₃ h₄
    let g : K →ₐ[F] w'.valuation.valuationSubring.HenselizationField :=
      (algHomAdjoinIntegralEquiv F hη).symm
        ⟨y, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hη, by rwa [hp]⟩⟩
    exact ⟨g.comp eK⟩

/-- If `E/F` is inseparable, no valuation of `F` has a henselization admitting an
`F`-embedding of `E`. -/
theorem setOf_nonempty_algHom_henselizationField_eq_empty_of_not_isSeparable
    (hE : ¬ Algebra.IsSeparable F E) :
    {w : Spv F | Nonempty (E →ₐ[F] w.valuation.valuationSubring.HenselizationField)} = ∅ := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_nonempty_iff]
  exact ⟨fun e ↦ hE (Algebra.IsSeparable.of_algHom F
    (E' := w.valuation.valuationSubring.HenselizationField) e)⟩

end TauCeti.ValuationSpectrum
