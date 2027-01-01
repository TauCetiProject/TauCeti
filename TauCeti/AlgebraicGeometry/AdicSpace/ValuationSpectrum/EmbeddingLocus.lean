/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PatchPresentation
public import TauCeti.RingTheory.Henselization.Separable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.Henselization.SimpleRoot
import TauCeti.FieldTheory.Minpoly.TorsionFree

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
* `isClopen_patchTopology_setOf_eval_mem_nonunits_and_valuation_eval_derivative_eq_one`:
  the approximate simple-root conditions are patch clopen.
* `TauCeti.ValuationSpectrum.setOf_nonempty_algHom_henselizationField_eq_empty_of_not_isSeparable`:
  the embedding locus of an inseparable extension is empty.
* `TauCeti.ValuationSpectrum.nonempty_algHom_henselizationField_iff`: independence of the choice
  of henselization.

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

/-- For a polynomial `p` over the field `F` and a point `x : F`, the valuations of `F`
at which `p` has integral coefficients, `x` is integral, `p(x)` lies in the maximal ideal,
and `p′(x)` has valuation one form a patch clopen set in the valuation spectrum. -/
theorem isClopen_patchTopology_setOf_eval_mem_nonunits_and_valuation_eval_derivative_eq_one
    (p : F[X]) (x : F) :
    @IsClopen (Spv F) (patchTopology F)
      {w : Spv F | (∀ n, p.coeff n ∈ w.valuation.valuationSubring) ∧
        x ∈ w.valuation.valuationSubring ∧
        p.eval x ∈ w.valuation.valuationSubring.nonunits ∧
        w.valuation.valuationSubring.valuation ((derivative p).eval x) = 1} := by
  let _ := patchTopology F
  have hset : {w : Spv F | (∀ n, p.coeff n ∈ w.valuation.valuationSubring) ∧
        x ∈ w.valuation.valuationSubring ∧
        p.eval x ∈ w.valuation.valuationSubring.nonunits ∧
        w.valuation.valuationSubring.valuation ((derivative p).eval x) = 1} =
      (⋂ n ∈ p.support, {w : Spv F | p.coeff n ∈ w.valuation.valuationSubring}) ∩
        {w : Spv F | x ∈ w.valuation.valuationSubring} ∩
        {w : Spv F | p.eval x ∈ w.valuation.valuationSubring.nonunits} ∩
        {w : Spv F | w.valuation.valuationSubring.valuation ((derivative p).eval x) = 1} := by
    ext w
    have hc : (∀ n ∈ p.support, p.coeff n ∈ w.valuation.valuationSubring) ↔
        ∀ n, p.coeff n ∈ w.valuation.valuationSubring := by
      refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
      by_cases hn : n ∈ p.support
      · exact h n hn
      · rw [Polynomial.notMem_support_iff.mp hn]
        exact Subring.zero_mem _
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc, hc]
  rw [hset]
  refine ((IsClopen.inter ?_ ?_).inter ?_).inter ?_
  · exact Set.Finite.isClopen_biInter p.support.finite_toSet fun n _ ↦
      isClopen_patchTopology_setOf_mem_valuationSubring _
  · exact isClopen_patchTopology_setOf_mem_valuationSubring _
  · exact isClopen_patchTopology_setOf_mem_nonunits _
  · exact isClopen_patchTopology_setOf_valuation_eq_one _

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
    (Submodule.eq_top_iff_forall_basis_mem b).mpr hb
  let eK : E →ₐ[F] K := e.codRestrict K.toSubalgebra fun a ↦
    -- Express the codomain condition in the comap so hK rewrites it to membership in ⊤.
    show a ∈ K.toSubalgebra.toSubmodule.comap e.toLinearMap by simp [hK]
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
    ((isClopen_patchTopology_setOf_eval_mem_nonunits_and_valuation_eval_derivative_eq_one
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

/-- **Independence of the henselization.** The `F`-extension `E` embeds into the
henselization at `w` if and only if it embeds into every `F`-extension `L` in the universe
of `F` whose henselian valuation subring has comap equal to the valuation subring of `w`. -/
theorem nonempty_algHom_henselizationField_iff (w : Spv F) :
    Nonempty (E →ₐ[F] w.valuation.valuationSubring.HenselizationField) ↔
      ∀ (L : Type u) [Field L] [Algebra F L] (W : ValuationSubring L),
        HenselianLocalRing W → W.comap (algebraMap F L) = w.valuation.valuationSubring →
          Nonempty (E →ₐ[F] L) := by
  constructor
  · rintro ⟨e⟩ L _ _ W _ hW
    exact ⟨(ValuationSubring.henselizationLiftAlgHom hW).comp e⟩
  · intro h
    exact h _ _ inferInstance (ValuationSubring.comap_henselization _)

end TauCeti.ValuationSpectrum
