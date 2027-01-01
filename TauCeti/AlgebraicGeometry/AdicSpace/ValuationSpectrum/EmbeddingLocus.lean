/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PatchPresentation
public import TauCeti.RingTheory.Henselization.Separable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Basis
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Embedding loci in the henselizations of valued fields

Let `F` be a field and `E/F` a finite extension. The valuations `w` of `F` for which `E`
embeds into the henselization of `F` at `w` form an open set for the patch topology on the
valuation spectrum of `F`. This set is empty unless `E/F` is separable, and `E` embeds into one
henselization exactly when it embeds into every henselian valued extension in the universe of
`F`. The set is
independent of the choice of henselization.

## Main results

* `TauCeti.ValuationSpectrum.isOpen_patchTopology_setOf_nonempty_algHom_henselizationField`:
  the embedding locus is patch open.
* `TauCeti.ValuationSpectrum.isClopen_patchTopology_setOf_approxSimpleRoot`:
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

/-- If the minimal polynomial of a generator has an approximate simple root at
another valuation, then every extension embedded in the simple extension embeds into the
henselization at that valuation. -/
private theorem nonempty_algHom_of_approx {L : Type u} [Field L] [Algebra F L]
    {η : L} (W : ValuationSubring F) (p : F[X]) (hp : p = minpoly F η)
    (eK : E →ₐ[F] F⟮η⟯) (hcoeff : ∀ n, p.coeff n ∈ W) {x : F} (hx : x ∈ W)
    (hpx : p.eval x ∈ W.nonunits)
    (hdx : W.valuation ((derivative p).eval x) = 1) :
    Nonempty (E →ₐ[F] W.HenselizationField) := by
  obtain ⟨y, hy⟩ := ValuationSubring.exists_root_henselizationField_of_eval_mem_nonunits W p
    hcoeff hx hpx hdx
  have hη : IsIntegral F η := minpoly.ne_zero_iff.mp (by
    rw [← hp]
    intro h
    simp [h] at hdx)
  let g : F⟮η⟯ →ₐ[F] W.HenselizationField :=
    (algHomAdjoinIntegralEquiv F hη).symm
      ⟨y, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hη, by rwa [← hp]⟩⟩
  exact ⟨g.comp eK⟩

/-- The locus where `p` has integral coefficients, `x` is integral, `p(x)` belongs to the
maximal ideal, and `p′(x)` has valuation one is patch clopen. -/
theorem isClopen_patchTopology_setOf_approxSimpleRoot (p : F[X]) (x : F) :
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
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨⟨fun n _ ↦ h₁ n, h₂⟩, h₃⟩, h₄⟩
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      refine ⟨fun n ↦ ?_, h₂, h₃, h₄⟩
      by_cases hn : n ∈ p.support
      · exact h₁ n hn
      · rw [Polynomial.notMem_support_iff.mp hn]
        exact Subring.zero_mem _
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
    V.exists_simpleRoot_forall_mem_adjoin (fun i ↦ e (b i))
  let η' := algebraMap _ V.HenselizationField η
  let K : IntermediateField F V.HenselizationField := F⟮η'⟯
  let eK : E →ₐ[F] K :=
    e.codRestrict K.toSubalgebra (e.apply_mem_intermediateField_of_basis b hb)
  have hint : IsIntegral V η := ⟨f, hf, h0⟩
  let pV := minpoly V η
  let p := pV.map (algebraMap V F)
  have hp : minpoly F η' = p := minpoly.isIntegrallyClosed_eq_field_fractions F _ hint
  obtain ⟨x, hx, hxd⟩ :=
    ValuationSubring.exists_eval_minpoly_mem_maximalIdeal_and_isUnit_eval_derivative V hf h0 hd
  let N : Set (Spv F) :=
    {w' : Spv F | (∀ n, p.coeff n ∈ w'.valuation.valuationSubring) ∧
      (x : F) ∈ w'.valuation.valuationSubring ∧
      p.eval (x : F) ∈ w'.valuation.valuationSubring.nonunits ∧
      w'.valuation.valuationSubring.valuation ((derivative p).eval (x : F)) = 1}
  have hopen : IsOpen N := (isClopen_patchTopology_setOf_approxSimpleRoot p (x : F)).isOpen
  have heval (r : V[X]) :
      (r.map (algebraMap V F)).eval (x : F) = algebraMap V F (r.eval x) := by
    rw [← ValuationSubring.algebraMap_apply V x, eval_map_apply]
  have hw : w ∈ N := by
    refine ⟨fun n ↦ ?_, x.property, ?_, ?_⟩
    · simpa only [p, coeff_map, ValuationSubring.algebraMap_apply] using (pV.coeff n).property
    · simpa only [p, heval, ValuationSubring.algebraMap_apply,
        ValuationSubring.coe_mem_nonunits_iff] using hx
    · simpa only [p, derivative_map, heval, ValuationSubring.algebraMap_apply] using
        (ValuationSubring.valuation_eq_one_iff V _).mp hxd
  refine Filter.mem_of_superset (hopen.mem_nhds hw) ?_
  -- Hensel's lemma gives a root at every valuation in the neighbourhood.
  rintro w' ⟨h₁, h₂, h₃, h₄⟩
  exact nonempty_algHom_of_approx w'.valuation.valuationSubring p hp.symm eK h₁ h₂ h₃ h₄


/-- If a field extension is not separable, its embedding locus is empty. -/
theorem setOf_nonempty_algHom_henselizationField_eq_empty_of_not_isSeparable
    (hE : ¬ Algebra.IsSeparable F E) :
    {w : Spv F | Nonempty (E →ₐ[F] w.valuation.valuationSubring.HenselizationField)} = ∅ := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_nonempty_iff]
  exact ⟨fun e ↦ hE (Algebra.IsSeparable.of_algHom F
    (E' := w.valuation.valuationSubring.HenselizationField) e)⟩

/-- **Independence of the henselization.** The `F`-extension `E` embeds into the
henselization at `w` if and only if it embeds into every `F`-extension `L` in the universe
of `F` with a henselian valuation subring extending the valuation subring of `w`. -/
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
