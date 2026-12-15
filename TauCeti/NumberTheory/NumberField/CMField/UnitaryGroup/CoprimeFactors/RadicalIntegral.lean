/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Integral
public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.RingTheory.Idempotents.Radical
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Instances.Matrix

/-!
# Integrals over `GL_n(O_w) N` of conjugation-invariant functions

Let `w` be a split place of a CM field `E`, `ι_w : GL_n(E_w) → G_f` the embedding at `w`, and
`ε` an idempotent matrix over `E_w` with unipotent radical `N`, the range of `hε.radicalHom`.
This file proves the vanishing step in the treatment of invariant distributions on classes with
coprime factors at `w`. Let `φ` be a function on `G_f` that is invariant under conjugation by
`ι_w(GL_n(O_w))` and whose right translates by finitely many elements `ι_w(n_i)`, `n_i ∈ N`, add
up to zero. When `ε` is a coordinate idempotent `diagonal (T.indicator 1)` with `T` nonempty and
proper, a cuspidal function at `w`, averaged over conjugation by `GL_n(O_w)`, is of this kind
(`TauCeti.IsCuspidalAt.finsum_radicalHom_mul_eq_zero`). Let `y` be an
element with `p(y_w) = ε`. Then the integral of `g ↦ φ(ι_w(g) y ι_w(g)⁻¹)` over the set
`GL_n(O_w) N` vanishes.

The proof: the conjugates of `y` under `N` fill the coset `y N`
(`TauCeti.finiteAdelicUnitaryGroup.exists_ofSplitPlace_mul_mul_inv_eq_mul_radicalHom`), so the
right translates of the integrand by suitable `m_i ∈ N` add up to zero. Right translation by an
element of `N` preserves Haar measure, since such an element is conjugate to its square
(`MeasureTheory.Measure.measurePreserving_mul_right_of_isConj_mul_self`).

## Main statements

* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_inv_mul_mul_eq_mul`: if `a⁻¹ y_w a = y_w b`
  then `ι_w(a)⁻¹ y ι_w(a) = y ι_w(b)`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_ofSplitPlace_mul_mul_inv_eq_mul_radicalHom`: if
  `p(y_w) = ε`, every `y ι_w(n)` with `n ∈ N` is a conjugate `ι_w(m) y ι_w(m)⁻¹` with `m ∈ N`.
* `TauCeti.finiteAdelicUnitaryGroup.integral_indicator_mul_range_radicalHom_eq_zero`: the
  vanishing of the integral over `GL_n(O_w) N`.

## References

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, for
  the vanishing of invariant distributions on classes with coprime factors at a place.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`, declarations
`New.ofSplitPlace_conj_eq_mul`, `New.map_mul_right_eq_self_of_mem_range_radicalHom`,
`New.exists_conj_eq_mul_radicalHom`, `New.sum_indicator_iwasawaSet_mul_eq_zero` and
`New.integral_indicator_iwasawaSet_eq_zero`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix MeasureTheory NumberField Polynomial
open scoped Pointwise

namespace TauCeti

namespace finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- The embedding `ι_w : GL_n(E_w) → G_f` at the split place `w`. -/
local notation "ι_w" => ofSplitPlace E ι w hw

/-- If `a⁻¹ y_w a = y_w b` in `GL_n(E_w)`, then `ι_w(a)⁻¹ y ι_w(a) = y ι_w(b)` in `G_f`: away from
`w` and `conj w`, `y` commutes with the image of `ι_w`. -/
theorem ofSplitPlace_inv_mul_mul_eq_mul {y : finiteAdelicUnitaryGroup E ι}
    {a b : GL ι (w.adicCompletion E)} (h : a⁻¹ * proj E ι w y * a = proj E ι w y * b) :
    (ι_w a)⁻¹ * y * ι_w a = y * ι_w b := by
  set c := cut E ι ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ
    (preimage_conjPlace_compl_pair w) y
  have hc (g : GL ι (w.adicCompletion E)) : Commute c (ι_w g) :=
    commute_ofSplitPlace hw (cut_mem_supportedOn _ y) g
  -- `y = ι_w(y_w) c`, and `c` commutes with `ι_w(a)` and `ι_w(b)`.
  rw [← ofSplitPlace_proj_mul_cut_compl hw y]
  calc (ι_w a)⁻¹ * (ι_w (proj E ι w y) * c) * ι_w a
      = (ι_w a)⁻¹ * ι_w (proj E ι w y) * (c * ι_w a) := by simp only [mul_assoc]
    _ = ι_w (a⁻¹ * proj E ι w y * a) * c := by
          rw [(hc a).eq]; simp only [map_mul, map_inv, mul_assoc]
    _ = ι_w (proj E ι w y) * c * ι_w b := by
          rw [h, map_mul, mul_assoc, ← (hc b).eq, mul_assoc]

/-- If `p(y_w) = ε` for an idempotent `ε` with unipotent radical `N`, the conjugates of `y` by
`ι_w(N)` fill the coset `y ι_w(N)`: every `y ι_w(n)` is `ι_w(m) y ι_w(m)⁻¹` with `m ∈ N`. -/
theorem exists_ofSplitPlace_mul_mul_inv_eq_mul_radicalHom {ε : Matrix ι ι (w.adicCompletion E)}
    (hε : IsIdempotentElem ε) {p : (w.adicCompletion E)[X]} {y : finiteAdelicUnitaryGroup E ι}
    (hy : aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p = ε)
    (Z : Multiplicative (Matrix ι ι (w.adicCompletion E))) :
    ∃ m ∈ hε.radicalHom.range, ι_w m * y * (ι_w m)⁻¹ = y * ι_w (hε.radicalHom Z) := by
  have h := hε.semiconjBy_radicalHom_aeval_sub (g := proj E ι w y)
    (x := proj E ι w y * hε.radicalHom Z) (p := p) (by rw [hy, hε.eq]) (by rw [hy, hε.eq]) 1 Z
    (by simp)
  exact ⟨_, inv_mem ⟨_, rfl⟩, by
    rw [map_inv, inv_inv]
    exact ofSplitPlace_inv_mul_mul_eq_mul hw (by rw [mul_assoc, ← h.eq, inv_mul_cancel_left])⟩

variable {ε : Matrix ι ι (w.adicCompletion E)} (hε : IsIdempotentElem ε)

/-- The set `GL_n(O_w) N`, for `N` the unipotent radical of `ε`. -/
local notation "KN" => (MonoidHom.range (GeneralLinearGroup.map (n := ι)
  (ValuationSubring.subtype (adicCompletionIntegers E w))) : Set (GL ι (adicCompletion E w))) *
    ((MonoidHom.range (IsIdempotentElem.radicalHom hε) : Subgroup (GL ι (adicCompletion E w))) :
      Set (GL ι (adicCompletion E w)))

variable [MeasurableSpace (GL ι (w.adicCompletion E))] [BorelSpace (GL ι (w.adicCompletion E))]

/-- **Vanishing over `GL_n(O_w) N`.** Let `φ` be invariant under conjugation by `ι_w(GL_n(O_w))`,
and let its right translates by `ι_w(n_i)`, for a non-empty finite family `n_i` in the unipotent
radical `N` of `ε`, add up to zero. If `p(y_w) = ε`, the integral of `φ(ι_w(g) y ι_w(g)⁻¹)` over
`g ∈ GL_n(O_w) N` vanishes. -/
theorem integral_indicator_mul_range_radicalHom_eq_zero (μ : Measure (GL ι (w.adicCompletion E)))
    [μ.IsHaarMeasure] [μ.InnerRegular] {p : (w.adicCompletion E)[X]}
    {κ : Type*} [Finite κ] [Nonempty κ] {n : κ → Multiplicative (Matrix ι ι (w.adicCompletion E))}
    {φ : finiteAdelicUnitaryGroup E ι → ℂ}
    (h_inv : ∀ k ∈ (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype).range,
      ∀ x, φ (ι_w k * x * (ι_w k)⁻¹) = φ x)
    (h_sum : ∀ x, ∑ᶠ i, φ (x * ι_w (hε.radicalHom (n i))) = 0)
    {y : finiteAdelicUnitaryGroup E ι}
    (hy : aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p = ε) :
    ∫ g, (KN).indicator (fun g ↦ φ (ι_w g * y * (ι_w g)⁻¹)) g ∂μ = 0 := by
  have := Fintype.ofFinite κ
  choose m hm h_conj using fun i ↦
    exists_ofSplitPlace_mul_mul_inv_eq_mul_radicalHom hw hε hy (n i)
  let : Invertible (2 : Matrix ι ι (w.adicCompletion E)) :=
    (Invertible.map (algebraMap (w.adicCompletion E) _) 2).copy 2 (map_ofNat _ 2).symm
  refine integral_eq_zero_of_sum_comp_mul_right_eq_zero
    (fun i ↦ μ.measurePreserving_mul_right_of_isConj_mul_self
      (hε.isConj_mul_self_of_mem_range_radicalHom (hm i))) fun g ↦ ?_
  by_cases hg : g ∈ KN
  · -- For `g = k u`, the value at `g * m i` is `φ (u y u⁻¹ ι_w(n_i))`, as `N` is commutative.
    simp only [Set.indicator_of_mem ((mul_mem_mul_subgroup_iff (hm _)).2 hg)]
    obtain ⟨k, hk, _, ⟨Y, rfl⟩, rfl⟩ := hg
    set u := ι_w (hε.radicalHom Y)
    rw [← h_sum (u * y * u⁻¹), finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_comm : Commute (ι_w (hε.radicalHom (n i))) u⁻¹ :=
      (((Commute.all (n i) Y).map hε.radicalHom).map (ι_w)).inv_right
    calc φ (ι_w (k * hε.radicalHom Y * m i) * y * (ι_w (k * hε.radicalHom Y * m i))⁻¹)
        = φ (ι_w k * (u * (ι_w (m i) * y * (ι_w (m i))⁻¹) * u⁻¹) * (ι_w k)⁻¹) := by
          simp only [u, map_mul, _root_.mul_inv_rev, mul_assoc]
      _ = φ (u * y * u⁻¹ * ι_w (hε.radicalHom (n i))) := by
          rw [h_inv k hk, h_conj]
          simp only [mul_assoc, h_comm.eq]
  · exact Finset.sum_eq_zero fun i _ ↦
      Set.indicator_of_notMem ((mul_mem_mul_subgroup_iff (hm i)).not.2 hg) _

end finiteAdelicUnitaryGroup

end TauCeti
