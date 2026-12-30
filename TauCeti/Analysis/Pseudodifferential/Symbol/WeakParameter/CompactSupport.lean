/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Deriv

/-!
# Weakly parameter-dependent symbols with compact spatial support

A weakly parameter-dependent symbol `a(x, ξ, r)` (`TauCeti.WeakParameterSymbol`) has compact spatial
support (`TauCeti.WeakParameterSymbol.HasCompactSpatialSupport`) if it vanishes at the positions `x`
outside a compact set which does not depend on the frequency `ξ` or on the reciprocal spectral
parameter `r`. This is stronger than asking for compact spatial support of each value `a(·, ·, r)`,
where the compact set could depend on `r`. This file shows that the operations on symbols keep
this property.

Such symbols are the right factors of the composition of weakly parameter-dependent symbols: the
estimates of a symbol are uniform on compact sets of positions, and the composition symbol involves
the Fourier transform of the right factor in the position.

## Main results

* `TauCeti.WeakParameterSymbol.HasCompactSpatialSupport.toSymbol`,
  `TauCeti.WeakParameterSymbol.HasCompactSpatialSupport.iteratedDerivSymbol`: the values at
  parameters in `R` and the parameter derivatives have compact spatial support as ordinary symbols.
* Closure under the vector space operations, order inclusions, pointwise composition with an
  arbitrary symbol on either side, and position and frequency derivatives.
-/

public section

noncomputable section

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {d d' m m' : ℝ} {a b : WeakParameterSymbol n R V W d m}

namespace HasCompactSpatialSupport

/-- The values at parameters in `R` of a symbol with compact spatial support have compact spatial
support. -/
protected theorem toSymbol (ha : a.HasCompactSpatialSupport) {r : ℂ} (hr : r ∈ R) :
    (a.toSymbol hr).HasCompactSpatialSupport :=
  (ha.eval r).of_coefficient_eq (funext fun p ↦ by simp)

/-- The parameter derivatives of a symbol with compact spatial support have compact spatial
support. -/
protected theorem iteratedDerivSymbol (ha : a.HasCompactSpatialSupport) (j : ℕ) {r : ℂ}
    (hr : r ∈ R) : (a.iteratedDerivSymbol j hr).HasCompactSpatialSupport :=
  let ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  Symbol.hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ ↦ coefficient_iteratedDerivSymbol_eq_zero (hKa x hx ξ) j hr⟩

/-- A symbol whose coefficient is that of a symbol with compact spatial support, possibly of a
different order and anisotropy, has compact spatial support. -/
theorem of_coefficient_eq (ha : a.HasCompactSpatialSupport) {c : WeakParameterSymbol n R V W d' m'}
    (h : c.coefficient = a.coefficient) : c.HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ r ↦ by rw [h, hKa x hx ξ r]⟩

theorem add (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) :
    (a + b).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  obtain ⟨L, hL, hLb⟩ := hasCompactSpatialSupport_iff.1 hb
  refine hasCompactSpatialSupport_iff.2 ⟨K ∪ L, hK.union hL, fun x hx ξ r ↦ ?_⟩
  rw [Set.mem_union, not_or] at hx
  simp [hKa x hx.1 ξ, hLb x hx.2 ξ]

theorem smul (ha : a.HasCompactSpatialSupport) (c : ℂ) : (c • a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ r ↦ by simp [hKa x hx ξ]⟩

theorem neg (ha : a.HasCompactSpatialSupport) : (-a).HasCompactSpatialSupport := by
  simpa using ha.smul (-1)

theorem sub (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) :
    (a - b).HasCompactSpatialSupport :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem inclusion (ha : a.HasCompactSpatialSupport) (hm : m ≤ m') (hd : d ≤ d') :
    (inclusion hm hd a).HasCompactSpatialSupport :=
  ha.of_coefficient_eq (coefficient_inclusion hm hd a)

/-- Composing pointwise with an arbitrary symbol on the right keeps compact spatial support. -/
theorem comp_right {c : WeakParameterSymbol n R W U d m'} (hc : c.HasCompactSpatialSupport)
    (a : WeakParameterSymbol n R V W d m) : (c.comp a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKc⟩ := hasCompactSpatialSupport_iff.1 hc
  exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ r ↦ by simp [hKc x hx ξ]⟩

/-- Composing pointwise with an arbitrary symbol on the left keeps compact spatial support. -/
theorem comp_left (ha : a.HasCompactSpatialSupport) (c : WeakParameterSymbol n R W U d m') :
    (c.comp a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ r ↦ by simp [hKa x hx ξ]⟩

theorem frequencyDeriv [CompleteSpace W] (ha : a.HasCompactSpatialSupport) (l : Fin n) :
    (frequencyDeriv l a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  refine hasCompactSpatialSupport_iff_forall_mem.2 ⟨K, hK, fun x hx ξ r hr ↦ ?_⟩
  rw [← coefficient_toSymbol _ hr, toSymbol_frequencyDeriv]
  exact Symbol.coefficient_frequencyDeriv_eq_zero (fun ξ ↦ by simp [hKa x hx ξ]) l ξ

theorem spatialDeriv [CompleteSpace W] (ha : a.HasCompactSpatialSupport) (l : Fin n) :
    (spatialDeriv l a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  refine hasCompactSpatialSupport_iff_forall_mem.2 ⟨K, hK, fun x hx ξ r hr ↦ ?_⟩
  rw [← coefficient_toSymbol _ hr, toSymbol_spatialDeriv]
  exact Symbol.coefficient_spatialDeriv_eq_zero hK.isClosed
    (fun x hx ξ ↦ by simp [hKa x hx ξ]) l hx ξ

end HasCompactSpatialSupport

theorem hasCompactSpatialSupport_zero :
    (0 : WeakParameterSymbol n R V W d m).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_iff.2 ⟨∅, isCompact_empty, fun _ _ _ _ ↦ by simp⟩

/-- A finite sum of symbols with compact spatial support has compact spatial support. -/
theorem HasCompactSpatialSupport.sum {ι : Type*} {s : Finset ι}
    {a : ι → WeakParameterSymbol n R V W d m} (ha : ∀ i ∈ s, (a i).HasCompactSpatialSupport) :
    (∑ i ∈ s, a i).HasCompactSpatialSupport :=
  Finset.sum_induction _ _ (fun _ _ ↦ HasCompactSpatialSupport.add) hasCompactSpatialSupport_zero ha

/-- A parameter-independent symbol with compact spatial support has compact spatial support as a
weakly parameter-dependent symbol. -/
theorem _root_.TauCeti.Symbol.HasCompactSpatialSupport.ofSymbol {c : Symbol n V W m}
    (hc : c.HasCompactSpatialSupport) :
    (ofSymbol c : WeakParameterSymbol n R V W d m).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKc⟩ := Symbol.hasCompactSpatialSupport_iff.1 hc
  exact hasCompactSpatialSupport_iff_forall_mem.2
    ⟨K, hK, fun x hx ξ r hr ↦ by simp [hr, hKc x hx ξ]⟩

end WeakParameterSymbol

end TauCeti
