/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Translating finite data by rational vectors

Let `W` be Weil data of a CM field `E` and `V` the space of data of signs `s`. For a vector `f`
of the finite part `𝒮_f(V)`, the finite Heisenberg translates `x ↦ ϱ(x) f`, `x ∈ 𝔸_f^n`, are
locally constant (`TauCeti.WeilData.isLocallyConstant_dataHeisenbergRep_finVec`). As the finite
images `α⁻¹ γ` of rational vectors `γ ∈ E^n` are dense in `𝔸_f^n`, every finite translate of `f`
is a translate by such an image, which can moreover be chosen in `x + Ôⁿ`
(`TauCeti.WeilData.exists_finImage_approx`), and `f` is fixed by the finite vectors `r Ôⁿ` for
some nonzero `r ∈ 𝓞_E` (`TauCeti.WeilData.exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self`).

The local constancy is the part of the smoothness of the finite part that does not involve the
Weil representation. Both results are adapted from `New.exists_finiteImage_approx` in
`src/Lib/Weil/Construction/ThetaJets.lean` and `New.Space.isLocallyConstant_rho_finVec` in
`src/Lib/Weil/Construction/VacuumProjections.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). The fixing multiple `r` is adapted from
`New.Space.exists_rho_nsmul_eq_self` in `src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from lsernau/grh-lean), where it is a natural number.

[grh]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open Filter Topology
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace TauCeti

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

/-- The scalar `(semi(x) semi(y) / semi(x + y)) β_f(x, y)` relating `ϱ_f(x) ϱ_f(y)` and
`ϱ_f(x + y)` (`TauCeti.WeilData.finHeisenbergOp_finHeisenbergOp`) is jointly locally constant. -/
theorem isLocallyConstant_finHeisenbergOp_scalar :
    IsLocallyConstant fun p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]) ↦
      ((W.semichar p.1 * W.semichar p.2 / W.semichar (p.1 + p.2) : Circle) *
        W.finiteDatum n p.1 p.2 : ℂ) := by
  have hs := W.isLocallyConstant_semichar (n := n)
  exact ((((hs.comp_continuous continuous_fst).comp₂ (hs.comp_continuous continuous_snd)
    (· * ·)).comp₂ (hs.comp_continuous continuous_add) (· / ·)).comp ((↑) : Circle → ℂ)).comp₂
      W.isLocallyConstant_finiteDatum (· * ·)

/-- The finite Heisenberg translates of the vacuum are locally constant: `y ↦ ϱ_f(y) vac`. -/
theorem isLocallyConstant_finHeisenbergOp_dataVacuum (s : n → ℤˣ) :
    IsLocallyConstant fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (W.dataVacuum s) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ ?_
  -- The scalar `c(y, w)` relating `ϱ_f(y) vac` and `ϱ_f(y + w) vac` for `w ∈ Ôⁿ`.
  let c : (n → 𝔸ᶠ[E]) → ℂ := fun w ↦
    ((W.semichar y * W.semichar w / W.semichar (y + w) : Circle) * W.finiteDatum n y w : ℂ)
  have hc : IsLocallyConstant c :=
    W.isLocallyConstant_finHeisenbergOp_scalar.comp_continuous
      (continuous_const.prodMk continuous_id)
  have hc0 : c 0 = 1 := by simp [c, W.semichar_zero]
  have hO : ∀ᶠ w in 𝓝 (0 : n → 𝔸ᶠ[E]), w ∈ piIntegralAdeles (𝓞 E) E n :=
    (isOpen_piIntegralAdeles _ _ _).mem_nhds (zero_mem _)
  have hw : ∀ᶠ w in 𝓝 (0 : n → 𝔸ᶠ[E]), w ∈ piIntegralAdeles (𝓞 E) E n ∧ c w = 1 :=
    hO.and (((IsLocallyConstant.iff_eventually_eq _).1 hc 0).mono fun w hw ↦ hw.trans hc0)
  have hsub : Tendsto (· - y) (𝓝 y) (𝓝 (0 : n → 𝔸ᶠ[E])) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  filter_upwards [hsub.eventually hw] with z ⟨hz, hcz⟩
  have h := W.finHeisenbergOp_dataVacuum_eq_smul_add s y hz
  simp only [c, add_sub_cancel] at h hcz
  rw [hcz, one_smul] at h
  exact h.symm

/-- **Local constancy of finite translates**: for `f` in the finite part `𝒮_f(V)`, the map
`x ↦ ϱ(x) f` on `𝔸_f^n` is locally constant. -/
theorem isLocallyConstant_dataHeisenbergRep_finVec {s : n → ℤˣ} {f : W.spaceOfData s}
    (hf : f ∈ W.finitePart s) :
    IsLocallyConstant fun x : n → 𝔸ᶠ[E] ↦ W.dataHeisenbergRep s (W.finVec x) f := by
  rw [finitePart_def] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    simp only [dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp,
      finHeisenbergOp_finHeisenbergOp, smul_smul]
    have hu := (W.isLocallyConstant_finHeisenbergOp_dataVacuum s).comp_continuous
      (by fun_prop : Continuous fun x : n → 𝔸ᶠ[E] ↦ x + z)
    refine IsLocallyConstant.comp₂ ?_ hu (· • ·)
    exact (((W.isLocallyConstant_semichar (n := n)).comp (·⁻¹)).comp ((↑) : Circle → ℂ)).comp₂
      (W.isLocallyConstant_finHeisenbergOp_scalar.comp_continuous
        (continuous_id.prodMk continuous_const)) (· * ·)
  | zero =>
    simp only [map_zero]
    exact IsLocallyConstant.const 0
  | add f g _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | smul a f _ hf =>
    simp only [map_smul]
    exact (IsLocallyConstant.const a).comp₂ hf (· • ·)

/-- **Translation by rational vectors**: for `f` in the finite part `𝒮_f(V)` and
`x ∈ 𝔸_f^n`, there is `γ ∈ E^n` with `α⁻¹ γ - x ∈ Ôⁿ` and `ϱ(α⁻¹ γ) f = ϱ(x) f`. -/
theorem exists_finImage_approx {s : n → ℤˣ} {f : W.spaceOfData s} (hf : f ∈ W.finitePart s)
    (x : n → 𝔸ᶠ[E]) :
    ∃ γ : n → E, W.finImage γ - x ∈ piIntegralAdeles (𝓞 E) E n ∧
      W.dataHeisenbergRep s (W.finVec (W.finImage γ)) f =
        W.dataHeisenbergRep s (W.finVec x) f := by
  have hU : IsOpen {y | y - x ∈ piIntegralAdeles (𝓞 E) E n ∧
      W.dataHeisenbergRep s (W.finVec y) f = W.dataHeisenbergRep s (W.finVec x) f} :=
    ((isOpen_piIntegralAdeles _ _ _).preimage (continuous_sub_right x)).inter
      ((W.isLocallyConstant_dataHeisenbergRep_finVec hf).isOpen_fiber _)
  exact W.denseRange_finImage.exists_mem_open hU ⟨x, by simp [zero_mem]⟩

open Topology in
/-- **Integral multiples fixing a finite vector**: for `f` in the finite part `𝒮_f(V)` there is
a nonzero `r ∈ 𝓞_E` with `ϱ(0, r u) f = f` for every `u ∈ Ôⁿ`. -/
theorem exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self {s : n → ℤˣ}
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    ∃ r : 𝓞 E, r ≠ 0 ∧ ∀ u ∈ piIntegralAdeles (𝓞 E) E n,
      W.dataHeisenbergRep s (0, algebraMap (𝓞 E) 𝔸ᶠ[E] r • u) f = f := by
  -- The finite vectors fixing `f` form an open set containing `0`; by compactness of `Ôⁿ`, the
  -- scalars `b` with `b Ôⁿ` inside it form a neighbourhood of `0`, which contains some `r Ô`.
  have h_set : {u : n → 𝔸ᶠ[E] | W.dataHeisenbergRep s (0, u) f = f} =
      (W.α⁻¹ • ·) ⁻¹' {x | W.dataHeisenbergRep s (W.finVec x) f = f} := by
    ext u
    simp [finVec_apply]
  have h_open : IsOpen {u : n → 𝔸ᶠ[E] | W.dataHeisenbergRep s (0, u) f = f} := by
    rw [h_set]
    exact ((W.isLocallyConstant_dataHeisenbergRep_finVec hf).isOpen_fiber f).preimage
      (continuous_const_smul W.α⁻¹)
  have h_nhds : {b : 𝔸ᶠ[E] | ∀ u ∈ piIntegralAdeles (𝓞 E) E n,
      W.dataHeisenbergRep s (0, b • u) f = f} ∈ 𝓝 0 := by
    have h_cpt : IsCompact (piIntegralAdeles (𝓞 E) E n : Set (n → 𝔸ᶠ[E])) := by
      rw [coe_piIntegralAdeles]
      exact isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
    refine h_cpt.eventually_forall_of_forall_eventually fun u _ ↦ ?_
    refine (continuous_smul.tendsto ((0 : 𝔸ᶠ[E]), u)).eventually (h_open.mem_nhds ?_)
    rw [Set.mem_ofPred_eq, zero_smul, Prod.mk_zero_zero]
    exact (W.dataHeisenbergRep s).zero_apply f
  obtain ⟨r, hr, hr_fix⟩ := exists_ne_zero_forall_algebraMap_mul_mem h_nhds
  refine ⟨r, hr, fun u hu ↦ ?_⟩
  have h := hr_fix 1 (one_mem _) u hu
  rw [mul_one] at h
  exact h

end WeilData

end TauCeti
