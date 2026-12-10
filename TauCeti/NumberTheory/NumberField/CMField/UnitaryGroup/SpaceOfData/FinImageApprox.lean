/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData

/-!
# Translating finite data by rational vectors

Let `W` be Weil data of a CM field `E` and `V` the space of data of signs `s`. For a vector `f`
of the finite part `𝒮_f(V)`, the finite Heisenberg translates `x ↦ ϱ(x) f`, `x ∈ 𝔸_f^n`, are
locally constant (`TauCeti.WeilData.isLocallyConstant_dataHeisenbergRep_finVec`). As the finite
images `α⁻¹ γ` of rational vectors `γ ∈ E^n` are dense in `𝔸_f^n`, every finite translate of `f`
is a translate by such an image, which can moreover be chosen in `x + Ôⁿ`
(`TauCeti.WeilData.exists_finImage_approx`).

The translates of the vacuum are handled first: for `w ∈ Ôⁿ`,
`ϱ_f(y) vac = c(y, w) · ϱ_f(y + w) vac` with a scalar `c(y, w)` that is locally constant in `w`
and equal to `1` at `w = 0`.

The local constancy is the part of the smoothness of the finite part that does not involve the
Weil representation. Both results are adapted from `New.exists_finiteImage_approx` in
`src/Lib/Weil/Construction/ThetaJets.lean` and `New.Space.isLocallyConstant_rho_finVec` in
`src/Lib/Weil/Construction/VacuumProjections.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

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

omit [Fintype n] [DecidableEq n] in
/-- The self-dual character `ψ₀` is locally constant. -/
theorem isLocallyConstant_selfDualAddChar : IsLocallyConstant W.selfDualAddChar := by
  -- eta-expand so that `simp` can rewrite the values
  change IsLocallyConstant fun z ↦ W.selfDualAddChar z
  simp only [selfDualAddChar_apply]
  exact isLocallyConstant_finiteAdeleAddChar.comp_continuous (continuous_const.mul continuous_id)

omit [DecidableEq n] in
/-- The semicharacter `semi(z) = ψ₀(½ c₀ z* z)` is locally constant. -/
theorem isLocallyConstant_semichar : IsLocallyConstant (W.semichar (n := n)) := by
  -- eta-expand so that `simp` can rewrite the values
  change IsLocallyConstant fun z ↦ W.semichar z
  simp only [semichar_apply]
  exact W.isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)

/-- The finite Heisenberg datum `β_f(x, y) = ψ₀(½ y* x)` is jointly locally constant. -/
theorem isLocallyConstant_finiteDatum :
    IsLocallyConstant fun p : (n → 𝔸ᶠ[E]) × (n → 𝔸ᶠ[E]) ↦ W.finiteDatum n p.1 p.2 := by
  simp only [finiteDatum_apply]
  exact (W.isLocallyConstant_selfDualAddChar.comp_continuous
    (continuous_const.mul (continuous_snd.star.dotProduct continuous_fst))).comp ((↑) : Circle → ℂ)

/-- The finite Heisenberg translates of the vacuum are locally constant: `y ↦ ϱ_f(y) vac`. -/
theorem isLocallyConstant_finHeisenbergOp_dataVacuum (s : n → ℤˣ) :
    IsLocallyConstant fun y : n → 𝔸ᶠ[E] ↦ W.finHeisenbergOp s y (W.dataVacuum s) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ ?_
  -- The scalar `c(y, w)` relating `ϱ_f(y) vac` and `ϱ_f(y + w) vac` for `w ∈ Ôⁿ`.
  let c : (n → 𝔸ᶠ[E]) → ℂ := fun w ↦
    ((W.semichar y * W.semichar w / W.semichar (y + w) : Circle) * W.finiteDatum n y w : ℂ)
  have hc : IsLocallyConstant c := by
    have hs := W.isLocallyConstant_semichar (n := n)
    have hβ := (W.isLocallyConstant_finiteDatum (n := n)).comp_continuous
      (Continuous.prodMk (f := fun _ : n → 𝔸ᶠ[E] ↦ y) continuous_const continuous_id)
    have hs' := hs.comp_continuous (by fun_prop : Continuous fun w : n → 𝔸ᶠ[E] ↦ y + w)
    exact ((((IsLocallyConstant.const _).comp₂ hs (· * ·)).comp₂ hs' (· / ·)).comp
      ((↑) : Circle → ℂ)).comp₂ hβ (· * ·)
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
    have hs := W.isLocallyConstant_semichar (n := n)
    have hβ := (W.isLocallyConstant_finiteDatum (n := n)).comp_continuous
      (Continuous.prodMk (g := fun _ : n → 𝔸ᶠ[E] ↦ z) continuous_id continuous_const)
    have hz : Continuous fun x : n → 𝔸ᶠ[E] ↦ x + z := by fun_prop
    have hu := (W.isLocallyConstant_finHeisenbergOp_dataVacuum s).comp_continuous hz
    refine IsLocallyConstant.comp₂ ?_ hu (· • ·)
    exact ((hs.comp (·⁻¹)).comp ((↑) : Circle → ℂ)).comp₂
      ((((hs.comp₂ (IsLocallyConstant.const _) (· * ·)).comp₂ (hs.comp_continuous hz) (· / ·)).comp
        ((↑) : Circle → ℂ)).comp₂ hβ (· * ·)) (· * ·)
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
  obtain ⟨γ, hγ⟩ := W.denseRange_finImage.exists_mem_open hU ⟨x, by simp [zero_mem]⟩
  exact ⟨γ, hγ⟩

end WeilData

end TauCeti
