/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.DeepUnits.Coordinates
public import TauCeti.NumberTheory.Padics.NormUnitPartCharacter
public import TauCeti.RingTheory.AlgebraicCharacter
import Mathlib.FieldTheory.Fixed
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Weights of continuous characters of a `p`-adic field

Let `K` and `E` be finite extensions of `ℚ_p`. A continuous character `δ : Kˣ → Eˣ` is
locally analytic: near `1` it is the exponential of a `ℚ_p`-linear map. Precisely, there is a
unique `ℚ_p`-linear map `L : K → E`, the **logarithmic derivative** `d log δ` of `δ`, with
`log δ(u) = L(log u)` for all `u` in a neighbourhood of `1` (`MonoidHom.logDeriv`). When `E`
contains the images of all `d = [K : ℚ_p]` embeddings `σ : K → E`, these embeddings form an
`E`-basis of the `ℚ_p`-linear maps `K → E`, and the coordinates of `d log δ` in this basis are
the **weights** `wt_σ(δ)` of `δ` (`MonoidHom.weight`):

```text
d log δ = ∑_σ wt_σ(δ) σ.
```

These weights are the labelled weights of the parameters of trianguline representations; in the
standing sign convention the character `x ↦ x |x|` of `ℚ_pˣ` has weight `+1`, and the algebraic
character `∏_σ σ ^ k_σ` has weights `k_σ`.

The construction runs through the deep units. At a depth `i` beyond the convergence threshold
of the exponential, the logarithm identifies `U(K,i)` with `𝓂[K] ^ i`, a free `ℤ_p`-module of
rank `d` (`TauCeti.deepUnitEquivPiPadicInt`). A continuous `δ` maps a deep `U(K,i)` into a deep
`U(E,j)`, hence induces a continuous additive, therefore `ℤ_p`-linear, map between logarithms.
The logarithms of a `ℤ_p`-basis of `U(K,i)` span `K` over `ℚ_p`, so this map extends to `K`.

## Main definitions

* `MonoidHom.HasLogDeriv δ L`: `δ` is continuous and `log δ(u) = L(log u)` near `1`.
* `MonoidHom.logDeriv p δ`: the logarithmic derivative `d log δ : K →ₗ[ℚ_p] E` of a continuous
  character, and `0` for a discontinuous one.
* `MonoidHom.weight p δ σ`: the weight `wt_σ(δ) ∈ E` of `δ` at the embedding `σ`.

## Main results

* `MonoidHom.hasLogDeriv_logDeriv`: every continuous character has a logarithmic derivative, and
  `MonoidHom.HasLogDeriv.unique`: it is unique.
* `MonoidHom.logDeriv_mul`, `MonoidHom.logDeriv_inv`, `MonoidHom.logDeriv_zpow`,
  `MonoidHom.logDeriv_prod`: logarithmic derivatives add under products, negate under inverses
  and scale under integer powers; `MonoidHom.weight_mul`, `MonoidHom.weight_inv`,
  `MonoidHom.weight_zpow`: so do weights.
* `MonoidHom.logDeriv_eq_zero_iff`, `MonoidHom.weight_eq_zero_iff`: a continuous character has
  zero derivative, equivalently zero weights, exactly when it is smooth, that is, when its kernel
  is open.
* `MonoidHom.logDeriv_eq_logDeriv_iff`: two continuous characters have the same logarithmic
  derivative exactly when they agree near `1`.
* `MonoidHom.weight_algebraicCharacter`: the algebraic character `∏_σ σ ^ k_σ` has weights `k_σ`.
* `MonoidHom.weight_eq_intCast_iff`: a continuous character has integral weights `k_σ` exactly
  when it agrees near `1` with the algebraic character `∏_σ σ ^ k_σ`, that is, when it is locally
  algebraic of that weight.
* `MonoidHom.weight_normUnitPartCharacter_self`: the character `x ↦ x |x|` of `ℚ_pˣ` has
  weight `1`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), §6.2.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), Notation, p. 308.
* Y. Ding, *Simple 𝓛-invariants for `GL_n`*, Trans. Amer. Math. Soc. 372 (2019), §2.1.
-/

public section

noncomputable section

open Filter Topology ValuativeRel IsNonarchimedeanLocalField NormedSpace TauCeti

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FinitePadicExtension E p]

namespace MonoidHom

/-! ### Logarithmic derivatives -/

/-- A character `δ : Kˣ → Eˣ` **has logarithmic derivative** `L : K →ₗ[ℚ_p] E` if it is
continuous and `log δ(u) = L(log u)` for all `u` in a neighbourhood of `1`. -/
structure HasLogDeriv (δ : Kˣ →* Eˣ) (L : K →ₗ[ℚ_[p]] E) : Prop where
  /-- A character with a logarithmic derivative is continuous. -/
  continuous : Continuous δ
  /-- Near `1`, the logarithm of `δ` is `L` applied to the logarithm. -/
  eventually_log_eq : ∀ᶠ u in 𝓝 (1 : Kˣ), log (δ u : E) = L (log (u : K))

variable {δ δ' : Kˣ →* Eˣ} {L L' : K →ₗ[ℚ_[p]] E}

/-- A character has logarithmic derivative `L` exactly when it is continuous and
`log δ(u) = L(log u)` on some step `U(K,i)` of the unit filtration. -/
theorem hasLogDeriv_iff_exists_unitFiltration :
    δ.HasLogDeriv L ↔ Continuous δ ∧
      ∃ i, ∀ u ∈ unitFiltration K i, log (δ u : E) = L (log (u : K)) := by
  refine ⟨fun h ↦ ⟨h.continuous, ?_⟩, fun ⟨hδ, i, hi⟩ ↦ ⟨hδ, ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.1 h.eventually_log_eq
    exact ⟨i, hi⟩
  · exact mem_of_superset (unitFiltration_mem_nhds_one i) hi

/-- **Uniqueness of the logarithmic derivative.** The logarithms of the units near `1` span `K`
over `ℚ_p`, so they determine `L`. -/
theorem HasLogDeriv.unique (h : δ.HasLogDeriv L) (h' : δ.HasLogDeriv L') : L = L' := by
  obtain ⟨i, -, hi⟩ :=
    hasBasis_nhds_one_unitFiltration.mem_iff.1 (h.eventually_log_eq.and h'.eventually_log_eq)
  ext z
  obtain ⟨u, hu, c, hc, hlog⟩ := exists_mem_unitFiltration_log_eq_smul p i z
  obtain ⟨h₁, h₂⟩ := hi hu
  rw [hlog, map_smul] at h₁ h₂
  exact smul_right_injective E hc (h₁.symm.trans h₂)

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [FinitePadicExtension K p] in
omit [FinitePadicExtension E p] in
/-- A continuous character maps a neighbourhood of `1` into each step of the unit filtration of
`E`. -/
private theorem eventually_mem_unitFiltration (hδ : Continuous δ) (j : ℕ) :
    ∀ᶠ u in 𝓝 (1 : Kˣ), δ u ∈ unitFiltration E j :=
  hδ.continuousAt.preimage_mem_nhds (by rw [map_one]; exact unitFiltration_mem_nhds_one j)

omit [FinitePadicExtension E p] in
/-- A continuous character maps a deep step of the unit filtration of `K` into any prescribed
step of the unit filtration of `E`. -/
private theorem exists_mapsTo_unitFiltration (hδ : Continuous δ) (j : ℕ) :
    ∃ i, absoluteRamificationIndex K p < (p - 1) * i ∧
      ∀ u ∈ unitFiltration K i, δ u ∈ unitFiltration E j := by
  obtain ⟨i, -, hi⟩ :=
    hasBasis_nhds_one_unitFiltration.mem_iff.1 (eventually_mem_unitFiltration hδ j)
  exact ⟨max i (absoluteRamificationIndex K p + 1), absoluteRamificationIndex_lt_sub_one_mul_of_lt
    ((Nat.lt_succ_self _).trans_le (le_max_right _ _)),
    fun u hu ↦ hi (unitFiltration_antitone (le_max_left _ _) hu)⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p] in
variable (p E) in
/-- The depth `e_E + 1` lies beyond the convergence threshold of the exponential of `E`, so the
logarithm is an injective homomorphism on `U(E, e_E + 1)`. -/
private theorem absoluteRamificationIndex_lt_sub_one_mul_succ :
    absoluteRamificationIndex E p < (p - 1) * (absoluteRamificationIndex E p + 1) :=
  absoluteRamificationIndex_lt_sub_one_mul_of_lt (Nat.lt_succ_self _)

/-- The logarithm on a deep step of the unit filtration, as an additive map: the additive form
of `deepUnitExpLogEquiv`, read in `K`. -/
private def deepLog {i : ℕ} (hi : absoluteRamificationIndex K p < (p - 1) * i) :
    Additive (unitFiltration K i) →+ K :=
  (𝒪[K].subtype.toAddMonoidHom.comp (𝓂[K] ^ i).subtype.toAddMonoidHom).comp
    (MulEquiv.toAdditiveLeft (deepUnitExpLogEquiv K hi).toMulEquiv).toAddMonoidHom

@[simp]
private theorem deepLog_apply {i : ℕ} (hi : absoluteRamificationIndex K p < (p - 1) * i)
    (u : Additive (unitFiltration K i)) : deepLog hi u = log ((u.toMul : Kˣ) : K) :=
  coe_deepUnitExpLogEquiv_apply hi u.toMul

/-- The deep-unit logarithm is `ℤ_p`-linear for the logarithmic module structure on `U(K,i)`. -/
private theorem deepLog_smul {i : ℕ} (hi : absoluteRamificationIndex K p < (p - 1) * i)
    (c : ℤ_[p]) (u : Additive (unitFiltration K i)) :
    letI := deepUnitPadicIntModule K p hi
    deepLog hi (c • u) = (c : ℚ_[p]) • deepLog hi u := by
  simp only [deepLog_apply, log_padicInt_smul_deepUnit, Algebra.smul_def]

/-- A `ℤ_p`-linear map on the deep units `U(K,i)`, for their logarithmic `ℤ_p`-module structure,
factors through the logarithm as a `ℚ_p`-linear map `K → E`: the logarithms of a `ℤ_p`-basis of
`U(K,i)` span `K`, hence form a `ℚ_p`-basis of it. -/
private theorem exists_linearMap_comp_deepLog {i : ℕ}
    (hi : absoluteRamificationIndex K p < (p - 1) * i) (φ : Additive (unitFiltration K i) →+ E)
    (hφ : ∀ (c : ℤ_[p]) (u : Additive (unitFiltration K i)),
      letI := deepUnitPadicIntModule K p hi
      φ (c • u) = (c : ℚ_[p]) • φ u) :
    ∃ L : K →ₗ[ℚ_[p]] E, ∀ u, L (deepLog hi u) = φ u := by
  let := deepUnitPadicIntModule K p hi
  obtain ⟨e⟩ := nonempty_deepUnitEquivPiPadicInt K p hi
  let B := Module.Basis.ofEquivFun e.toLinearEquiv
  -- Both maps are determined by their values on the basis.
  have hsumK (u) : deepLog hi u = ∑ k, (B.repr u k : ℚ_[p]) • deepLog hi (B k) := by
    conv_lhs => rw [← B.sum_repr u, map_sum]
    simp only [deepLog_smul]
  have hsumE (u) : φ u = ∑ k, (B.repr u k : ℚ_[p]) • φ (B k) := by
    conv_lhs => rw [← B.sum_repr u, map_sum]
    simp only [hφ]
  -- The logarithms of the basis span `K` over `ℚ_p`, so they form a basis.
  have hspan : ⊤ ≤ Submodule.span ℚ_[p] (Set.range fun k ↦ deepLog hi (B k)) := by
    intro z _
    obtain ⟨u, hu, c, hc, hz⟩ := exists_mem_unitFiltration_log_eq_smul p i z
    have hz : z = c⁻¹ • deepLog hi (Additive.ofMul ⟨u, hu⟩) := by
      simp [hz, smul_smul, inv_mul_cancel₀ hc]
    rw [hz, hsumK]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  let C := basisOfTopLeSpanOfCardEqFinrank _ hspan (by simp)
  refine ⟨C.constr ℚ_[p] fun k ↦ φ (B k), fun u ↦ ?_⟩
  have hC (k) : deepLog hi (B k) = C k := by simp [C]
  rw [hsumK, hsumE, map_sum]
  simp [hC, C.constr_basis]

/-- **Existence of the logarithmic derivative.** Every continuous character `δ : Kˣ → Eˣ` has a
logarithmic derivative. -/
theorem exists_hasLogDeriv (hδ : Continuous δ) : ∃ L : K →ₗ[ℚ_[p]] E, δ.HasLogDeriv L := by
  set j := absoluteRamificationIndex E p + 1
  have hj : absoluteRamificationIndex E p < (p - 1) * j :=
    absoluteRamificationIndex_lt_sub_one_mul_succ p E
  obtain ⟨i, hi, hδi⟩ := exists_mapsTo_unitFiltration (p := p) hδ j
  let := deepUnitPadicIntModule K p hi
  let := deepUnitPadicIntModule E p hj
  have := continuousSMul_deepUnitPadicInt hi
  have := continuousSMul_deepUnitPadicInt hj
  have : T2Space (Additive (unitFiltration E j)) := inferInstanceAs (T2Space (unitFiltration E j))
  -- The restriction of `δ` to deep units, written additively, is continuous, hence
  -- `ℤ_p`-linear for the logarithmic module structures.
  let g : Additive (unitFiltration K i) →+ Additive (unitFiltration E j) :=
    ((δ.comp (unitFiltration K i).subtype).codRestrict _ fun u ↦ hδi u u.property).toAdditive
  have hg : Continuous g :=
    continuous_ofMul.comp ((hδ.comp (continuous_subtypeVal.comp continuous_toMul)).subtype_mk _)
  obtain ⟨L, hL⟩ := exists_linearMap_comp_deepLog hi ((deepLog hj).comp g) fun c u ↦ by
    simp only [AddMonoidHom.comp_apply, map_padicInt_smul g hg c u, deepLog_smul]
  refine ⟨L, hδ, ?_⟩
  filter_upwards [unitFiltration_mem_nhds_one i] with u hu
  have h := hL (Additive.ofMul ⟨u, hu⟩)
  simp only [AddMonoidHom.comp_apply, deepLog_apply] at h
  exact h.symm

variable (p) in
/-- The **logarithmic derivative** `d log δ : K →ₗ[ℚ_p] E` of a continuous character
`δ : Kˣ → Eˣ`: the unique `ℚ_p`-linear map with `log δ(u) = d log δ (log u)` near `1`. It is `0`
when `δ` is not continuous. -/
def logDeriv (δ : Kˣ →* Eˣ) : K →ₗ[ℚ_[p]] E :=
  open Classical in
  if h : ∃ L, δ.HasLogDeriv L then h.choose else 0

/-- A character with logarithmic derivative `L` has `logDeriv` equal to `L`. -/
theorem HasLogDeriv.logDeriv_eq (h : δ.HasLogDeriv L) : δ.logDeriv p = L := by
  have hex : ∃ L, δ.HasLogDeriv L := ⟨L, h⟩
  rw [logDeriv, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- A continuous character has logarithmic derivative `logDeriv`. -/
theorem hasLogDeriv_logDeriv (hδ : Continuous δ) : δ.HasLogDeriv (δ.logDeriv p) := by
  obtain ⟨L, hL⟩ := exists_hasLogDeriv (p := p) hδ
  rwa [hL.logDeriv_eq]

/-- A character has logarithmic derivative `L` exactly when it is continuous with `logDeriv`
equal to `L`. -/
theorem hasLogDeriv_iff : δ.HasLogDeriv L ↔ Continuous δ ∧ δ.logDeriv p = L :=
  ⟨fun h ↦ ⟨h.continuous, h.logDeriv_eq⟩, fun ⟨hδ, h⟩ ↦ h ▸ hasLogDeriv_logDeriv hδ⟩

/-- The logarithmic derivative of a discontinuous character is `0` by convention. -/
theorem logDeriv_of_not_continuous (hδ : ¬Continuous δ) : δ.logDeriv p = 0 := by
  rw [logDeriv, dite_eq_right]
  exact fun ⟨_, h⟩ ↦ hδ h.continuous

/-- Characters agreeing near `1` have the same logarithmic derivative. -/
theorem HasLogDeriv.congr_eventuallyEq (h : δ.HasLogDeriv L)
    (h' : ∀ᶠ u in 𝓝 (1 : Kˣ), δ u = δ' u) : δ'.HasLogDeriv L := by
  refine ⟨continuous_of_continuousAt_one δ' (h.continuous.continuousAt.congr h'), ?_⟩
  filter_upwards [h.eventually_log_eq, h'] with u hu hu'
  rwa [← hu']

/-- The trivial character has logarithmic derivative `0`. -/
theorem hasLogDeriv_one : (1 : Kˣ →* Eˣ).HasLogDeriv (0 : K →ₗ[ℚ_[p]] E) :=
  ⟨continuous_const, Eventually.of_forall fun u ↦ by simp [log_one]⟩

/-- **Logarithmic derivatives add under products.** -/
theorem HasLogDeriv.mul (h : δ.HasLogDeriv L) (h' : δ'.HasLogDeriv L') :
    (δ * δ').HasLogDeriv (L + L') := by
  refine ⟨h.continuous.mul h'.continuous, ?_⟩
  filter_upwards [h.eventually_log_eq, h'.eventually_log_eq,
    eventually_mem_unitFiltration h.continuous (absoluteRamificationIndex E p + 1),
    eventually_mem_unitFiltration h'.continuous (absoluteRamificationIndex E p + 1)]
    with u hu hu' hδu hδu'
  rw [mul_apply, Units.val_mul, log_mul_of_mem_unitFiltration
    (absoluteRamificationIndex_lt_sub_one_mul_succ p E) hδu hδu', hu, hu', LinearMap.add_apply]

/-- **Logarithmic derivatives negate under inverses.** -/
theorem HasLogDeriv.inv (h : δ.HasLogDeriv L) : δ⁻¹.HasLogDeriv (-L) := by
  refine ⟨continuous_inv_iff.2 h.continuous, ?_⟩
  filter_upwards [h.eventually_log_eq,
    eventually_mem_unitFiltration h.continuous (absoluteRamificationIndex E p + 1)] with u hu hδu
  rw [inv_apply, LinearMap.neg_apply, log_inv_of_mem_unitFiltration
    (absoluteRamificationIndex_lt_sub_one_mul_succ p E) hδu, hu]

/-- Logarithmic derivatives of integer powers are integer multiples. -/
theorem HasLogDeriv.zpow (h : δ.HasLogDeriv L) (n : ℤ) : (δ ^ n).HasLogDeriv (n • L) := by
  induction n using Int.induction_on with
  | zero =>
    have e : δ ^ (0 : ℤ) = 1 := by ext u; simp
    rw [e, zero_smul]
    exact hasLogDeriv_one
  | succ n ih =>
    have e : δ ^ ((n : ℤ) + 1) = δ ^ (n : ℤ) * δ := by ext u; simp [zpow_add_one]
    rw [e, add_smul, one_smul]
    exact ih.mul h
  | pred n ih =>
    have e : δ ^ (-(n : ℤ) - 1) = δ ^ (-(n : ℤ)) * δ⁻¹ := by ext u; simp [zpow_sub_one]
    rw [e, sub_smul, one_smul, sub_eq_add_neg]
    exact ih.mul h.inv

/-- Logarithmic derivatives of finite products are finite sums. -/
theorem HasLogDeriv.finsetProd {ι : Type*} (s : Finset ι) {δ : ι → Kˣ →* Eˣ}
    {L : ι → K →ₗ[ℚ_[p]] E} (h : ∀ i ∈ s, (δ i).HasLogDeriv (L i)) :
    (∏ i ∈ s, δ i).HasLogDeriv (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLogDeriv_one (p := p) (K := K) (E := E)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The logarithmic derivative of a product of continuous characters is the sum of theirs. -/
theorem logDeriv_mul (hδ : Continuous δ) (hδ' : Continuous δ') :
    (δ * δ').logDeriv p = δ.logDeriv p + δ'.logDeriv p :=
  ((hasLogDeriv_logDeriv hδ).mul (hasLogDeriv_logDeriv hδ')).logDeriv_eq

/-- The logarithmic derivative of the inverse of a character is the negative of its own. -/
@[simp]
theorem logDeriv_inv : δ⁻¹.logDeriv p = -δ.logDeriv p := by
  by_cases hδ : Continuous δ
  · exact (hasLogDeriv_logDeriv hδ).inv.logDeriv_eq
  · have hδ' : ¬Continuous (δ⁻¹ : Kˣ →* Eˣ) := fun h ↦ hδ (continuous_inv_iff.1 h)
    rw [logDeriv_of_not_continuous hδ, logDeriv_of_not_continuous hδ', neg_zero]

/-- The trivial character has logarithmic derivative `0`. -/
@[simp]
theorem logDeriv_one : (1 : Kˣ →* Eˣ).logDeriv p = 0 :=
  hasLogDeriv_one.logDeriv_eq

/-- The logarithmic derivative of an integer power of a continuous character is the integer
multiple of its own. -/
theorem logDeriv_zpow (hδ : Continuous δ) (n : ℤ) : (δ ^ n).logDeriv p = n • δ.logDeriv p :=
  ((hasLogDeriv_logDeriv hδ).zpow n).logDeriv_eq

/-- The logarithmic derivative of a finite product of continuous characters is the sum of
theirs. -/
theorem logDeriv_prod {ι : Type*} (s : Finset ι) {δ : ι → Kˣ →* Eˣ}
    (hδ : ∀ i ∈ s, Continuous (δ i)) :
    (∏ i ∈ s, δ i).logDeriv p = ∑ i ∈ s, (δ i).logDeriv p :=
  (HasLogDeriv.finsetProd s fun i hi ↦ hasLogDeriv_logDeriv (hδ i hi)).logDeriv_eq

/-- **Smooth characters.** A continuous character has logarithmic derivative `0` exactly when its
kernel is open. -/
theorem logDeriv_eq_zero_iff (hδ : Continuous δ) :
    δ.logDeriv p = 0 ↔ IsOpen (δ.ker : Set Kˣ) := by
  rw [δ.isOpen_ker_iff_eventually_eq_one]
  refine ⟨fun h ↦ ?_, fun h ↦
    (hasLogDeriv_one.congr_eventuallyEq (h.mono fun _ ↦ Eq.symm)).logDeriv_eq⟩
  filter_upwards [(hasLogDeriv_logDeriv (p := p) hδ).eventually_log_eq,
    eventually_mem_unitFiltration hδ (absoluteRamificationIndex E p + 1)] with u hu hδu
  rw [h, LinearMap.zero_apply] at hu
  -- The logarithm is injective on deep units, so `log δ(u) = 0 = log 1` forces `δ(u) = 1`.
  have hu1 := log_unitFiltration_injective (absoluteRamificationIndex_lt_sub_one_mul_succ p E)
    (a₁ := ⟨δ u, hδu⟩) (a₂ := 1) (by simpa [log_one])
  simpa [Subtype.ext_iff] using hu1

/-- Two continuous characters have the same logarithmic derivative exactly when they agree near
`1`. -/
theorem logDeriv_eq_logDeriv_iff (hδ : Continuous δ) (hδ' : Continuous δ') :
    δ.logDeriv p = δ'.logDeriv p ↔ ∀ᶠ u in 𝓝 (1 : Kˣ), δ u = δ' u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((hasLogDeriv_logDeriv hδ).congr_eventuallyEq h).logDeriv_eq.symm⟩
  have hc : Continuous (δ'⁻¹ * δ) := (continuous_inv_iff.2 hδ').mul hδ
  have h0 : (δ'⁻¹ * δ).logDeriv p = 0 := by
    rw [logDeriv_mul (continuous_inv_iff.2 hδ') hδ, logDeriv_inv, h, neg_add_cancel]
  filter_upwards [(δ'⁻¹ * δ).isOpen_ker_iff_eventually_eq_one.1
    ((logDeriv_eq_zero_iff hc).1 h0)] with u hu
  exact (inv_mul_eq_one.1 hu).symm

/-! ### Algebraic characters -/

/-- An embedding `σ : K → E`, as a character `Kˣ → Eˣ`, has logarithmic derivative `σ`. -/
theorem hasLogDeriv_unitsMap (σ : K →ₐ[ℚ_[p]] E) :
    (Units.map (σ : K →* E)).HasLogDeriv σ.toLinearMap := by
  refine ⟨Continuous.units_map _ σ.continuous_of_valuativeExtension, ?_⟩
  filter_upwards [unitFiltration_mem_nhds_one 1] with u hu
  exact (σ.map_log_of_mem_unitFiltration_one hu).symm

/-- An embedding `σ : K → E`, as a character `Kˣ → Eˣ`, has logarithmic derivative `σ`. -/
@[simp]
theorem logDeriv_unitsMap (σ : K →ₐ[ℚ_[p]] E) :
    (Units.map (σ : K →* E)).logDeriv p = σ.toLinearMap :=
  (hasLogDeriv_unitsMap σ).logDeriv_eq

variable [Fintype (K →ₐ[ℚ_[p]] E)]

/-- The algebraic character `∏_σ σ ^ k_σ` has logarithmic derivative `∑_σ k_σ σ`. -/
theorem hasLogDeriv_algebraicCharacter (k : (K →ₐ[ℚ_[p]] E) → ℤ) :
    (algebraicCharacter ℚ_[p] K E k).HasLogDeriv (∑ σ, (k σ : E) • σ.toLinearMap) := by
  rw [algebraicCharacter_eq_prod]
  convert HasLogDeriv.finsetProd Finset.univ fun σ _ ↦ (hasLogDeriv_unitsMap σ).zpow (k σ) using 1
  exact Finset.sum_congr rfl fun σ _ ↦ LinearMap.ext fun x ↦ by simp [zsmul_eq_mul]

/-- The algebraic character `∏_σ σ ^ k_σ` has logarithmic derivative `∑_σ k_σ σ`. -/
@[simp]
theorem logDeriv_algebraicCharacter (k : (K →ₐ[ℚ_[p]] E) → ℤ) :
    (algebraicCharacter ℚ_[p] K E k).logDeriv p = ∑ σ, (k σ : E) • σ.toLinearMap :=
  (hasLogDeriv_algebraicCharacter k).logDeriv_eq

/-! ### Weights -/

variable (p) in
/-- The **weight** `wt_σ(δ)` of a character `δ : Kˣ → Eˣ` at an embedding `σ : K → E`: the
coordinate at `σ` of the logarithmic derivative `d log δ = ∑_σ wt_σ(δ) σ` in the `E`-linearly
independent family of embeddings. When `E` contains the images of all embeddings of `K`, these
span the `ℚ_p`-linear maps `K → E` (`MonoidHom.sum_weight_smul`); otherwise the weights of a
character whose derivative is not a combination of embeddings are `0` by convention
(`MonoidHom.weight_of_notMem`). -/
def weight (δ : Kˣ →* Eˣ) (σ : K →ₐ[ℚ_[p]] E) : E :=
  open Classical in
  if h : δ.logDeriv p ∈ Submodule.span E (Set.range (AlgHom.toLinearMap :
      (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E)) then
    (Module.Basis.span (linearIndependent_toLinearMap ℚ_[p] K E)).repr ⟨_, h⟩ σ
  else 0

omit [Fintype (K →ₐ[ℚ_[p]] E)] in
/-- If the logarithmic derivative of `δ` is not a combination of the embeddings, the weights of
`δ` are `0` by convention. -/
theorem weight_of_notMem (h : δ.logDeriv p ∉ Submodule.span E (Set.range
      (AlgHom.toLinearMap : (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E))) :
    δ.weight p = 0 := by
  ext σ
  simp [weight, dite_eq_right h]

/-- If the logarithmic derivative of `δ` is `∑_σ w_σ σ`, then the weights of `δ` are `w`. -/
theorem weight_eq_of_logDeriv_eq {w : (K →ₐ[ℚ_[p]] E) → E}
    (h : δ.logDeriv p = ∑ σ, w σ • σ.toLinearMap) : δ.weight p = w := by
  set B := Module.Basis.span (linearIndependent_toLinearMap ℚ_[p] K E)
  have hmem : δ.logDeriv p ∈ Submodule.span E (Set.range (AlgHom.toLinearMap :
      (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E)) := h ▸ Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  have hB : (⟨_, hmem⟩ : Submodule.span E _) = ∑ σ, w σ • B σ :=
    Subtype.ext (by simp [B, h, Module.Basis.span_apply])
  ext σ
  rw [weight, dite_eq_left hmem, hB, B.repr_sum_self]

/-- A character whose logarithmic derivative is a combination of the embeddings has logarithmic
derivative `∑_σ wt_σ(δ) σ`. -/
theorem sum_weight_smul_of_mem (hmem : δ.logDeriv p ∈ Submodule.span E (Set.range
      (AlgHom.toLinearMap : (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E))) :
    ∑ σ, δ.weight p σ • σ.toLinearMap = δ.logDeriv p := by
  set B := Module.Basis.span (linearIndependent_toLinearMap ℚ_[p] K E)
  have h := congrArg Subtype.val (B.sum_repr ⟨_, hmem⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, B, Module.Basis.span_apply] at h
  simpa [weight, dite_eq_left hmem] using h

/-- When `E` contains the images of all `[K : ℚ_p]` embeddings of `K`, the logarithmic
derivative of a character is the combination `∑_σ wt_σ(δ) σ` of the embeddings. -/
theorem sum_weight_smul (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K)
    (δ : Kˣ →* Eˣ) : ∑ σ, δ.weight p σ • σ.toLinearMap = δ.logDeriv p := by
  have : Nonempty (K →ₐ[ℚ_[p]] E) := Fintype.card_pos_iff.1 (hE ▸ Module.finrank_pos)
  have htop := (linearIndependent_toLinearMap ℚ_[p] K E).span_eq_top_of_card_eq_finrank
    (by rw [hE, Module.finrank_linearMap_self])
  exact sum_weight_smul_of_mem (htop ▸ Submodule.mem_top)

/-- When `E` contains the images of all embeddings of `K`, the weights of `δ` are `w` exactly when
its logarithmic derivative is `∑_σ w_σ σ`. -/
theorem weight_eq_iff (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K)
    {w : (K →ₐ[ℚ_[p]] E) → E} :
    δ.weight p = w ↔ δ.logDeriv p = ∑ σ, w σ • σ.toLinearMap :=
  ⟨fun h ↦ h ▸ (sum_weight_smul hE δ).symm, weight_eq_of_logDeriv_eq⟩

/-- **Weights of algebraic characters.** The algebraic character `∏_σ σ ^ k_σ` has weight `k_σ`
at `σ`. -/
@[simp]
theorem weight_algebraicCharacter (k : (K →ₐ[ℚ_[p]] E) → ℤ) :
    (algebraicCharacter ℚ_[p] K E k).weight p = fun σ ↦ (k σ : E) :=
  weight_eq_of_logDeriv_eq (logDeriv_algebraicCharacter k)

omit [Fintype (K →ₐ[ℚ_[p]] E)] in
/-- A character with logarithmic derivative `0` has weights `0`. -/
theorem weight_eq_zero_of_logDeriv_eq_zero (h : δ.logDeriv p = 0) : δ.weight p = 0 := by
  ext σ
  simp [weight, h, (Submodule.mk_eq_zero _ (Submodule.zero_mem _)).2 rfl]

omit [Fintype (K →ₐ[ℚ_[p]] E)] in
/-- The trivial character has weights `0`. -/
@[simp]
theorem weight_one : (1 : Kˣ →* Eˣ).weight p = 0 :=
  weight_eq_zero_of_logDeriv_eq_zero logDeriv_one

omit [Fintype (K →ₐ[ℚ_[p]] E)] in
/-- A discontinuous character has weights `0`, since its logarithmic derivative is `0`. -/
@[simp]
theorem weight_of_not_continuous (hδ : ¬Continuous δ) : δ.weight p = 0 :=
  weight_eq_zero_of_logDeriv_eq_zero (logDeriv_of_not_continuous hδ)

/-- **Weights add under products.** -/
theorem weight_mul (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K)
    (hδ : Continuous δ) (hδ' : Continuous δ') :
    (δ * δ').weight p = δ.weight p + δ'.weight p :=
  weight_eq_of_logDeriv_eq <| by
    simp [logDeriv_mul hδ hδ', ← sum_weight_smul hE δ, ← sum_weight_smul hE δ', add_smul,
      Finset.sum_add_distrib]

omit [Fintype (K →ₐ[ℚ_[p]] E)] in
/-- **Weights negate under inverses.** -/
@[simp]
theorem weight_inv : δ⁻¹.weight p = -δ.weight p := by
  by_cases hmem : δ.logDeriv p ∈ Submodule.span E (Set.range
      (AlgHom.toLinearMap : (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E))
  · refine weight_eq_of_logDeriv_eq ?_
    rw [logDeriv_inv, ← sum_weight_smul_of_mem hmem, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ (neg_smul _ _).symm
  · have hmem' : δ⁻¹.logDeriv p ∉ Submodule.span E (Set.range
        (AlgHom.toLinearMap : (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E)) := by
      rwa [logDeriv_inv, Submodule.neg_mem_iff]
    rw [weight_of_notMem hmem, weight_of_notMem hmem', neg_zero]

omit [Fintype (K →ₐ[ℚ_[p]] E)] in
/-- The weights of an integer power of a continuous character are the integer multiples of its
own. -/
theorem weight_zpow (hδ : Continuous δ) (n : ℤ) : (δ ^ n).weight p = n • δ.weight p := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show δ ^ (0 : ℤ) = 1 from zpow_zero δ, weight_one, zero_smul]
  by_cases hmem : δ.logDeriv p ∈ Submodule.span E (Set.range
      (AlgHom.toLinearMap : (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E))
  · refine weight_eq_of_logDeriv_eq ?_
    simp [logDeriv_zpow hδ, ← sum_weight_smul_of_mem hmem, Finset.smul_sum, ← smul_assoc,
      zsmul_eq_mul]
  · have hmem' : (δ ^ n).logDeriv p ∉ Submodule.span E (Set.range
        (AlgHom.toLinearMap : (K →ₐ[ℚ_[p]] E) → K →ₗ[ℚ_[p]] E)) := by
      have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
      rwa [logDeriv_zpow hδ, ← Int.cast_smul_eq_zsmul E,
        Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 hn)]
    rw [weight_of_notMem hmem, weight_of_notMem hmem', smul_zero]

/-- **Smooth characters.** When `E` contains the images of all embeddings of `K`, a continuous
character has all weights `0` exactly when its kernel is open. -/
theorem weight_eq_zero_iff (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K)
    (hδ : Continuous δ) : δ.weight p = 0 ↔ IsOpen (δ.ker : Set Kˣ) := by
  rw [weight_eq_iff hE, ← logDeriv_eq_zero_iff (p := p) hδ]
  simp

/-- **Locally algebraic characters.** When `E` contains the images of all embeddings of `K`, a
continuous character has integral weights `k_σ` exactly when it agrees near `1` with the
algebraic character `∏_σ σ ^ k_σ`. -/
theorem weight_eq_intCast_iff (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K)
    (hδ : Continuous δ) (k : (K →ₐ[ℚ_[p]] E) → ℤ) :
    (δ.weight p = fun σ ↦ (k σ : E)) ↔
      ∀ᶠ u in 𝓝 (1 : Kˣ), δ u = algebraicCharacter ℚ_[p] K E k u := by
  rw [weight_eq_iff hE, ← logDeriv_algebraicCharacter,
    logDeriv_eq_logDeriv_iff hδ (hasLogDeriv_algebraicCharacter k).continuous]

omit [Fintype (K →ₐ[ℚ_[p]] E)] in
/-- **The character `x ↦ x |x|` of `ℚ_pˣ` has weight `1`.** It agrees with the identity
character on `ℤ_pˣ`, a neighbourhood of `1`. -/
theorem weight_normUnitPartCharacter_self : (normUnitPartCharacter p ℚ_[p] E).weight p = 1 := by
  have h : ∀ᶠ u in 𝓝 (1 : ℚ_[p]ˣ),
      algebraicCharacter ℚ_[p] ℚ_[p] E 1 u = normUnitPartCharacter p ℚ_[p] E u := by
    have hU : {u : ℚ_[p]ˣ | (u : ℚ_[p]).valuation = 0} ∈ 𝓝 1 :=
      ((isOpen_discrete {0}).preimage Padic.continuous_valuation_units).mem_nhds (by simp)
    filter_upwards [hU] with u hu
    have hσ : (default : ℚ_[p] →ₐ[ℚ_[p]] E) u = algebraMap ℚ_[p] E u :=
      (default : ℚ_[p] →ₐ[ℚ_[p]] E).commutes (u : ℚ_[p])
    ext
    simp [coe_algebraicCharacter_apply, coe_normUnitPartCharacter_apply, hu, hσ]
  refine weight_eq_of_logDeriv_eq ?_
  rw [((hasLogDeriv_algebraicCharacter 1).congr_eventuallyEq h).logDeriv_eq]
  simp

end MonoidHom
