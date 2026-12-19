/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.OfTendsto
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Inhomogeneous Besov spaces

Let `φ : E → ℝ` be a smooth bump function on a finite-dimensional real inner product space and let
`Δⱼ` (`j ≥ 0`) be the inhomogeneous Littlewood–Paley blocks built from it
(`TemperedDistribution.littlewoodPaleyBlock`). For `s : ℝ` and `1 ≤ p, q ≤ ∞`, the
**inhomogeneous Besov space** `B^s_{p,q}` consists of the tempered distributions `u` whose blocks
`Δⱼ u` are `Lᵖ` functions with

`‖u‖_{B^s_{p,q}} = ‖(2^{js} ‖Δⱼ u‖_p)ⱼ‖_{ℓ^q} < ∞`.

The parameter `s` measures smoothness, `p` integrability and `q` is a fine index; for
`p = q = ∞` this is the Hölder–Zygmund scale `𝒞^s = B^s_{∞,∞}`. The definition is relative to the
chosen bump function `φ`, though the space itself does not depend on it (see
`TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfBump`); embeddings in the indices and
comparisons with `Lᵖ` are in `TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding`.

We encode the norm through the sequence of weighted blocks `(2^{js} Δⱼ u)ⱼ`, an element of the
normed space `ℓ^q(ℕ, Lᵖ)`. A tempered distribution is determined by its blocks
(`TemperedDistribution.eq_of_forall_littlewoodPaleyBlock_eq`) and an `Lᵖ` function by its
tempered distribution, so this sequence is an injective linear image of `u`; the Besov norm is the
norm it induces. As in Mathlib's `BesselPotentialSpace`, an element of the bundled space stores
both its tempered distribution and this `Lᵖ` data.

## Main declarations

* `TemperedDistribution.MemBesov φ s p q u`: the unbundled predicate `u ∈ B^s_{p,q}`, and its
  characterisation `TemperedDistribution.memBesov_iff` by `Lᵖ` blocks with weighted `ℓ^q` norms;
  `TemperedDistribution.memBesov_iff_memℓp` is the same test for blocks already known to be `Lᵖ`
  functions.
* `TauCeti.BesovSpace F φ s p q`: the bundled space, a complex normed space whose elements carry
  their tempered distribution `toDistr` and weighted blocks `weightedBlocks`. The weighted blocks
  form a linear isometry `TauCeti.BesovSpace.weightedBlocksₗᵢ` into `ℓ^q(ℕ, Lᵖ)`.
* `TauCeti.BesovSpace.block`: the block `Δⱼ u` as an `Lᵖ` function (with linear-map form
  `TauCeti.BesovSpace.blockₗ`), with `TauCeti.BesovSpace.norm_eq_tsum_rpow` and
  `TauCeti.BesovSpace.hasSum_norm` (`q < ∞`) and `TauCeti.BesovSpace.norm_eq_ciSup` (`q = ∞`)
  expressing the norm through the blocks, with their forms
  `TauCeti.BesovSpace.norm_eq_of_block_eq_zero` (a single nonzero block,
  `‖u‖ = 2^{ms} ‖Δₘ u‖_p`), `TauCeti.BesovSpace.norm_rpow_eq_sum_of_block_eq_zero` and
  `TauCeti.BesovSpace.norm_eq_sup'_of_block_eq_zero` (finitely many nonzero blocks), and the
  single-block bounds `TauCeti.BesovSpace.rpow_mul_norm_block_le` and
  `TauCeti.BesovSpace.norm_block_le`, and the block-norm sum at negative regularity
  `TauCeti.BesovSpace.sum_norm_block_le_of_neg`; conversely
  `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq` bounds the norm of a
  distribution by any `ℓ^q` majorant of its weighted block norms, and
  `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le` by a
  uniform bound on them in `B^s_{p,∞}`; `TauCeti.BesovSpace.weightedBlockNorms` is the sequence of
  weighted block norms as an element of `ℓ^q`.
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_block`: a tempered distribution whose
  blocks are `L^{p'}` functions with weighted norms `2^{js'} ‖Δⱼ w‖_{p'} ≤ B 2^{js} ‖Δⱼ u‖_p` for
  some `u ∈ B^s_{p,q}` lies in `B^{s'}_{p',q}`, with norm at most `B ‖u‖`.
* `TauCeti.BesovSpace.toDistrCLM` and `TauCeti.BesovSpace.toDistrCLM_injective`: for `1 ≤ q`, the
  continuous injective inclusion of `B^s_{p,q}` in the tempered distributions, and the instance
  `CompleteSpace (TauCeti.BesovSpace F φ s p q)`: `B^s_{p,q}` is a Banach space.
* `TauCeti.BesovSpace.mkContinuousOfHasSum₂`: bundles a bilinear series of `Lʳ` pieces whose sums in
  `𝓢'(E, F)` belong to `B^γ_{r,q}` as a continuous bilinear map.
* `TauCeti.BesovSpace.continuous_block`: each block depends continuously on the element.
* `TauCeti.BesovSpace.block_eq_fourierMultiplierCLM`: the blocks of an `L²` element of
  `B^s_{2,q}` are its `L²` Fourier multiplier blocks.
* `TauCeti.BesovSpace.tendsto_rpow_mul_norm_block`: for `q < ∞` the weighted blocks vanish at high
  frequency, and `TauCeti.BesovSpace.isClosed_setOf_tendsto_rpow_mul_norm_block`: the set of
  elements with vanishing high-frequency weighted blocks is closed in `B^s_{p,q}`.
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero`: an `Lᵖ`
  function whose blocks vanish from some index on lies in `B^s_{p,∞}`.
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_eq`: a Schwartz function whose Fourier transform
  is carried by the region where `ψⱼ = 1` lies in every Besov space, with norm `2^{js} ‖u‖_p`;
  `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_eq_of_norm_le` is the low-frequency case `j = 0`,
  where the norm is `‖u‖_p` for every `s`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Definition 2.68.
* H. Triebel, *Theory of Function Spaces*, Section 2.3; completeness and the embedding in the
  tempered distributions are in Section 2.3.3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

section MemBesov

variable (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A tempered distribution `u` lies in the **inhomogeneous Besov space** `B^s_{p,q}` built from the
Littlewood–Paley partition of `φ` if its weighted blocks `2^{js} Δⱼ u` are `Lᵖ` functions forming
an `ℓ^q` sequence. See `TemperedDistribution.memBesov_iff` for the formulation with the unweighted
blocks. -/
def MemBesov (u : 𝓢'(E, F)) : Prop :=
  ∃ v : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q,
    ∀ j : ℕ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j u

variable {φ s p q}

/-- `u ∈ B^s_{p,q}` exactly when every Littlewood–Paley block `Δⱼ u` is an `Lᵖ` function `fⱼ` and
the sequence `2^{js} ‖fⱼ‖_p` lies in `ℓ^q`. -/
theorem memBesov_iff {u : 𝓢'(E, F)} :
    u.MemBesov φ s p q ↔ ∃ f : ℕ → Lp F p (volume : Measure E),
      (∀ j, littlewoodPaleyBlock F φ j u = f j) ∧
        Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • v j, fun j ↦ ?_,
      (lp.memℓp v).norm.mono fun j ↦ le_of_eq ?_⟩
    · rw [Lp.toTemperedDistribution_smul, hv,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]
    · rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_inv,
        Complex.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
  · rintro ⟨f, hf, hmem⟩
    refine ⟨⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j, hmem.mono fun j ↦ le_of_eq ?_⟩,
      fun j ↦ ?_⟩
    · rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
    · -- The `j`-th entry of the anonymous `lp` element is `2^{js} • f j` by definition: `lp`
      -- coerces through `Subtype.val` and has no lemma evaluating an anonymous constructor.
      rw [hf j]
      exact Lp.toTemperedDistribution_smul _ (f j)

/-- If the Littlewood–Paley blocks `Δⱼ u` are the `Lᵖ` functions `fⱼ`, then `u ∈ B^s_{p,q}` exactly
when the sequence `2^{js} ‖fⱼ‖_p` lies in `ℓ^q`. -/
theorem memBesov_iff_memℓp {u : 𝓢'(E, F)} {f : ℕ → Lp F p (volume : Measure E)}
    (hf : ∀ j, littlewoodPaleyBlock F φ j u = f j) :
    u.MemBesov φ s p q ↔ Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  refine ⟨fun hu ↦ ?_, fun h ↦ memBesov_iff.2 ⟨f, hf, h⟩⟩
  obtain ⟨g, hg, hmem⟩ := memBesov_iff.1 hu
  -- An `Lᵖ` function is determined by its tempered distribution, so `g = f`.
  have hgf : g = f := funext fun j ↦
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hg, hf]
  rwa [hgf] at hmem

/-- **A distribution with a single block.** If the Littlewood–Paley blocks of `u` vanish except
for the block of index `m`, which is the `Lᵖ` function `f`, then `u ∈ B^s_{p,q}` for every `s` and
`q`. -/
theorem memBesov_of_littlewoodPaleyBlock_eq_ite {u : 𝓢'(E, F)} {m : ℕ}
    {f : Lp F p (volume : Measure E)}
    (hu : ∀ k, littlewoodPaleyBlock F φ k u = if k = m then (f : 𝓢'(E, F)) else 0) :
    u.MemBesov φ s p q := by
  refine memBesov_iff.2 ⟨fun k ↦ if k = m then f else 0, fun k ↦ ?_, ?_⟩
  · rw [hu k]
    by_cases hk : k = m <;> simp [hk]
  · refine (memℓp_zero ((Set.finite_singleton m).subset fun k hk ↦ ?_)).of_exponent_ge bot_le
    by_contra hkm
    exact hk (by simp [Set.mem_singleton_iff.not.1 hkm])

theorem MemBesov.zero : (0 : 𝓢'(E, F)).MemBesov φ s p q :=
  ⟨0, fun j ↦ by simp⟩

theorem MemBesov.add {u v : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (hv : v.MemBesov φ s p q) :
    (u + v).MemBesov φ s p q := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a + b, fun j ↦ ?_⟩
  rw [FunLike.coe_add, Pi.add_apply, Lp.toTemperedDistribution_add, ha, hb, map_add, smul_add]

/-- A finite sum of tempered distributions in `B^s_{p,q}` lies in `B^s_{p,q}`. -/
theorem MemBesov.sum {ι : Type*} {t : Finset ι} {g : ι → 𝓢'(E, F)}
    (hg : ∀ i ∈ t, (g i).MemBesov φ s p q) : (∑ i ∈ t, g i).MemBesov φ s p q :=
  Finset.sum_induction g (MemBesov φ s p q) (fun _ _ ↦ MemBesov.add) MemBesov.zero hg

theorem MemBesov.smul {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (c : ℂ) :
    (c • u).MemBesov φ s p q := by
  obtain ⟨a, ha⟩ := hu
  refine ⟨c • a, fun j ↦ ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, ha, map_smul, smul_comm]

/-- `B^s_{p,q}` is closed under scalar multiplication by any scalars acting on tempered
distributions through `ℂ`, such as real numbers. -/
theorem MemBesov.smul_of_tower {R : Type*} [SMul R ℂ] [SMul R 𝓢'(E, F)]
    [IsScalarTower R ℂ 𝓢'(E, F)] {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (c : R) :
    (c • u).MemBesov φ s p q := by
  rw [← smul_one_smul ℂ c u]
  exact hu.smul _

theorem MemBesov.neg {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) : (-u).MemBesov φ s p q := by
  simpa using hu.smul (-1)

theorem MemBesov.sub {u v : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (hv : v.MemBesov φ s p q) :
    (u - v).MemBesov φ s p q := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

end MemBesov

end TemperedDistribution

namespace TauCeti

open TemperedDistribution

variable (F) in
/-- The **inhomogeneous Besov space** `B^s_{p,q}` built from the Littlewood–Paley partition of the
bump function `φ`: the tempered distributions `u` whose weighted Littlewood–Paley blocks
`2^{js} Δⱼ u` are `Lᵖ` functions forming an `ℓ^q` sequence. An element stores both `u` and this
sequence, which determine each other. For `1 ≤ q` it is a normed space with
`‖u‖ = ‖(2^{js} ‖Δⱼ u‖_p)ⱼ‖_{ℓ^q}`. -/
structure BesovSpace (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- The underlying tempered distribution. -/
  toDistr : 𝓢'(E, F)
  /-- The weighted Littlewood–Paley blocks `(2^{js} Δⱼ u)ⱼ`, an `ℓ^q` sequence of `Lᵖ`
  functions. -/
  weightedBlocks : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q
  /-- The `j`-th weighted block is the `j`-th Littlewood–Paley block of `toDistr`, multiplied
  by `2^{js}`. -/
  coe_weightedBlocks_apply : ∀ j : ℕ, (weightedBlocks j : 𝓢'(E, F)) =
    (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j toDistr

namespace BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The tempered distribution of an element of `B^s_{p,q}` lies in `B^s_{p,q}`. -/
theorem memBesov_toDistr (u : BesovSpace F φ s p q) : u.toDistr.MemBesov φ s p q :=
  ⟨u.weightedBlocks, u.coe_weightedBlocks_apply⟩

/-- An element of a Besov space is determined by its tempered distribution. -/
@[ext]
theorem ext {u v : BesovSpace F φ s p q} (h : u.toDistr = v.toDistr) : u = v := by
  obtain ⟨u, a, ha⟩ := u
  obtain ⟨v, b, hb⟩ := v
  obtain rfl : u = v := h
  obtain rfl : a = b := lp.ext <| funext fun j ↦
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ha, hb]
  rfl

/-- An element of a Besov space is determined by its weighted Littlewood–Paley blocks. -/
theorem weightedBlocks_injective :
    Function.Injective (weightedBlocks : BesovSpace F φ s p q → _) := by
  intro u v h
  ext1
  refine eq_of_forall_littlewoodPaleyBlock_eq φ fun j ↦ smul_right_injective _
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos (s * j)).ne') ?_
  simp only [← coe_weightedBlocks_apply, h]

instance : Zero (BesovSpace F φ s p q) where
  zero := ⟨0, 0, fun j ↦ by simp⟩

instance : Add (BesovSpace F φ s p q) where
  add u v := ⟨u.toDistr + v.toDistr, u.weightedBlocks + v.weightedBlocks, fun j ↦ by
    simp [smul_add, ← u.coe_weightedBlocks_apply, ← v.coe_weightedBlocks_apply]⟩

instance : Neg (BesovSpace F φ s p q) where
  neg u := ⟨-u.toDistr, -u.weightedBlocks, fun j ↦ by
    simp [← u.coe_weightedBlocks_apply]⟩

instance : Sub (BesovSpace F φ s p q) where
  sub u v := ⟨u.toDistr - v.toDistr, u.weightedBlocks - v.weightedBlocks, fun j ↦ by
    simp [smul_sub, ← u.coe_weightedBlocks_apply, ← v.coe_weightedBlocks_apply]⟩

instance : SMul ℂ (BesovSpace F φ s p q) where
  smul c u := ⟨c • u.toDistr, c • u.weightedBlocks, fun j ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, u.coe_weightedBlocks_apply,
      map_smul, smul_comm]⟩

instance : SMul ℕ (BesovSpace F φ s p q) where
  smul n u := (n : ℂ) • u

instance : SMul ℤ (BesovSpace F φ s p q) where
  smul n u := (n : ℂ) • u

@[simp]
theorem toDistr_zero : (0 : BesovSpace F φ s p q).toDistr = 0 := (rfl)

@[simp]
theorem weightedBlocks_zero : (0 : BesovSpace F φ s p q).weightedBlocks = 0 := (rfl)

@[simp]
theorem toDistr_add (u v : BesovSpace F φ s p q) : (u + v).toDistr = u.toDistr + v.toDistr :=
  (rfl)

@[simp]
theorem weightedBlocks_add (u v : BesovSpace F φ s p q) :
    (u + v).weightedBlocks = u.weightedBlocks + v.weightedBlocks := (rfl)

@[simp]
theorem toDistr_neg (u : BesovSpace F φ s p q) : (-u).toDistr = -u.toDistr := (rfl)

@[simp]
theorem weightedBlocks_neg (u : BesovSpace F φ s p q) :
    (-u).weightedBlocks = -u.weightedBlocks := (rfl)

@[simp]
theorem toDistr_sub (u v : BesovSpace F φ s p q) : (u - v).toDistr = u.toDistr - v.toDistr :=
  (rfl)

@[simp]
theorem weightedBlocks_sub (u v : BesovSpace F φ s p q) :
    (u - v).weightedBlocks = u.weightedBlocks - v.weightedBlocks := (rfl)

@[simp]
theorem toDistr_smul (c : ℂ) (u : BesovSpace F φ s p q) : (c • u).toDistr = c • u.toDistr :=
  (rfl)

@[simp]
theorem weightedBlocks_smul (c : ℂ) (u : BesovSpace F φ s p q) :
    (c • u).weightedBlocks = c • u.weightedBlocks := (rfl)

@[simp]
theorem toDistr_nsmul (n : ℕ) (u : BesovSpace F φ s p q) : (n • u).toDistr = n • u.toDistr :=
  Nat.cast_smul_eq_nsmul ℂ n u.toDistr

@[simp]
theorem toDistr_zsmul (n : ℤ) (u : BesovSpace F φ s p q) : (n • u).toDistr = n • u.toDistr :=
  Int.cast_smul_eq_zsmul ℂ n u.toDistr

instance : AddCommGroup (BesovSpace F φ s p q) :=
  fast_instance% Function.Injective.addCommGroup toDistr (fun _ _ ↦ ext) toDistr_zero
    toDistr_add toDistr_neg toDistr_sub (fun u n ↦ toDistr_nsmul n u) fun u n ↦ toDistr_zsmul n u

instance : Module ℂ (BesovSpace F φ s p q) :=
  fast_instance% Function.Injective.module ℂ
    (⟨⟨toDistr, toDistr_zero⟩, toDistr_add⟩ : BesovSpace F φ s p q →+ 𝓢'(E, F))
    (fun _ _ ↦ ext) toDistr_smul

/-- The real action on `B^s_{p,q}`, obtained from its complex structure, acts on the underlying
tempered distribution. -/
@[simp]
theorem toDistr_real_smul (a : ℝ) (u : BesovSpace F φ s p q) : (a • u).toDistr = a • u.toDistr :=
  (rfl)

variable (F φ s p q) in
/-- The weighted Littlewood–Paley blocks `u ↦ (2^{js} Δⱼ u)ⱼ`, as an injective linear map into
`ℓ^q(ℕ, Lᵖ)`. -/
def weightedBlocksₗ :
    BesovSpace F φ s p q →ₗ[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q where
  toFun := weightedBlocks
  map_add' := weightedBlocks_add
  map_smul' := weightedBlocks_smul

@[simp]
theorem weightedBlocksₗ_apply (u : BesovSpace F φ s p q) :
    weightedBlocksₗ F φ s p q u = u.weightedBlocks := (rfl)

/-- The Littlewood–Paley block `Δⱼ u` of an element of a Besov space, as an `Lᵖ` function. -/
def block (u : BesovSpace F φ s p q) (j : ℕ) : Lp F p (volume : Measure E) :=
  (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • u.weightedBlocks j

/-- The `Lᵖ` function `u.block j` is the Littlewood–Paley block `Δⱼ u`. -/
@[simp]
theorem coe_block (u : BesovSpace F φ s p q) (j : ℕ) :
    (u.block j : 𝓢'(E, F)) = littlewoodPaleyBlock F φ j u.toDistr := by
  rw [block, Lp.toTemperedDistribution_smul, coe_weightedBlocks_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

/-- The block `u.block j` vanishes exactly when the Littlewood–Paley block `Δⱼ u` does. -/
theorem block_eq_zero_iff {u : BesovSpace F φ s p q} {j : ℕ} :
    u.block j = 0 ↔ littlewoodPaleyBlock F φ j u.toDistr = 0 := by
  rw [← coe_block, ← Lp.toTemperedDistribution_zero (F := F) (p := p) (μ := volume),
    Lp.toTemperedDistribution_injective.eq_iff]

theorem weightedBlocks_apply (u : BesovSpace F φ s p q) (j : ℕ) :
    u.weightedBlocks j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • u.block j := by
  rw [block, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

theorem norm_weightedBlocks_apply (u : BesovSpace F φ s p q) (j : ℕ) :
    ‖u.weightedBlocks j‖ = 2 ^ (s * j) * ‖u.block j‖ := by
  rw [weightedBlocks_apply, norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- The weighted block norms `2^{js} ‖Δⱼ u‖_p` of `u ∈ B^s_{p,q}`, as an element of `ℓ^q`. -/
def weightedBlockNorms (u : BesovSpace F φ s p q) : lp (fun _ : ℕ ↦ ℝ) q :=
  lp.toNorm u.weightedBlocks

@[simp]
theorem weightedBlockNorms_apply (u : BesovSpace F φ s p q) (j : ℕ) :
    u.weightedBlockNorms j = 2 ^ (s * j) * ‖u.block j‖ :=
  by rw [weightedBlockNorms, lp.coe_toNorm, norm_weightedBlocks_apply]

@[simp]
theorem block_zero (j : ℕ) : (0 : BesovSpace F φ s p q).block j = 0 := by
  simp [block]

@[simp]
theorem block_add (u v : BesovSpace F φ s p q) (j : ℕ) :
    (u + v).block j = u.block j + v.block j := by
  simp [block, smul_add]

@[simp]
theorem block_neg (u : BesovSpace F φ s p q) (j : ℕ) : (-u).block j = -u.block j := by
  simp [block]

@[simp]
theorem block_sub (u v : BesovSpace F φ s p q) (j : ℕ) :
    (u - v).block j = u.block j - v.block j := by
  simp [block, smul_sub]

@[simp]
theorem block_smul (c : ℂ) (u : BesovSpace F φ s p q) (j : ℕ) :
    (c • u).block j = c • u.block j := by
  rw [block, block, weightedBlocks_smul, FunLike.coe_smul, Pi.smul_apply, smul_comm]

variable (F φ s p q) in
/-- The `j`-th Littlewood–Paley block `u ↦ Δⱼ u` as a `ℂ`-linear map `B^s_{p,q} →ₗ[ℂ] Lᵖ`. -/
def blockₗ (j : ℕ) : BesovSpace F φ s p q →ₗ[ℂ] Lp F p (volume : Measure E) where
  toFun u := u.block j
  map_add' u v := block_add u v j
  map_smul' c u := block_smul c u j

@[simp]
theorem blockₗ_apply (u : BesovSpace F φ s p q) (j : ℕ) :
    blockₗ F φ s p q j u = u.block j := by simp [blockₗ]

/-- Elements of two Besov spaces with the same tempered distribution have the same blocks. -/
theorem block_eq_of_toDistr_eq {s' : ℝ} {q' : ℝ≥0∞} {u : BesovSpace F φ s p q}
    {v : BesovSpace F φ s' p q'} (h : u.toDistr = v.toDistr) (j : ℕ) : u.block j = v.block j :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, coe_block, h]

/-- A tempered distribution in `B^s_{p,q}`, as an element of the bundled Besov space. -/
def _root_.TemperedDistribution.MemBesov.toBesovSpace {u : 𝓢'(E, F)}
    (hu : u.MemBesov φ s p q) : BesovSpace F φ s p q :=
  ⟨u, hu.choose, hu.choose_spec⟩

@[simp]
theorem _root_.TemperedDistribution.MemBesov.toDistr_toBesovSpace {u : 𝓢'(E, F)}
    (hu : u.MemBesov φ s p q) : hu.toBesovSpace.toDistr = u := (rfl)

section Normed

variable [Fact (1 ≤ q)]

instance : NormedAddCommGroup (BesovSpace F φ s p q) :=
  fast_instance% NormedAddCommGroup.induced _ _ (weightedBlocksₗ F φ s p q)
    (by exact weightedBlocks_injective)

/-- The Besov norm of `u` is the `ℓ^q(ℕ, Lᵖ)` norm of its weighted blocks. -/
@[simp]
theorem norm_weightedBlocks (u : BesovSpace F φ s p q) : ‖u.weightedBlocks‖ = ‖u‖ := by rfl

instance : NormedSpace ℂ (BesovSpace F φ s p q) where
  norm_smul_le c u := by simp [← norm_weightedBlocks, norm_smul]

variable (F φ s p q) in
/-- The weighted Littlewood–Paley blocks `u ↦ (2^{js} Δⱼ u)ⱼ`, as a linear isometry into
`ℓ^q(ℕ, Lᵖ)`: the Besov norm is the norm induced by the weighted blocks. -/
def weightedBlocksₗᵢ :
    BesovSpace F φ s p q →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) q where
  toLinearMap := weightedBlocksₗ F φ s p q
  norm_map' := norm_weightedBlocks

@[simp]
theorem weightedBlocksₗᵢ_apply (u : BesovSpace F φ s p q) :
    weightedBlocksₗᵢ F φ s p q u = u.weightedBlocks := (rfl)

/-- **The single-block bound.** Each weighted block `2^{js} ‖Δⱼ u‖_p` is at most `‖u‖`. -/
theorem rpow_mul_norm_block_le (u : BesovSpace F φ s p q) (j : ℕ) :
    2 ^ (s * j) * ‖u.block j‖ ≤ ‖u‖ := by
  rw [← norm_weightedBlocks_apply, ← norm_weightedBlocks]
  exact lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ j

/-- The weighted block norm of `u` exceeds that of `v` by at most `‖u - v‖`. -/
theorem rpow_mul_norm_block_le_norm_sub_add (u v : BesovSpace F φ s p q) (j : ℕ) :
    2 ^ (s * j) * ‖u.block j‖ ≤ ‖u - v‖ + 2 ^ (s * j) * ‖v.block j‖ := by
  have hsub := rpow_mul_norm_block_le (u - v) j
  rw [block_sub] at hsub
  calc 2 ^ (s * j) * ‖u.block j‖
      ≤ 2 ^ (s * j) * ‖u.block j - v.block j‖ + 2 ^ (s * j) * ‖v.block j‖ := by
        rw [← mul_add]; gcongr; exact norm_le_norm_sub_add _ _
    _ ≤ ‖u - v‖ + 2 ^ (s * j) * ‖v.block j‖ := by gcongr

/-- The `ℓ^q` norm of the weighted block norms of `u` is the Besov norm of `u`. -/
@[simp]
theorem norm_weightedBlockNorms (u : BesovSpace F φ s p q) : ‖u.weightedBlockNorms‖ = ‖u‖ := by
  rw [weightedBlockNorms, lp.norm_toNorm, norm_weightedBlocks]

/-- **The single-block bound, unweighted:** `‖Δⱼ u‖_p ≤ (2^{-s})^j ‖u‖`. -/
theorem norm_block_le (u : BesovSpace F φ s p q) (j : ℕ) :
    ‖u.block j‖ ≤ (2 ^ (-s)) ^ j * ‖u‖ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, neg_mul, Real.rpow_neg zero_le_two,
    ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact rpow_mul_norm_block_le u j

/-- **The block norms at negative regularity.** If `u ∈ B^s_{p,q}` with `s < 0`, then
`∑_{k < m} ‖Δₖ u‖_p ≤ 2^{-s m} ‖u‖ / (2^{-s} - 1)`, since the blocks satisfy
`‖Δₖ u‖_p ≤ 2^{-s k} ‖u‖` and `∑_{k < m} 2^{-s k} ≤ 2^{-s m} / (2^{-s} - 1)`. -/
theorem sum_norm_block_le_of_neg (hs : s < 0) (u : BesovSpace F φ s p q) (m : ℕ) :
    ∑ k ∈ Finset.range m, ‖u.block k‖ ≤ 2 ^ (-s * m) / (2 ^ (-s) - 1) * ‖u‖ := by
  set x : ℝ := 2 ^ (-s)
  have hx : 1 < x := Real.one_lt_rpow one_lt_two (neg_pos.2 hs)
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ (-s * k) = x ^ k := fun k ↦ by
    rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
  calc ∑ k ∈ Finset.range m, ‖u.block k‖ ≤ ∑ k ∈ Finset.range m, x ^ k * ‖u‖ :=
        Finset.sum_le_sum fun k _ ↦ u.norm_block_le k
    _ = (x ^ m - 1) / (x - 1) * ‖u‖ := by rw [← Finset.sum_mul, geom_sum_eq hx.ne']
    _ ≤ x ^ m / (x - 1) * ‖u‖ := by
        gcongr
        linarith
    _ = 2 ^ (-s * m) / (2 ^ (-s) - 1) * ‖u‖ := by rw [hpow]

/-- **The blocks depend continuously on the element:** `‖Δⱼ u‖_p ≤ 2^{-js} ‖u‖`. -/
theorem continuous_block (j : ℕ) : Continuous fun u : BesovSpace F φ s p q ↦ u.block j := by
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun u : BesovSpace F φ s p q ↦ u.block j) fun u v ↦ block_add u v j)
    ((2 : ℝ) ^ (s * j))⁻¹ fun u ↦ ?_
  rw [AddMonoidHom.mk'_apply, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact rpow_mul_norm_block_le u j

/-- For `q < ∞` the Besov norm is `(∑ⱼ (2^{js} ‖Δⱼ u‖_p)^q)^{1/q}`. -/
theorem norm_eq_tsum_rpow (hq : q ≠ ∞) (u : BesovSpace F φ s p q) :
    ‖u‖ = (∑' j : ℕ, (2 ^ (s * j) * ‖u.block j‖) ^ q.toReal) ^ (1 / q.toReal) := by
  rw [← norm_weightedBlocks,
    lp.norm_eq_tsum_rpow (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq)]
  simp_rw [norm_weightedBlocks_apply]

/-- For `q < ∞` the `q`-th power of the Besov norm is the sum `∑ⱼ (2^{js} ‖Δⱼ u‖_p)^q`. -/
theorem hasSum_norm (hq : q ≠ ∞) (u : BesovSpace F φ s p q) :
    HasSum (fun j : ℕ ↦ (2 ^ (s * j) * ‖u.block j‖) ^ q.toReal) (‖u‖ ^ q.toReal) := by
  have h := lp.hasSum_norm (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq)
    u.weightedBlocks
  simpa only [norm_weightedBlocks_apply, norm_weightedBlocks] using h

open Filter Topology in
omit [Fact (1 ≤ q)] in
/-- For `q < ∞` the weighted blocks vanish at high frequency: `2^{js} ‖Δⱼ u‖_p → 0`. -/
theorem tendsto_rpow_mul_norm_block (hq : q ≠ ∞) (u : BesovSpace F φ s p q) :
    Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖u.block j‖) atTop (𝓝 0) := by
  simp_rw [← norm_weightedBlocks_apply]
  have hmem := lp.memℓp u.weightedBlocks
  rcases eq_or_ne q 0 with rfl | hq0'
  · -- For `q = 0` only finitely many blocks are nonzero.
    refine tendsto_const_nhds.congr' ?_
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hmem.finite_dsupport.compl_mem_cofinite] with j hj
    exact (norm_eq_zero.2 (not_not.1 hj)).symm
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq0' hq
    have h := (hmem.summable hq0).tendsto_atTop_zero.rpow_const
      (p := q.toReal⁻¹) (Or.inr (inv_nonneg.2 hq0.le))
    rw [Real.zero_rpow (inv_ne_zero hq0.ne')] at h
    exact h.congr fun j ↦ Real.rpow_rpow_inv (norm_nonneg _) hq0.ne'

open Filter Topology in
/-- The set of `u ∈ B^s_{p,q}` whose weighted block norms `2^{js} ‖Δⱼ u‖_p` vanish at high
frequency is closed in `B^s_{p,q}` (nontrivial at `q = ∞`; for `q < ∞` it is the whole space by
`tendsto_rpow_mul_norm_block`). -/
theorem isClosed_setOf_tendsto_rpow_mul_norm_block :
    IsClosed {u : BesovSpace F φ s p q |
      Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ‖u.block j‖) atTop (𝓝 0)} := by
  refine closure_subset_iff_isClosed.mp fun u hu ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨v, hv, hvu⟩ := Metric.mem_closure_iff.1 hu (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hvu
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hv (ε / 2) (half_pos hε)
  refine ⟨J, fun j hj ↦ ?_⟩
  have hvj := hJ j hj
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hvj ⊢
  linarith [rpow_mul_norm_block_le_norm_sub_add u v j]

/-- For `q = 2` the squared Besov norm is the sum `∑ⱼ (2^{js} ‖Δⱼ u‖_p)²`. -/
theorem hasSum_norm_sq (u : BesovSpace F φ s p 2) :
    HasSum (fun j : ℕ ↦ (2 ^ (s * j) * ‖u.block j‖) ^ 2) (‖u‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hasSum_norm (by simp) u

/-- For `q = ∞` the Besov norm is `supⱼ 2^{js} ‖Δⱼ u‖_p`. -/
theorem norm_eq_ciSup (u : BesovSpace F φ s p ∞) :
    ‖u‖ = ⨆ j : ℕ, 2 ^ (s * j) * ‖u.block j‖ := by
  rw [← norm_weightedBlocks, lp.norm_eq_ciSup]
  simp_rw [norm_weightedBlocks_apply]

/-- **The norm of an element with a single block.** If every Littlewood–Paley block of `u` other
than `Δₘ u` vanishes, then `‖u‖ = 2^{ms} ‖Δₘ u‖_p`, for every `q`. -/
theorem norm_eq_of_block_eq_zero {u : BesovSpace F φ s p q} {m : ℕ}
    (hu : ∀ k, k ≠ m → u.block k = 0) : ‖u‖ = 2 ^ (s * m) * ‖u.block m‖ := by
  have h : u.weightedBlocks = lp.single q m (u.weightedBlocks m) := by
    refine lp.ext (funext fun k ↦ ?_)
    rcases eq_or_ne k m with rfl | hk
    · rw [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hk, weightedBlocks_apply, hu k hk, smul_zero]
  rw [← norm_weightedBlocks, h, lp.norm_single (zero_lt_one.trans_le Fact.out),
    norm_weightedBlocks_apply]

/-- **The norm of an element with finitely many blocks.** For `q < ∞`, if the Littlewood–Paley
blocks of `u` vanish outside a finite set `t` of indices, then
`‖u‖^q = ∑_{k ∈ t} (2^{ks} ‖Δₖ u‖_p)^q`. -/
theorem norm_rpow_eq_sum_of_block_eq_zero (hq : q ≠ ∞) {u : BesovSpace F φ s p q}
    {t : Finset ℕ} (hu : ∀ k ∉ t, u.block k = 0) :
    ‖u‖ ^ q.toReal = ∑ k ∈ t, (2 ^ (s * k) * ‖u.block k‖) ^ q.toReal := by
  refine (hasSum_norm hq u).unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
  rw [hu k hk, norm_zero, mul_zero,
    Real.zero_rpow (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq).ne']

/-- **The norm of an element with finitely many blocks, for `q = ∞`.** If the Littlewood–Paley
blocks of `u ∈ B^s_{p,∞}` vanish outside a nonempty finite set `t` of indices, then `‖u‖` is the
largest of the weighted block norms `2^{ks} ‖Δₖ u‖_p`, `k ∈ t`. -/
theorem norm_eq_sup'_of_block_eq_zero {u : BesovSpace F φ s p ∞} {t : Finset ℕ}
    (ht : t.Nonempty) (hu : ∀ k ∉ t, u.block k = 0) :
    ‖u‖ = t.sup' ht fun k : ℕ ↦ 2 ^ (s * k) * ‖u.block k‖ := by
  refine le_antisymm ?_ (Finset.sup'_le ht _ fun k _ ↦ rpow_mul_norm_block_le u k)
  rw [norm_eq_ciSup]
  refine ciSup_le fun k ↦ ?_
  by_cases hk : k ∈ t
  · exact Finset.le_sup' (fun k : ℕ ↦ 2 ^ (s * k) * ‖u.block k‖) hk
  · obtain ⟨i, hi⟩ := ht
    rw [hu k hk, norm_zero, mul_zero]
    exact (by positivity : (0 : ℝ) ≤ 2 ^ (s * i) * ‖u.block i‖).trans
      (Finset.le_sup' (fun k : ℕ ↦ 2 ^ (s * k) * ‖u.block k‖) hi)

/-- **Membership from a bound on the blocks.** If the blocks `Δⱼ u` of a tempered distribution
are `Lᵖ` functions `gⱼ` with `2^{js} ‖gⱼ‖_p ≤ bⱼ` for a sequence `b ∈ ℓ^q`, then `u` is an element
of `B^s_{p,q}` of norm at most `‖b‖`. -/
theorem exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq {u : 𝓢'(E, F)}
    (g : ℕ → Lp F p (volume : Measure E)) (b : lp (fun _ : ℕ ↦ ℝ) q)
    (hg : ∀ j, littlewoodPaleyBlock F φ j u = g j) (hb : ∀ j : ℕ, 2 ^ (s * j) * ‖g j‖ ≤ b j) :
    ∃ v : BesovSpace F φ s p q, v.toDistr = u ∧ ‖v‖ ≤ ‖b‖ := by
  have hu : u.MemBesov φ s p q := memBesov_iff.2 ⟨g, hg, (lp.memℓp b).mono fun j ↦
    (Real.norm_of_nonneg (by positivity)).trans_le (hb j)⟩
  refine ⟨hu.toBesovSpace, hu.toDistr_toBesovSpace, ?_⟩
  rw [← norm_weightedBlocks]
  refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦ ?_
  have hj : hu.toBesovSpace.block j = g j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, coe_block,
        MemBesov.toDistr_toBesovSpace, hg j]
  rw [norm_weightedBlocks_apply, hj]
  exact (hb j).trans (Real.le_norm_self _)

/-- **Membership in `B^s_{p,∞}` from a uniform bound on the blocks.** If the blocks `Δⱼ u` of a
tempered distribution are `Lᵖ` functions `gⱼ` with `2^{js} ‖gⱼ‖_p ≤ c` for every `j`, then `u` is
an element of `B^s_{p,∞}` of norm at most `c`. -/
theorem exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le {u : 𝓢'(E, F)}
    (g : ℕ → Lp F p (volume : Measure E)) {c : ℝ}
    (hg : ∀ j, littlewoodPaleyBlock F φ j u = g j) (hc : ∀ j : ℕ, 2 ^ (s * j) * ‖g j‖ ≤ c) :
    ∃ v : BesovSpace F φ s p ∞, v.toDistr = u ∧ ‖v‖ ≤ c := by
  have hc0 : 0 ≤ c := (by positivity : (0 : ℝ) ≤ 2 ^ (s * (0 : ℕ)) * ‖g 0‖).trans (hc 0)
  -- The constant sequence `c` lies in `ℓ^∞` and bounds the weighted blocks.
  let b : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun _ ↦ c, memℓp_infty ⟨c, by rintro _ ⟨_, rfl⟩; exact (Real.norm_of_nonneg hc0).le⟩⟩
  -- The entries of the anonymous `lp` element `b` are `c` by definition:
  -- `lp` coerces through `Subtype.val` and has no lemma evaluating an anonymous constructor.
  have hbj (j : ℕ) : b j = c := rfl
  obtain ⟨v, hv, hvb⟩ := exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq g b hg
    fun j ↦ (hc j).trans_eq (hbj j).symm
  exact ⟨v, hv, hvb.trans (lp.norm_le_of_forall_le hc0 fun _ ↦ (Real.norm_of_nonneg hc0).le)⟩

/-- **A blockwise criterion for Besov membership.** Let `u ∈ B^s_{p,q}` and `B` a real number. If
every block `Δ'ⱼ w`, for a bump function `φ'`, of a tempered distribution `w` with values in `F'` is
an `L^{p'}` function `gⱼ` with `2^{js'} ‖gⱼ‖_{p'} ≤ B 2^{js} ‖Δⱼ u‖_p`, then `w ∈ B^{s'}_{p',q}`
(for `φ'`) with `‖w‖_{B^{s'}_{p',q}} ≤ B ‖u‖_{B^s_{p,q}}`. -/
theorem exists_toDistr_eq_and_norm_le_of_block {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℂ F'] [CompleteSpace F'] {φ' : ContDiffBump (0 : E)} {p' : ℝ≥0∞}
    [Fact (1 ≤ p')] {s' B : ℝ}
    (u : BesovSpace F φ s p q) {w : 𝓢'(E, F')} (g : ℕ → Lp F' p' (volume : Measure E))
    (hg : ∀ j, littlewoodPaleyBlock F' φ' j w = g j)
    (hgn : ∀ j : ℕ, 2 ^ (s' * j) * ‖g j‖ ≤ B * (2 ^ (s * j) * ‖u.block j‖)) :
    ∃ v : BesovSpace F' φ' s' p' q, v.toDistr = w ∧ ‖v‖ ≤ B * ‖u‖ := by
  obtain ⟨v, hv, hvn⟩ :=
    exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq g (B • u.weightedBlockNorms) hg
      fun j ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, weightedBlockNorms_apply]
        exact hgn j
  refine ⟨v, hv, hvn.trans ?_⟩
  rw [norm_smul, norm_weightedBlockNorms, Real.norm_eq_abs]
  rcases le_or_gt 0 B with hB | hB
  · rw [abs_of_nonneg hB]
  · -- For `B < 0` the hypothesis `hgn` forces every weighted block norm of `u` to vanish.
    have hu : ‖u‖ = 0 := by
      rw [← norm_weightedBlockNorms, norm_eq_zero]
      refine lp.ext (funext fun j ↦ ?_)
      have hx : 0 ≤ 2 ^ (s * j) * ‖u.block j‖ := by positivity
      have hg0 : 0 ≤ 2 ^ (s' * j) * ‖g j‖ := by positivity
      have := hgn j
      simp only [weightedBlockNorms_apply, FunLike.coe_zero, Pi.zero_apply]
      nlinarith
    rw [hu, mul_zero, mul_zero]

end Normed

section Complete

/-!
### Completeness and the embedding in the tempered distributions

The Bessel potential `J^{s-1}` maps `B^s_{p,q}` boundedly into `Lᵖ`. On the `j`-th block it acts
with norm `O(2^{j(s-1)})`, by
`TemperedDistribution.exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le`, so the series
`∑ⱼ J^{s-1} Δⱼ u` converges absolutely in `Lᵖ`
(`TauCeti.exists_hasSum_and_norm_le_of_two_rpow_mul_le`). Hence `u = J^{1-s} (J^{s-1} u)`
depends continuously on `u`, and the limit of a Cauchy sequence `uₙ` in `B^s_{p,q}` is `J^{1-s}`
of the `Lᵖ` limit of the `J^{s-1} uₙ`.
-/

open Filter Topology

variable [Fact (1 ≤ q)]

/-- The Bessel potential `J^{s-1}` of an element of `B^s_{p,q}` is an `Lᵖ` function, with norm at
most a constant multiple of the Besov norm: `J^{s-1} Δⱼ u` has `Lᵖ` norm `O(2^{-j} ‖u‖)`, so the
series `∑ⱼ J^{s-1} Δⱼ u` converges absolutely in `Lᵖ`. -/
private theorem exists_besselPotential_toDistr_eq_and_norm_le :
    ∃ C : ℝ, ∀ u : BesovSpace F φ s p q, ∃ g : Lp F p (volume : Measure E),
      besselPotential E F (s - 1) u.toDistr = g ∧ ‖g‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hJ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ (s - 1)
  refine ⟨2 * C, fun u ↦ ?_⟩
  -- `J^{s-1} Δⱼ u` is the `Lᵖ` function `h j`, and `2^{js} ‖Δⱼ u‖_p ≤ ‖u‖`.
  choose h hh hhn using fun j : ℕ ↦ hJ j u.toDistr (u.block j) (coe_block u j).symm
  obtain ⟨w, hw, hwn⟩ := exists_hasSum_and_norm_le_of_two_rpow_mul_le (t := fun j ↦ (j : ℝ)) hC0
    (fun _ ↦ le_rfl) (rpow_mul_norm_block_le u) hhn
  refine ⟨w, ?_, hwn⟩
  -- Both sides are limits of `J^{s-1} ∑_{j < N} Δⱼ u = ∑_{j < N} h j` in `𝓢'(E, F)`.
  refine tendsto_nhds_unique (((besselPotential E F (s - 1)).continuous.tendsto _).comp
    (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)) ?_
  have hlim := (hw.map (Lp.toTemperedDistributionCLM F volume p)
    (Lp.toTemperedDistributionCLM F volume p).continuous).tendsto_sum_nat
  simpa only [Function.comp_def, map_sum, Lp.toTemperedDistributionCLM_apply, ← hh] using hlim

variable (F φ s p q) in
/-- The Bessel potential `u ↦ J^{s-1} u` from `B^s_{p,q}` to `Lᵖ`, an auxiliary continuous linear
map: `B^s_{p,q}` lies in the tempered distributions as `J^{1-s}` of its image. -/
private def besselPotentialLp : BesovSpace F φ s p q →L[ℂ] Lp F p (volume : Measure E) :=
  .ofTendstoOfInjective (Lp.toTemperedDistributionCLM F volume p)
    (LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot) (l := (⊤ : Filter Unit))
    (fun _ ↦ (besselPotential E F (s - 1) : 𝓢'(E, F) →ₗ[ℂ] 𝓢'(E, F)) ∘ₗ
      { toFun := toDistr, map_add' := toDistr_add, map_smul' := toDistr_smul })
    fun u ↦ (exists_besselPotential_toDistr_eq_and_norm_le.choose_spec u).imp fun _ hg ↦
      ⟨tendsto_const_nhds_iff.2 hg.1, hg.2⟩

/-- `besselPotentialLp` computes the Bessel potential `J^{s-1}`. -/
private theorem besselPotential_toDistr_eq (u : BesovSpace F φ s p q) :
    besselPotential E F (s - 1) u.toDistr = besselPotentialLp F φ s p q u := by
  -- `besselPotentialLp` is built from the constant family `J^{s-1} u` over the filter `⊤` on
  -- `Unit`, so its limit characterisation is the equation itself.
  rw [← Lp.toTemperedDistributionCLM_apply, besselPotentialLp]
  refine tendsto_const_nhds_iff.1 <|
    Tendsto.congr (fun _ ↦ ?_) (ContinuousLinearMap.tendsto_ofTendstoOfInjective _ _ _ _ u)
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe]

/-- The tempered distribution of `u` is `J^{1-s}` applied to the `Lᵖ` function `J^{s-1} u`. -/
private theorem toDistr_eq_besselPotential (u : BesovSpace F φ s p q) :
    u.toDistr = besselPotential E F (1 - s) (besselPotentialLp F φ s p q u) := by
  rw [← besselPotential_toDistr_eq, besselPotential_besselPotential_apply,
    show s - 1 + (1 - s) = 0 by ring, besselPotential_zero, ContinuousLinearMap.id_apply]

/-- **Besov spaces embed continuously in the tempered distributions.** The map
`B^s_{p,q} → 𝓢'(E, F)` sending `u` to its tempered distribution is continuous. -/
theorem continuous_toDistr : Continuous (toDistr : BesovSpace F φ s p q → 𝓢'(E, F)) := by
  have h : (toDistr : BesovSpace F φ s p q → 𝓢'(E, F)) = besselPotential E F (1 - s) ∘L
      Lp.toTemperedDistributionCLM F volume p ∘L besselPotentialLp F φ s p q := by
    ext1 u
    simp [toDistr_eq_besselPotential u]
  rw [h]
  exact ContinuousLinearMap.continuous _

variable (F φ s p q) in
/-- The inclusion `B^s_{p,q} ⊆ 𝓢'(E, F)`, as a continuous linear map. -/
def toDistrCLM : BesovSpace F φ s p q →L[ℂ] 𝓢'(E, F) where
  toFun := toDistr
  map_add' := toDistr_add
  map_smul' := toDistr_smul
  cont := continuous_toDistr

@[simp]
theorem toDistrCLM_apply (u : BesovSpace F φ s p q) : toDistrCLM F φ s p q u = u.toDistr :=
  (rfl)

/-- The inclusion `B^s_{p,q} →L[ℂ] 𝓢'(E, F)` is injective. -/
theorem toDistrCLM_injective : Function.Injective (toDistrCLM F φ s p q) :=
  fun _ _ h ↦ ext <| by simpa only [toDistrCLM_apply] using h

/-- The weighted blocks form an isometry from `B^s_{p,q}` into `ℓ^q(ℕ, Lᵖ)`. -/
theorem isometry_weightedBlocks :
    Isometry (weightedBlocks : BesovSpace F φ s p q → _) :=
  AddMonoidHomClass.isometry_of_norm (weightedBlocksₗ F φ s p q) norm_weightedBlocks

/-- **Besov spaces are complete.** For `1 ≤ q`, the Besov space `B^s_{p,q}` is a Banach space. -/
instance : CompleteSpace (BesovSpace F φ s p q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- The weighted blocks converge in `ℓ^q(ℕ, Lᵖ)` to some `w`, and `J^{s-1} u` converges in `Lᵖ`
  -- to some `g`; then `J^{1-s} g` is a tempered distribution whose weighted blocks are `w`.
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (isometry_weightedBlocks.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    ((besselPotentialLp F φ s p q).uniformContinuous.comp_cauchySeq hu)
  have hv : Tendsto (fun n ↦ (u n).toDistr) atTop
      (𝓝 (besselPotential E F (1 - s) g)) := by
    have := ((besselPotential E F (1 - s) ∘L
      Lp.toTemperedDistributionCLM F volume p).continuous.tendsto g).comp hg
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      Lp.toTemperedDistributionCLM_apply]
    exact (toDistr_eq_besselPotential (u n)).symm
  have hwv (j : ℕ) : (w j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
      littlewoodPaleyBlock F φ j (besselPotential E F (1 - s) g) :=
    lp.map_apply_eq_of_tendsto hw hv (Lp.toTemperedDistributionCLM F volume p).continuous
      ((((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j).continuous
      fun n ↦ (u n).coe_weightedBlocks_apply j
  refine ⟨⟨_, w, hwv⟩, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hw).congr fun n ↦ ?_
  rw [← norm_weightedBlocks, weightedBlocks_sub, Function.comp_apply]

end Complete

section BandLimited

variable (F φ) in
/-- **Band-limited `Lᵖ` functions lie in `B^s_{p,∞}`.** There is `C`, depending only on `φ`, such
that if the blocks `Δₖ r` of `r ∈ Lᵖ` vanish for `k ≥ M`, then `r ∈ B^s_{p,∞}` with
`‖r‖_{B^s_{p,∞}} ≤ 2^{|s| M} C ‖r‖_p`. -/
theorem exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℝ) (M : ℕ)
      (r : Lp F p (volume : Measure E)),
      (∀ k, M ≤ k → littlewoodPaleyBlock F φ k (r : 𝓢'(E, F)) = 0) →
        ∃ x : BesovSpace F φ s p ∞, x.toDistr = r ∧ ‖x‖ ≤ 2 ^ (|s| * M) * C * ‖r‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨max C₁ 0, le_max_right _ _, fun {p} _ s M r hr ↦ ?_⟩
  choose f hf hfr using fun k ↦ hC₁ k r
  -- Below `M` the weight `2^{ks}` is at most `2^{|s| M}`; from `M` on the blocks vanish.
  have hbound (k : ℕ) : 2 ^ (s * k) * ‖f k‖ ≤ 2 ^ (|s| * M) * max C₁ 0 * ‖r‖ := by
    rcases lt_or_ge k M with hk | hk
    · have hsk : s * k ≤ |s| * M :=
        (mul_le_mul_of_nonneg_right (le_abs_self s) (Nat.cast_nonneg k)).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hk.le) (abs_nonneg s))
      calc 2 ^ (s * k) * ‖f k‖ ≤ 2 ^ (|s| * M) * (max C₁ 0 * ‖r‖) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two hsk)
              ((hfr k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg r)))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hf0 : f k = 0 := Lp.toTemperedDistribution_injective <| by
        simp only [← hf k, hr k hk, Lp.toTemperedDistribution_zero]
      rw [hf0, norm_zero, mul_zero]
      positivity
  exact exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le f hf hbound

end BandLimited

section SingleBlock

variable [Fact (1 ≤ q)]

/-- **A Schwartz function carried by one block.** If on the support of the Fourier transform of a
Schwartz function `f` the piece `ψⱼ` equals `1` and every other piece vanishes, then `f` lies in
every Besov space `B^s_{p,q}`, with norm `2^{js} ‖f‖_p`. -/
theorem exists_toDistr_eq_and_norm_eq (j : ℕ) (f : 𝓢(E, F))
    (hf : ∀ k ξ, 𝓕 f ξ ≠ 0 → φ.inhomogeneousLittlewoodPaley k ξ = if k = j then 1 else 0) :
    ∃ v : BesovSpace F φ s p q, v.toDistr = f ∧ ‖v‖ = 2 ^ (s * j) * ‖f.toLp p‖ := by
  refine ⟨⟨f, lp.single q j ((((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f.toLp p), fun k ↦ ?_⟩, rfl, ?_⟩
  · rw [littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite φ hf]
    split_ifs with hk
    · subst hk
      rw [lp.single_apply_self, Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_toLp_eq]
    · rw [lp.single_apply_ne _ _ _ hk, smul_zero, Lp.toTemperedDistribution_zero]
  · rw [← norm_weightedBlocks, lp.norm_single (zero_lt_one.trans_le Fact.out), norm_smul,
      Complex.norm_of_nonneg (by positivity)]

/-- **Low frequencies.** A Schwartz function whose Fourier transform vanishes outside the ball of
radius `φ.rIn`, where `φ = 1`, lies in every Besov space `B^s_{p,q}` with norm `‖f‖_p`,
independently of `s`. -/
theorem exists_toDistr_eq_and_norm_eq_of_norm_le (f : 𝓢(E, F))
    (hf : ∀ ξ, 𝓕 f ξ ≠ 0 → ‖ξ‖ ≤ φ.rIn) :
    ∃ v : BesovSpace F φ s p q, v.toDistr = f ∧ ‖v‖ = ‖f.toLp p‖ := by
  have hf' : ∀ k ξ, 𝓕 f ξ ≠ 0 → φ.inhomogeneousLittlewoodPaley k ξ = if k = 0 then 1 else 0 := by
    rintro (_ | k) ξ hξ
    · simpa using φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hf ξ hξ))
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le <| (hf ξ hξ).trans <|
        le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two)
  simpa using exists_toDistr_eq_and_norm_eq (s := s) (q := q) 0 f hf'

end SingleBlock

section BilinearSeries

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {γ : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]
  (term : ℕ → X →ₗ[ℂ] Y →ₗ[ℂ] Lp F r (volume : Measure E))
  {C : ℝ} (hC : ∀ x y, ∃ w : BesovSpace F φ γ r q,
    HasSum (fun j ↦ (term j x y : 𝓢'(E, F))) w.toDistr ∧ ‖w‖ ≤ C * ‖x‖ * ‖y‖)

/-- Bundles a bilinear series of `Lʳ` pieces whose sums in `𝓢'(E, F)` belong to `B^γ_{r,q}` with a
bilinear norm bound as a continuous bilinear map into `B^γ_{r,q}`. -/
def mkContinuousOfHasSum₂ : X →L[ℂ] Y →L[ℂ] BesovSpace F φ γ r q :=
  (LinearMap.mk₂ ℂ (fun x y ↦ (hC x y).choose)
    (fun x₁ x₂ y ↦ ext <| (hC (x₁ + x₂) y).choose_spec.1.unique <| by
      simpa only [map_add, LinearMap.add_apply, Lp.toTemperedDistribution_add, toDistr_add] using
        (hC x₁ y).choose_spec.1.add (hC x₂ y).choose_spec.1)
    (fun c x y ↦ ext <| (hC (c • x) y).choose_spec.1.unique <| by
      simpa only [map_smul, LinearMap.smul_apply, Lp.toTemperedDistribution_smul,
        toDistr_smul] using (hC x y).choose_spec.1.const_smul c)
    (fun x y₁ y₂ ↦ ext <| (hC x (y₁ + y₂)).choose_spec.1.unique <| by
      simpa only [map_add, Lp.toTemperedDistribution_add, toDistr_add] using
        (hC x y₁).choose_spec.1.add (hC x y₂).choose_spec.1)
    (fun c x y ↦ ext <| (hC x (c • y)).choose_spec.1.unique <| by
      simpa only [map_smul, Lp.toTemperedDistribution_smul, toDistr_smul] using
        (hC x y).choose_spec.1.const_smul c)).mkContinuous₂ C
    fun x y ↦ (hC x y).choose_spec.2

/-- The bilinear map built by `mkContinuousOfHasSum₂` has underlying tempered distribution equal to
the sum of the series `∑' j, (term j x y : 𝓢'(E, F))`. -/
theorem hasSum_mkContinuousOfHasSum₂ (x : X) (y : Y) :
    HasSum (fun j ↦ (term j x y : 𝓢'(E, F)))
      (mkContinuousOfHasSum₂ term hC x y).toDistr :=
  (hC x y).choose_spec.1

/-- Pointwise norm bound for `mkContinuousOfHasSum₂`. -/
theorem norm_mkContinuousOfHasSum₂_apply_le (x : X) (y : Y) :
    ‖mkContinuousOfHasSum₂ term hC x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  (hC x y).choose_spec.2

/-- Operator-norm bound for `mkContinuousOfHasSum₂`. -/
theorem norm_mkContinuousOfHasSum₂_le (hC0 : 0 ≤ C) :
    ‖mkContinuousOfHasSum₂ term hC‖ ≤ C :=
  LinearMap.mkContinuous₂_norm_le _ hC0 _

end BilinearSeries

section L2

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- **The blocks of an `L²` function.** If `u ∈ B^s_{2,q}` is an `L²` function `u₀`, its block
`Δⱼ u` is the `L²` Fourier multiplier with any symbol `m` almost everywhere equal to `ψⱼ`, applied
to `u₀`. -/
theorem block_eq_fourierMultiplierCLM {u : BesovSpace G φ s 2 q}
    {u₀ : Lp G 2 (volume : Measure E)} (hu : u.toDistr = u₀) {j : ℕ}
    {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    u.block j = Lp.fourierMultiplierCLM G m u₀ := by
  have hmem : MemLp (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) ∞ (volume : Measure E) :=
    (Lp.memLp m).ae_eq hm
  rw [show m = hmem.toLp _ from Lp.ext (hm.trans hmem.coeFn_toLp.symm)]
  refine Lp.toTemperedDistribution_injective ?_
  simp only [coe_block, hu, littlewoodPaleyBlock_apply]
  exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq u₀
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hmem

end L2

end BesovSpace

end TauCeti
