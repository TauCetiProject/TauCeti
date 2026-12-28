/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.ChainDatum
public import TauCeti.NumberTheory.ThetaLift.Seesaw.CutSum

/-!
# The cut sum of evaluated data

In the unfolding of a chain of `2p` theta lifts, each outer variable ranges over a finite cut
`T j`, and at each tuple `c` of cut classes the `p` double lifts produce evaluated data
`eval i c ∈ 𝒮(Hom(X_{2i}, X_{2i+1})) ⊗ 𝒮(Hom(X_{2i+1}, X_{2i+2}))`. Their pure tensor
`⨂_{i : Fin p} eval i c` lies in `W.ChainTensor s p` (`TauCeti.WeilData.evaluatedTensor`), and the
weighted sum of these tensors over the product of the cuts (`TauCeti.ThetaLift.stageCutSum`) is
the **cut sum of evaluated data** `φ_ϑ` (`TauCeti.WeilData.seesawDatum`).

This file develops the three properties of `seesawDatum` used to produce a chain datum from the
unfolding:
* **Joint invariance** (`TauCeti.WeilData.isInvariant_seesawDatum`): if the levels `K_j` act on
  the cuts through the covering subgroups `S_j`, preserving each `T_j`, and the double-lift Weil
  operators intertwine this action with `eval i`, then `seesawDatum` is jointly invariant in the
  sense of `TauCeti.WeilData.ChainTensor.IsInvariant`.
* **Pairing identification** (`TauCeti.WeilData.eq_smul_map_seesawDatum_of_inner_eq`): if
  `⟪x, y⟫_ℂ` equals `c₀` times the cut sum of `c ↦ ⟪x, L (evaluatedTensor c)⟫_ℂ` for every test
  vector `x` in an inner product space, then `y = c₀ • L (seesawDatum)`.
* **Bounded combinations** (`TauCeti.WeilData.isBoundedCombination_seesawDatum`,
  `TauCeti.WeilData.isBoundedCombination_seesawDatum_gluedVacuum`): when the cut multiplicities
  divide powers of `q`, if every pure tensor `evaluatedTensor c` on the cuts is a bounded
  combination of an arbitrary family `v` with denominator `d` and bound `B'`, then `seesawDatum`
  is a bounded combination of `v` with denominator `d` and bound
  `(∏ i, ((T i).card : ℝ)) * max B' 0` (`isBoundedCombination_seesawDatum`, via
  `TauCeti.ThetaLift.isBoundedCombination_stageCutSum`). Combining this with
  `TauCeti.WeilData.isBoundedCombination_tprod_gluedVacuum`, when each double lift `eval i c` is a
  bounded combination of scaled glued double-lift vacua with denominator `d i` and bound `B i`,
  `seesawDatum` is a bounded combination of scaled `W.gluedVacuum` with denominator `∏ i, d i` and
  bound `(∏ i, ((T i).card : ℝ)) * max (∏ i, B i) 0`
  (`isBoundedCombination_seesawDatum_gluedVacuum`).

## Main definitions

* `TauCeti.WeilData.evaluatedTensor`: the pure tensor `⨂_{i : Fin p} eval i c` in
  `W.ChainTensor s p`.
* `TauCeti.WeilData.seesawDatum`: the cut sum `stageCutSum S A T (evaluatedTensor eval)`.

## Main results

* `TauCeti.WeilData.isInvariant_seesawDatum`: joint invariance of `seesawDatum`.
* `TauCeti.WeilData.eq_smul_map_seesawDatum_of_inner_eq`: equality of pairings `⟪x, y⟫_ℂ` against
  every test vector `x` with `c₀` times the cut sum of `c ↦ ⟪x, L (evaluatedTensor c)⟫_ℂ`
  identifies `y` with `c₀ • L (seesawDatum)`.
* `TauCeti.WeilData.isBoundedCombination_seesawDatum`: transferring a bounded-combination
  representation from every `evaluatedTensor c` on the cuts to `seesawDatum`.
* `TauCeti.WeilData.isBoundedCombination_seesawDatum_gluedVacuum`: `seesawDatum` as a bounded
  combination of scaled glued vacua from factor-wise expansions of `eval i c`.

## Provenance

Adapted from `New.Data.evaluatedTensor`, `New.Data.seesawDatum`,
`New.Data.isInvariant_seesawDatum`, `New.Data.exists_lowerChainUpTo_poincareAt_eq` and
`New.Data.exists_isAdmissibleCombination_seesawDatum` in
`src/New/UpperBound/Seesaw/SeesawIdentity.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
spaces, cuts, levels, and evaluated data are fixed by admissible data; here they are parameters,
and admissibility is phrased through `TauCeti.IsBoundedCombination` and `TauCeti.integralAway`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
open NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.WeilData

section SeesawDatum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {X : ℕ → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

/-- The pure tensor `⨂_{i : Fin p} eval i c` in `W.ChainTensor s p` formed from the evaluated
data of the `p` double lifts at an outer-variable tuple `c`. -/
def evaluatedTensor (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) {α : Type*}
    (eval : ∀ i : Fin p, α →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))
    (c : α) : W.ChainTensor s p :=
  PiTensorProduct.tprod ℂ fun i : Fin p ↦ eval i c

/-- Unfolding `evaluatedTensor`. -/
theorem evaluatedTensor_def (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ) {α : Type*}
    (eval : ∀ i : Fin p, α →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))
    (c : α) :
    W.evaluatedTensor s p eval c = PiTensorProduct.tprod ℂ fun i : Fin p ↦ eval i c :=
  (rfl)

/-- The **cut sum of evaluated data** `φ_ϑ = Σ_T (c ↦ ⨂_{i : Fin p} eval i c)`: the weighted cut
sum (`TauCeti.ThetaLift.stageCutSum`) of the pure tensors `W.evaluatedTensor s p eval c` over the
product of the cuts `T`. -/
def seesawDatum (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1))) :
    W.ChainTensor s p :=
  ThetaLift.stageCutSum S A T (W.evaluatedTensor s p eval)

/-- Unfolding `seesawDatum`. -/
theorem seesawDatum_def (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1))) :
    W.seesawDatum s p S A T eval = ThetaLift.stageCutSum S A T (W.evaluatedTensor s p eval) :=
  (rfl)

/-- Expanding `seesawDatum` as a weighted sum over `Fintype.piFinset T`. -/
theorem seesawDatum_eq_sum (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1))) :
    W.seesawDatum s p S A T eval =
      ∑ c ∈ Fintype.piFinset T,
        ThetaLift.stageCutCoeff S A T c • W.evaluatedTensor s p eval c :=
  ThetaLift.stageCutSum_apply S A T (W.evaluatedTensor s p eval)

/-- A linear map commutes with `seesawDatum`. -/
theorem map_seesawDatum (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))
    {V : Type*} [AddCommMonoid V] [Module ℂ V] (L : W.ChainTensor s p →ₗ[ℂ] V) :
    L (W.seesawDatum s p S A T eval) =
      ThetaLift.stageCutSum S A T (L ∘ W.evaluatedTensor s p eval) :=
  (ThetaLift.stageCutSum_comp_linearMap S A T L (W.evaluatedTensor s p eval)).symm

/-- **Pairing identity for the cut sum of evaluated data.** If `L : W.ChainTensor s p →ₗ[ℂ] H` is
a linear map into an inner product space and for every `x : H` the inner product `⟪x, y⟫_ℂ` equals
`c₀` times the cut sum of `c ↦ ⟪x, L (evaluatedTensor c)⟫_ℂ`, then
`y = c₀ • L (W.seesawDatum s p S A T eval)`. -/
theorem eq_smul_map_seesawDatum_of_inner_eq (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : W.ChainTensor s p →ₗ[ℂ] H) {c₀ : ℂ} {y : H}
    (h : ∀ x : H, inner ℂ x y =
      c₀ * ThetaLift.stageCutSum S A T fun c ↦ inner ℂ x (L (W.evaluatedTensor s p eval c))) :
    y = c₀ • L (W.seesawDatum s p S A T eval) := by
  rw [map_seesawDatum]
  exact ThetaLift.eq_smul_of_inner_eq_stageCutSum S A T (L ∘ W.evaluatedTensor s p eval) h

/-- **Bounded combination for `seesawDatum`.** If every cover multiplicity on the cuts divides a
power of `q` and each `W.evaluatedTensor s p eval c` (`c ∈ Fintype.piFinset T`) is a bounded
combination of `v` over `A'` with denominator `d` into `integralAway q` and bound `B'`, then
`W.seesawDatum s p S A T eval` is a bounded combination of `v` over `A'` with denominator `d` and
bound `(∏ i, ((T i).card : ℝ)) * max B' 0`. -/
theorem isBoundedCombination_seesawDatum (s : ∀ j, X (j + 1) × X j → ℤˣ) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))
    {κ α : Type*} (τ : κ → ℂ ≃+* ℂ) {q : ℕ}
    {v : α → W.ChainTensor s p} {A' : Set α} {d : ℂ} {B' : ℝ}
    (hT : ∀ i t, t ∈ T i → ∃ n : ℕ,
      (S i).coverMultiplicity (A i) (T i : Set (Y i)) t ∣ q ^ n)
    (heval : ∀ c ∈ Fintype.piFinset T,
      IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ) v A' d B'
        (W.evaluatedTensor s p eval c)) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ) v A' d
      ((∏ i, ((T i).card : ℝ)) * max B' 0) (W.seesawDatum s p S A T eval) := by
  simpa only [seesawDatum_def, one_mul] using
    (ThetaLift.isBoundedCombination_stageCutSum S A T τ hT
      (W.evaluatedTensor s p eval)).subst heval (integralAway q).one_mem le_rfl

/-- **Glued-vacuum expansion of `seesawDatum`.** Combining
`isBoundedCombination_tprod_gluedVacuum` with `isBoundedCombination_seesawDatum`: if every cover
multiplicity on the cuts divides a power of `q` and, for every `c ∈ Fintype.piFinset T`, each
double lift `eval i c` is a bounded combination of scaled glued double-lift vacua with scalar
`C i`, denominator `d i` and bound `B i`, then `W.seesawDatum s p S A T eval` is a bounded
combination of `(∏ i, C i) • W.gluedVacuum P N c_vac s last p x` over
`ChainTranslation.ofPairs '' Set.univ.pi A_pair`, with denominator `∏ i, d i` into
`integralAway q` and bound `(∏ i, ((T i).card : ℝ)) * max (∏ i, B i) 0`. -/
theorem isBoundedCombination_seesawDatum_gluedVacuum
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) [NeZero N]
    (c_vac : ℂ) (s : ∀ j, X (j + 1) × X j → ℤˣ) (last : ∀ i, X (2 * i)) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (s (2 * i)) ⊗[ℂ] W.spaceOfData (s (2 * i + 1)))
    {κ : Type*} (τ : κ → ℂ ≃+* ℂ) {q : ℕ}
    (C d : Fin p → ℂ) (B : Fin p → ℝ)
    (A_pair : ∀ i : Fin p,
      Set ((X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
        (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E])))
    (hT : ∀ i t, t ∈ T i → ∃ n : ℕ,
      (S i).coverMultiplicity (A i) (T i : Set (Y i)) t ∣ q ^ n)
    (heval : ∀ c ∈ Fintype.piFinset T, ∀ i : Fin p,
      IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ)
        (fun z : (X (2 * (i : ℕ) + 1) × X (2 * (i : ℕ)) → 𝔸ᶠ[E]) ×
            (X (2 * (i : ℕ) + 2) × X (2 * (i : ℕ) + 1) → 𝔸ᶠ[E]) ↦
          C i • W.doubleLiftGluing P N (s (2 * i)) (s (2 * i + 1)) (last i) (last ((i : ℕ) + 1))
            (W.finHeisenbergOp (s (2 * i)) z.1 (W.integralVacuum c_vac (s (2 * i))) ⊗ₜ[ℂ]
              W.finHeisenbergOp (s (2 * i + 1)) z.2 (W.integralVacuum c_vac (s (2 * i + 1)))))
        (A_pair i) (d i) (B i) (eval i c)) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ)
      (fun x : ChainTranslation E X ↦
        (∏ i : Fin p, C i) • W.gluedVacuum P N c_vac s last p x)
      (ChainTranslation.ofPairs '' Set.univ.pi A_pair) (∏ i, d i)
      ((∏ i, ((T i).card : ℝ)) * max (∏ i, B i) 0)
      (W.seesawDatum s p S A T eval) :=
  W.isBoundedCombination_seesawDatum s p S A T eval τ hT fun c hc ↦ by
    rw [evaluatedTensor_def]
    exact W.isBoundedCombination_tprod_gluedVacuum P N c_vac s last p
      (integralAway q) τ (fun i ↦ eval i c) C d B A_pair (heval c hc)

end SeesawDatum

section Invariant

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {X : ℕ → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

/-- **Joint invariance of the cut sum of evaluated data.** Suppose every tuple `g` in the levels
`K` with `g (2 * p) = 1` acts on the cut tuples via some `h` in the covering subgroups `S`,
preserving each cut `T j`, so that on `Fintype.piFinset T` the double-lift Weil operator
`ω_{2i}(g_{2i}, g_{2i+1}) ⊗ ω_{2i+1}(g_{2i+1}, g_{2i+2})` carries `eval i c` to `eval i (h • c)`.
Then `W.seesawDatum (chainSigns σ) p S A T eval` is jointly invariant for `K`. -/
theorem isInvariant_seesawDatum (σ : ∀ j, X j → ℤˣ)
    (a b : ℕ → normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    (K : ∀ j, Subgroup (finiteAdelicUnitaryGroup E (X j))) (p : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (Y i)]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (Y i))
    (eval : ∀ i : Fin p, (∀ j, Y j) →
      W.spaceOfData (chainSigns σ (2 * i)) ⊗[ℂ] W.spaceOfData (chainSigns σ (2 * i + 1)))
    (hact : ∀ g : ∀ j, finiteAdelicUnitaryGroup E (X j),
      (∀ j, g j ∈ K j) → g (2 * p) = 1 →
      ∃ h : ∀ j, G j, (∀ j, h j ∈ S j) ∧ (∀ j y, y ∈ T j → h j • y ∈ T j) ∧
        ∀ c ∈ Fintype.piFinset T, ∀ i : Fin p,
          TensorProduct.map (W.chainWeilOp σ a b h₄ h₇ g (2 * i))
              (W.chainWeilOp σ a b h₄ h₇ g (2 * i + 1)) (eval i c) =
            eval i fun j ↦ h j • c j) :
    ChainTensor.IsInvariant W σ a b h₄ h₇ K p
      (W.seesawDatum (chainSigns σ) p S A T eval) := by
  rw [ChainTensor.isInvariant_iff]
  intro g hg hg_top
  obtain ⟨h, hS, hT, heval⟩ := hact g hg hg_top
  rw [map_seesawDatum, seesawDatum_def,
    ← ThetaLift.stageCutSum_comp_smul S A T (W.evaluatedTensor (chainSigns σ) p eval) h hS hT]
  simp only [ThetaLift.stageCutSum_apply]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Function.comp_apply, evaluatedTensor_def, evaluatedTensor_def, chainTensorWeilOp_tprod]
  congr 2
  ext i
  exact heval c hc i

end Invariant

end TauCeti.WeilData
