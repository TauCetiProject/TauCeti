/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Index

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Probability.RandomSums.Deletion
import TauCeti.Probability.RandomSums.Realization

/-!
# The block minimum constant

For a coefficient law `ν`, a moment `p` and a number of blocks `n`,
`TypeCotype.blockMinimum E ν p n` is the block minimum constant `γ(n)`: the supremum, over
families of `n` finite tuples (blocks) of vectors of `E` of a common length, of the ratio of the
smallest random norm of a block to the random norm of their concatenation. Zero padding makes
a common length no restriction, and the finite test `TypeCotype.div_le_blockMinimum` accepts
blocks indexed by any finite type. With no blocks `γ(0) = ∞`, and `γ(1) ≤ 1` for every law,
with equality on a nonzero space when the law has finite nonzero `p`-th moment.

For a sign-symmetric probability law over `ℝ` or `ℂ` with finite `p`-th moment and `1 ≤ p`,
`γ(n)` is the least admissible multiplier in the block test for every `n ≥ 1`
(`TypeCotype.blockMinimum_le_iff`), and `γ(n) ≤ 1`. In this setting `γ` is antitone and
submultiplicative, `γ(m * n) ≤ γ(m) γ(n)`. Applied to singleton blocks, `γ(n)` bounds the
`n`-th largest norm of a coordinate of a tuple: the smallest norm among `n` distinct coordinates,
times the scalar moment, is at most `γ(n)` times the random norm of the tuple.

Decay of `γ` along the powers of a fixed length therefore controls the decreasing rearrangement
of the norms of the coordinates. This is how a type estimate yields an explicit finite cotype
exponent in the theorem of König and Tzafriri.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, 7.1.14–7.1.15, pp. 64–66.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti.TypeCotype

section Basic

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The block minimum constant `γ(n)`: the best constant bounding the smallest random norm among
`n` blocks of a common length by the random norm of their concatenation, with coefficient law
`ν` and moment `p`. -/
def blockMinimum (ν : Measure 𝕜) (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (L : ℕ) (x : Fin n → Fin L → E),
    (⨅ k, lawNorm ν p (x k)) / lawNorm ν p (Function.uncurry x)

variable {E} {ν : Measure 𝕜} {p C : ℝ≥0∞} {m n : ℕ}

/-- The ratio formula for the block minimum constant. -/
theorem blockMinimum_def : blockMinimum E ν p n =
    ⨆ (L : ℕ) (x : Fin n → Fin L → E),
      (⨅ k, lawNorm ν p (x k)) / lawNorm ν p (Function.uncurry x) := (rfl)

/-- The block minimum constant is at most `C` when every family of `n` blocks passes the
test with multiplier `C`. -/
theorem blockMinimum_le_of_forall
    (h : ∀ (L : ℕ) (x : Fin n → Fin L → E),
      ⨅ k, lawNorm ν p (x k) ≤ C * lawNorm ν p (Function.uncurry x)) :
    blockMinimum E ν p n ≤ C :=
  iSup₂_le fun L x ↦ ENNReal.div_le_of_le_mul (h L x)

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- Every family of `n` blocks indexed by a finite type gives a lower bound for the block
minimum constant. -/
theorem div_le_blockMinimum {ι : Type*} [Fintype ι] (x : Fin n → ι → E) :
    (⨅ k, lawNorm ν p (x k)) / lawNorm ν p (Function.uncurry x) ≤ blockMinimum E ν p n := by
  let e := Fintype.equivFin ι
  have h : Function.uncurry (fun k ↦ x k ∘ e.symm) =
      Function.uncurry x ∘ (Equiv.prodCongr (Equiv.refl (Fin n)) e.symm) := by
    funext ⟨k, i⟩
    simp
  calc
    _ = (⨅ k, lawNorm ν p (x k ∘ e.symm)) /
        lawNorm ν p (Function.uncurry fun k ↦ x k ∘ e.symm) := by
      simp only [h, lawNorm_comp_equiv]
    _ ≤ blockMinimum E ν p n :=
      le_iSup₂ (f := fun (L : ℕ) (y : Fin n → Fin L → E) ↦
        (⨅ k, lawNorm ν p (y k)) / lawNorm ν p (Function.uncurry y)) _ _

/-- There is no admissible multiplier for zero blocks: the minimum over no blocks is infinite,
while the empty concatenation has random norm zero. -/
@[simp]
theorem blockMinimum_zero : blockMinimum E ν p 0 = ∞ := by
  refine eq_top_iff.2 (le_trans ?_ (div_le_blockMinimum (Fin.elim0 : Fin 0 → Fin 0 → E)))
  simp

/-- With a single block, the block minimum constant is at most one, for every law. -/
theorem blockMinimum_one_le : blockMinimum E ν p 1 ≤ 1 := by
  refine blockMinimum_le_of_forall fun L x ↦ ?_
  have h : Function.uncurry x ∘ (Equiv.uniqueProd (Fin L) (Fin 1)).symm = x 0 := by
    funext i
    simp [Equiv.uniqueProd]
  rw [one_mul, ← lawNorm_comp_equiv (Equiv.uniqueProd (Fin L) (Fin 1)).symm, h]
  exact iInf_le _ 0

/-- On a nonzero space, a law with finite nonzero `p`-th moment has block minimum constant one
for a single block. -/
theorem blockMinimum_one [Nontrivial E] (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞) :
    blockMinimum E ν p 1 = 1 := by
  refine le_antisymm blockMinimum_one_le ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have ha0 : eLpNorm id p ν * ‖v‖ₑ ≠ 0 := mul_ne_zero h0 (eNorm_ne_zero.2 hv)
  have hatop : eLpNorm id p ν * ‖v‖ₑ ≠ ∞ := ENNReal.mul_ne_top htop eNorm_ne_top
  calc
    (1 : ℝ≥0∞) = (⨅ k, lawNorm ν p ((fun _ _ ↦ v : Fin 1 → Fin 1 → E) k)) /
        lawNorm ν p (Function.uncurry (fun _ _ ↦ v : Fin 1 → Fin 1 → E)) := by
      simp only [lawNorm_of_subsingleton ((0, 0) : Fin 1 × Fin 1),
        lawNorm_of_subsingleton (0 : Fin 1), Function.uncurry_apply_pair, ciInf_const,
        ENNReal.div_self ha0 hatop]
    _ ≤ blockMinimum E ν p 1 := div_le_blockMinimum _

end Basic

section Symmetric

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant] {p : ℝ≥0∞} {m n : ℕ}

/-- A subtuple along an injection has at most the random norm of the whole tuple. This is the
deletion estimate `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_of_subset` for the
independent terms `z j • x j` of the product model. -/
private theorem lawNorm_comp_embedding_le (hp : 1 ≤ p) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (x : κ → E) : lawNorm ν p (x ∘ e) ≤ lawNorm ν p x := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set μ := Measure.pi fun _ : κ ↦ ν
  have hcoord : iIndepFun (fun j (z : κ → 𝕜) ↦ z j) μ :=
    iIndepFun_pi (X := fun _ : κ ↦ id) fun _ ↦ aemeasurable_id
  have hlaw (j : κ) : HasLaw (fun z : κ → 𝕜 ↦ z j) ν μ :=
    (measurePreserving_eval (fun _ : κ ↦ ν) j).hasLaw
  -- Both random norms are moments of independent sums on the product model.
  have hsub : lawNorm ν p (x ∘ e) =
      eLpNorm (fun z ↦ ∑ j ∈ Finset.univ.map e, z j • x j) p μ := by
    rw [← (hcoord.precomp e.injective).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ hlaw (e i))]
    simp
  have hall : lawNorm ν p x = eLpNorm (fun z ↦ ∑ j ∈ Finset.univ, z j • x j) p μ :=
    (hcoord.eLpNorm_sum_smul_eq_lawNorm hlaw p x).symm
  rw [hsub, hall]
  -- Each term has the law of `c • x j` for `c` of law `ν`, which is invariant under negation.
  have hneg (j : κ) : (μ.map fun z ↦ z j • x j).IsNegInvariant := by
    have hmap : μ.map (fun z ↦ z j • x j) = ν.map (· • x j) := by
      rw [← (hlaw j).map_eq, Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
    refine ⟨?_⟩
    rw [hmap, Measure.neg_def, Measure.map_map (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← Measure.map_neg_eq_self ν]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext c
    simp
  exact (hcoord.comp (fun j c ↦ c • x j) fun j ↦ by fun_prop).precomp Subtype.val_injective
    |>.eLpNorm_finsetSum_le_of_subset
      (fun j _ ↦ ((measurable_pi_apply j).stronglyMeasurable.smul_const (x j)).aestronglyMeasurable)
      (fun j _ _ ↦ hneg j)
      (Finset.subset_univ _) hp

/-- Each block of a doubly indexed tuple has at most the random norm of the concatenation. -/
private theorem lawNorm_le_lawNorm_uncurry (hp : 1 ≤ p) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → ι → E) (k : κ) : lawNorm ν p (x k) ≤ lawNorm ν p (Function.uncurry x) :=
  lawNorm_comp_embedding_le hp (Function.Embedding.sectR k ι) (Function.uncurry x)

/-- For a sign-symmetric law and `1 ≤ p`, the block minimum constant of a positive number of
blocks is at most one. -/
theorem blockMinimum_le_one (hp : 1 ≤ p) (hn : n ≠ 0) : blockMinimum E ν p n ≤ 1 := by
  refine blockMinimum_le_of_forall fun L x ↦ ?_
  rw [one_mul]
  exact (iInf_le _ ⟨0, Nat.pos_of_ne_zero hn⟩).trans (lawNorm_le_lawNorm_uncurry hp x _)

/-- For a sign-symmetric law with finite `p`-th moment and `1 ≤ p`, the block minimum constant
is an admissible multiplier for every positive number of blocks of any common finite index
type. -/
theorem iInf_lawNorm_le_blockMinimum_mul (hp : 1 ≤ p) (hν : MemLp id p ν) (hn : n ≠ 0)
    {ι : Type*} [Fintype ι] (x : Fin n → ι → E) :
    ⨅ k, lawNorm ν p (x k) ≤ blockMinimum E ν p n * lawNorm ν p (Function.uncurry x) := by
  by_cases h0 : lawNorm ν p (Function.uncurry x) = 0
  · exact (iInf_le _ ⟨0, Nat.pos_of_ne_zero hn⟩).trans
      ((lawNorm_le_lawNorm_uncurry hp x _).trans (by simp [h0]))
  · exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl (hν.lawNorm_ne_top _))).1
      (div_le_blockMinimum x)

/-- For a sign-symmetric law with finite `p`-th moment and `1 ≤ p`, the block minimum constant
of a positive number of blocks is exactly the least multiplier in the block test. -/
theorem blockMinimum_le_iff (hp : 1 ≤ p) (hν : MemLp id p ν) (hn : n ≠ 0) {C : ℝ≥0∞} :
    blockMinimum E ν p n ≤ C ↔ ∀ (L : ℕ) (x : Fin n → Fin L → E),
      ⨅ k, lawNorm ν p (x k) ≤ C * lawNorm ν p (Function.uncurry x) :=
  ⟨fun h _ x ↦ (iInf_lawNorm_le_blockMinimum_mul hp hν hn x).trans (by gcongr),
    blockMinimum_le_of_forall⟩

/-- For a sign-symmetric law and `1 ≤ p`, the block minimum constant is antitone in the number
of blocks. No finite moment is needed. -/
theorem blockMinimum_antitone (hp : 1 ≤ p) : Antitone (blockMinimum E ν p) := by
  refine antitone_nat_of_succ_le fun n ↦ iSup₂_le fun L x ↦ ?_
  let e : Fin n × Fin L ↪ Fin (n + 1) × Fin L :=
    Fin.castSuccEmb.prodMap (Function.Embedding.refl (Fin L))
  have he : Function.uncurry x ∘ e = Function.uncurry fun k : Fin n ↦ x k.castSucc := by
    funext ⟨k, i⟩
    simp [e]
  calc
    _ ≤ (⨅ k : Fin n, lawNorm ν p (x k.castSucc)) /
        lawNorm ν p (Function.uncurry fun k : Fin n ↦ x k.castSucc) := by
      refine ENNReal.div_le_div (le_iInf fun k : Fin n ↦ iInf_le _ k.castSucc) ?_
      exact he ▸ lawNorm_comp_embedding_le hp e (Function.uncurry x)
    _ ≤ blockMinimum E ν p n := div_le_blockMinimum _

/-- For a sign-symmetric law with finite `p`-th moment and `1 ≤ p`, the block minimum constant
is submultiplicative in the positive number of blocks. -/
theorem blockMinimum_mul_le (hp : 1 ≤ p) (hν : MemLp id p ν) (hm : m ≠ 0) (hn : n ≠ 0) :
    blockMinimum E ν p (m * n) ≤ blockMinimum E ν p m * blockMinimum E ν p n := by
  refine blockMinimum_le_of_forall fun L x ↦ ?_
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  set y : Fin m → Fin n → Fin L → E := fun i j ↦ x (finProdFinEquiv (i, j))
  have hmin : ⨅ k, lawNorm ν p (x k) = ⨅ i, ⨅ j, lawNorm ν p (y i j) :=
    (finProdFinEquiv.iInf_comp (g := fun k ↦ lawNorm ν p (x k))).symm.trans iInf_prod
  let e : Fin m × (Fin n × Fin L) ≃ Fin (m * n) × Fin L :=
    (Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _))
  have hcat : lawNorm ν p (Function.uncurry fun i ↦ Function.uncurry (y i)) =
      lawNorm ν p (Function.uncurry x) := by
    have h : Function.uncurry x ∘ e = Function.uncurry fun i ↦ Function.uncurry (y i) := by
      funext ⟨i, j, l⟩
      simp [e, y]
    rw [← h, lawNorm_comp_equiv]
  have hγ : blockMinimum E ν p n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (blockMinimum_le_one hp hn)
  calc
    _ = ⨅ i, ⨅ j, lawNorm ν p (y i j) := hmin
    _ ≤ ⨅ i, blockMinimum E ν p n * lawNorm ν p (Function.uncurry (y i)) :=
      iInf_mono fun i ↦ iInf_lawNorm_le_blockMinimum_mul hp hν hn (y i)
    _ = blockMinimum E ν p n * ⨅ i, lawNorm ν p (Function.uncurry (y i)) :=
      (ENNReal.mul_iInf fun h ↦ (hγ h).elim).symm
    _ ≤ blockMinimum E ν p n *
        (blockMinimum E ν p m * lawNorm ν p (Function.uncurry fun i ↦ Function.uncurry (y i))) :=
      by gcongr; exact iInf_lawNorm_le_blockMinimum_mul hp hν hm _
    _ = _ := by rw [hcat, mul_left_comm, mul_assoc]

/-- For a sign-symmetric law with finite `p`-th moment and `1 ≤ p`, the smallest norm among
`n` distinct coordinates of a tuple, times the scalar moment, is at most `γ(n)` times the random
norm of the tuple. For a unit law the scalar moment is one, so the `n`-th largest norm of a
coordinate is at most `γ(n)` times the random norm. -/
theorem iInf_enorm_mul_le_blockMinimum_mul (hp : 1 ≤ p) (hν : MemLp id p ν) (hn : n ≠ 0)
    {ι : Type*} [Fintype ι] (x : ι → E) (e : Fin n ↪ ι) :
    (⨅ k, ‖x (e k)‖ₑ) * eLpNorm id p ν ≤ blockMinimum E ν p n * lawNorm ν p x := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  set z : Fin n → Fin 1 → E := fun k _ ↦ x (e k)
  let f : Fin n × Fin 1 ↪ ι := (Equiv.prodUnique (Fin n) (Fin 1)).toEmbedding.trans e
  have hz (k : Fin n) : lawNorm ν p (z k) = ‖x (e k)‖ₑ * eLpNorm id p ν := by
    rw [lawNorm_of_subsingleton 0, mul_comm]
  have hf : x ∘ f = Function.uncurry z := by
    funext ⟨k, _⟩
    simp [f, z]
  calc
    _ = ⨅ k, lawNorm ν p (z k) := by
      simp only [hz]
      exact ENNReal.iInf_mul fun h ↦ (hν.eLpNorm_ne_top h).elim
    _ ≤ blockMinimum E ν p n * lawNorm ν p (Function.uncurry z) :=
      iInf_lawNorm_le_blockMinimum_mul hp hν hn z
    _ ≤ blockMinimum E ν p n * lawNorm ν p x := by
      gcongr
      exact hf ▸ lawNorm_comp_embedding_le hp f x

end Symmetric

end TauCeti.TypeCotype
