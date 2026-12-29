/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Index

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# The block minimum constant

For a coefficient law `ν`, a moment `p` and a number of blocks `n`,
`TypeCotype.blockMinimum E ν p n` is the block minimum constant `γ(n)`: the supremum, over
families of `n` finite tuples (blocks) of vectors of `E` of a common length, of the ratio of the
smallest random norm of a block to the random norm of their concatenation. The finite test
`TypeCotype.div_le_blockMinimum` accepts blocks indexed by any common finite type. For a
probability law, zero padding (`MeasureTheory.Measure.lawNorm_extend_zero`) makes a common length
no restriction: `TypeCotype.div_le_blockMinimum_sigma` accepts blocks of unequal lengths,
concatenated over a sigma type. With no blocks `γ(0) = ∞`, and `γ(1) ≤ 1` for every law, with
equality on a nonzero space when the law has finite nonzero `p`-th moment.

For a sign-symmetric probability law over `ℝ` or `ℂ` and `1 ≤ p`, `γ(n) ≤ 1` for every `n ≥ 1`,
`γ` is antitone, and `γ` is submultiplicative, `γ(m * n) ≤ γ(m) γ(n)` for `m, n ≥ 1`. For
`n ≥ 1`, `γ(n)` is an admissible multiplier for every family of `n` blocks, of equal or unequal
lengths, whose concatenation has finite random norm. If moreover the law has finite `p`-th
moment, `γ(n)` is the least admissible multiplier in the block test for every `n ≥ 1`
(`TypeCotype.blockMinimum_le_iff`). Applied to singleton blocks, `γ(n)` bounds the
`n`-th largest norm of a coordinate of a tuple: for `n ≥ 1`, the smallest norm among `n`
distinct coordinates, times the scalar moment, is at most `γ(n)` times the random norm of the
tuple whenever those coordinates have finite random norm.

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

/-- The block minimum constant `γ(n)`: the supremum, over families of `n` blocks of a common
length, of the ratio of the smallest random norm of a block to the random norm of their
concatenation, with coefficient law `ν` and moment `p`. Under the hypotheses of
`TauCeti.TypeCotype.blockMinimum_le_iff` it is the least admissible multiplier in the block
test. -/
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
    blockMinimum E ν p n ≤ C := by
  rw [blockMinimum_def]
  exact iSup₂_le fun L x ↦ ENNReal.div_le_of_le_mul (h L x)

/-- A strict lower bound for the block minimum constant is witnessed by a family of `n` blocks
of a common length whose ratio exceeds it. -/
theorem lt_blockMinimum_iff : C < blockMinimum E ν p n ↔ ∃ (L : ℕ) (x : Fin n → Fin L → E),
    C < (⨅ k, lawNorm ν p (x k)) / lawNorm ν p (Function.uncurry x) := by
  simp only [blockMinimum_def, lt_iSup_iff]

/-- Every family of `n` blocks of a common length gives a lower bound for the block minimum
constant. -/
private theorem div_le_blockMinimum_of_fin {L : ℕ} (x : Fin n → Fin L → E) :
    (⨅ k, lawNorm ν p (x k)) / lawNorm ν p (Function.uncurry x) ≤ blockMinimum E ν p n := by
  rw [blockMinimum_def]
  exact le_iSup₂_of_le L x le_rfl

/-- There is no admissible multiplier for zero blocks: the minimum over no blocks is infinite,
while the empty concatenation has random norm zero. -/
@[simp]
theorem blockMinimum_zero : blockMinimum E ν p 0 = ∞ := by
  refine eq_top_iff.2 (le_trans ?_ (div_le_blockMinimum_of_fin (L := 0) Fin.elim0))
  simp

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- Every family of `n` blocks indexed by a finite type gives a lower bound for the block
minimum constant. -/
theorem div_le_blockMinimum {ι : Type*} [Fintype ι] (x : Fin n → ι → E) :
    (⨅ k, lawNorm ν p (x k)) / lawNorm ν p (Function.uncurry x) ≤ blockMinimum E ν p n := by
  let e := Fintype.equivFin ι
  have h : lawNorm ν p (Function.uncurry fun k ↦ x k ∘ e.symm) =
      lawNorm ν p (Function.uncurry x) := by
    rw [← lawNorm_comp_equiv ((Equiv.refl (Fin n)).prodCongr e.symm) (Function.uncurry x),
      Equiv.prodCongr_apply, Equiv.coe_refl]
    exact congrArg (lawNorm ν p) (Function.uncurry_bicompl x id e.symm)
  calc
    _ = (⨅ k, lawNorm ν p (x k ∘ e.symm)) /
        lawNorm ν p (Function.uncurry fun k ↦ x k ∘ e.symm) := by
      simp only [h, lawNorm_comp_equiv]
    _ ≤ blockMinimum E ν p n := div_le_blockMinimum_of_fin _

/-- For a probability law, every family of `n` blocks of possibly unequal finite lengths,
concatenated over the sigma type of their indices, gives a lower bound for the block minimum
constant. The blocks are padded with zeros to a common index type. -/
theorem div_le_blockMinimum_sigma [IsProbabilityMeasure ν] {ι : Fin n → Type*}
    [∀ k, Fintype (ι k)] (x : (k : Fin n) → ι k → E) :
    (⨅ k, lawNorm ν p (x k)) / lawNorm ν p (Sigma.uncurry x) ≤ blockMinimum E ν p n := by
  classical
  -- Pad each block with zeros to the whole sigma type.
  let y : Fin n → ((k : Fin n) × ι k) → E := fun k ↦
    Function.extend (Function.Embedding.sigmaMk (β := ι) k) (x k) 0
  let f : ((k : Fin n) × ι k) ↪ Fin n × ((k : Fin n) × ι k) :=
    ⟨fun s ↦ (s.1, s), Function.LeftInverse.injective (g := Prod.snd) fun _ ↦ rfl⟩
  have hy : Function.uncurry y = Function.extend f (Sigma.uncurry x) 0 := by
    funext ⟨j, k, i⟩
    simp only [Function.uncurry_apply_pair, y]
    by_cases hjk : j = k
    · subst hjk
      have hf : ((j, ⟨j, i⟩) : Fin n × (k : Fin n) × ι k) = f ⟨j, i⟩ := by simp [f]
      rw [hf, f.injective.extend_apply, ← Function.Embedding.sigmaMk_apply,
        (Function.Embedding.sigmaMk j).injective.extend_apply, Function.Embedding.sigmaMk_apply]
      -- `Sigma.uncurry x ⟨j, i⟩` is `x j i` by definition.
      rfl
    · rw [Function.extend_apply', Function.extend_apply', Pi.zero_apply, Pi.zero_apply]
      · rintro ⟨s, hs⟩
        simp only [f, Function.Embedding.coeFn_mk, Prod.mk.injEq] at hs
        exact hjk (hs.1.symm.trans (congrArg Sigma.fst hs.2))
      · rintro ⟨i', hi'⟩
        simp only [Function.Embedding.sigmaMk_apply, Sigma.mk.injEq] at hi'
        exact hjk hi'.1
  calc
    _ = (⨅ k, lawNorm ν p (y k)) / lawNorm ν p (Function.uncurry y) := by
      simp only [y, hy, lawNorm_extend_zero]
    _ ≤ blockMinimum E ν p n := div_le_blockMinimum y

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
@[simp]
theorem blockMinimum_one [Nontrivial E] (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞) :
    blockMinimum E ν p 1 = 1 := by
  refine le_antisymm blockMinimum_one_le ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hν : AEStronglyMeasurable id ν := aestronglyMeasurable_id
  have ha0 : eLpNorm id p ν * ‖v‖ₑ ≠ 0 := mul_ne_zero h0 (eNorm_ne_zero.2 hv)
  have hatop : eLpNorm id p ν * ‖v‖ₑ ≠ ∞ := ENNReal.mul_ne_top htop eNorm_ne_top
  calc
    (1 : ℝ≥0∞) = (⨅ k, lawNorm ν p ((fun _ _ ↦ v : Fin 1 → Fin 1 → E) k)) /
        lawNorm ν p (Function.uncurry (fun _ _ ↦ v : Fin 1 → Fin 1 → E)) := by
      simp only [hν.lawNorm_of_subsingleton ((0, 0) : Fin 1 × Fin 1),
        hν.lawNorm_of_subsingleton (0 : Fin 1), Function.uncurry_apply_pair, ciInf_const,
        ENNReal.div_self ha0 hatop]
    _ ≤ blockMinimum E ν p 1 := div_le_blockMinimum _

end Basic

section Symmetric

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant] {p : ℝ≥0∞} {m n : ℕ}

/-- For a sign-symmetric probability law over `ℝ` or `ℂ` and `1 ≤ p`, the block minimum
constant of a positive number of blocks is at most one. -/
theorem blockMinimum_le_one (hp : 1 ≤ p) (hn : n ≠ 0) : blockMinimum E ν p n ≤ 1 := by
  refine blockMinimum_le_of_forall fun L x ↦ ?_
  rw [one_mul]
  exact (iInf_le _ ⟨0, Nat.pos_of_ne_zero hn⟩).trans (lawNorm_le_lawNorm_uncurry hp x _)

/-- For a sign-symmetric probability law over `ℝ` or `ℂ` and `1 ≤ p`, the block minimum
constant is an admissible multiplier for every positive number of blocks of any common finite
index type whose concatenation has finite random norm. A finite `p`-th moment makes every random
norm finite (`MeasureTheory.MemLp.lawNorm_ne_top`). For blocks of unequal lengths see
`TauCeti.TypeCotype.iInf_lawNorm_le_blockMinimum_mul_sigma`. -/
theorem iInf_lawNorm_le_blockMinimum_mul (hp : 1 ≤ p) (hn : n ≠ 0)
    {ι : Type*} [Fintype ι] (x : Fin n → ι → E) (hx : lawNorm ν p (Function.uncurry x) ≠ ∞) :
    ⨅ k, lawNorm ν p (x k) ≤ blockMinimum E ν p n * lawNorm ν p (Function.uncurry x) :=
  (ENNReal.div_le_iff_le_mul
    (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (blockMinimum_le_one hp hn))) (Or.inl hx)).1
    (div_le_blockMinimum x)

/-- For a sign-symmetric probability law over `ℝ` or `ℂ` and `1 ≤ p`, the block minimum
constant is an admissible multiplier for every positive number of blocks of possibly unequal
finite lengths whose concatenation, over the sigma type of their indices, has finite random
norm. -/
theorem iInf_lawNorm_le_blockMinimum_mul_sigma (hp : 1 ≤ p) (hn : n ≠ 0)
    {ι : Fin n → Type*} [∀ k, Fintype (ι k)] (x : (k : Fin n) → ι k → E)
    (hx : lawNorm ν p (Sigma.uncurry x) ≠ ∞) :
    ⨅ k, lawNorm ν p (x k) ≤ blockMinimum E ν p n * lawNorm ν p (Sigma.uncurry x) :=
  (ENNReal.div_le_iff_le_mul
    (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (blockMinimum_le_one hp hn))) (Or.inl hx)).1
    (div_le_blockMinimum_sigma x)

/-- For a sign-symmetric probability law over `ℝ` or `ℂ` with finite `p`-th moment and
`1 ≤ p`, the block minimum constant of a positive number of blocks is exactly the least
multiplier in the block test. Blocks of unequal lengths pass the test with this multiplier by
`TauCeti.TypeCotype.iInf_lawNorm_le_blockMinimum_mul_sigma`. -/
theorem blockMinimum_le_iff (hp : 1 ≤ p) (hν : MemLp id p ν) (hn : n ≠ 0) {C : ℝ≥0∞} :
    blockMinimum E ν p n ≤ C ↔ ∀ (L : ℕ) (x : Fin n → Fin L → E),
      ⨅ k, lawNorm ν p (x k) ≤ C * lawNorm ν p (Function.uncurry x) :=
  ⟨fun h _ x ↦ (iInf_lawNorm_le_blockMinimum_mul hp hn x (hν.lawNorm_ne_top _)).trans
      (by gcongr),
    blockMinimum_le_of_forall⟩

/-- For a sign-symmetric probability law over `ℝ` or `ℂ` and `1 ≤ p`, the block minimum
constant is antitone in the number of blocks. No finite moment is needed. -/
theorem blockMinimum_antitone (hp : 1 ≤ p) : Antitone (blockMinimum E ν p) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [blockMinimum_def (n := n + 1)]
  refine iSup₂_le fun L x ↦ ?_
  let e : Fin n × Fin L ↪ Fin (n + 1) × Fin L :=
    Fin.castSuccEmb.prodMap (Function.Embedding.refl (Fin L))
  have he : Function.uncurry x ∘ e = Function.uncurry fun k : Fin n ↦ x k.castSucc := by
    rw [Function.Embedding.coe_prodMap, Fin.coe_castSuccEmb, Function.Embedding.coe_refl]
    exact (Function.uncurry_bicompl x Fin.castSucc id).symm
  calc
    _ ≤ (⨅ k : Fin n, lawNorm ν p (x k.castSucc)) /
        lawNorm ν p (Function.uncurry fun k : Fin n ↦ x k.castSucc) := by
      refine ENNReal.div_le_div (le_iInf fun k : Fin n ↦ iInf_le _ k.castSucc) ?_
      exact he ▸ lawNorm_comp_embedding_le hp e (Function.uncurry x)
    _ ≤ blockMinimum E ν p n := div_le_blockMinimum _

/-- For a sign-symmetric probability law over `ℝ` or `ℂ` and `1 ≤ p`, the block minimum
constant is submultiplicative in the positive number of blocks. No finite moment is needed. -/
theorem blockMinimum_mul_le (hp : 1 ≤ p) (hm : m ≠ 0) (hn : n ≠ 0) :
    blockMinimum E ν p (m * n) ≤ blockMinimum E ν p m * blockMinimum E ν p n := by
  rw [blockMinimum_def (n := m * n)]
  refine iSup₂_le fun L x ↦ ?_
  -- A concatenation of infinite random norm gives the ratio zero.
  obtain htop | htop := eq_or_ne (lawNorm ν p (Function.uncurry x)) ∞
  · simp [htop]
  refine ENNReal.div_le_of_le_mul ?_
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
  have hy (i : Fin m) : lawNorm ν p (Function.uncurry (y i)) ≠ ∞ :=
    ne_top_of_le_ne_top (hcat ▸ htop)
      (lawNorm_le_lawNorm_uncurry hp (fun i ↦ Function.uncurry (y i)) i)
  have hγ : blockMinimum E ν p n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (blockMinimum_le_one hp hn)
  calc
    _ = ⨅ i, ⨅ j, lawNorm ν p (y i j) := hmin
    _ ≤ ⨅ i, blockMinimum E ν p n * lawNorm ν p (Function.uncurry (y i)) :=
      iInf_mono fun i ↦ iInf_lawNorm_le_blockMinimum_mul hp hn (y i) (hy i)
    _ = blockMinimum E ν p n * ⨅ i, lawNorm ν p (Function.uncurry (y i)) :=
      (ENNReal.mul_iInf fun h ↦ (hγ h).elim).symm
    _ ≤ blockMinimum E ν p n *
        (blockMinimum E ν p m * lawNorm ν p (Function.uncurry fun i ↦ Function.uncurry (y i))) :=
      by gcongr; exact iInf_lawNorm_le_blockMinimum_mul hp hm _ (hcat ▸ htop)
    _ = _ := by rw [hcat, mul_left_comm, mul_assoc]

/-- For a sign-symmetric probability law over `ℝ` or `ℂ` and `1 ≤ p`, the smallest norm among
`n ≥ 1` distinct coordinates of a tuple, times the scalar moment, is at most `γ(n)` times the
random norm of the tuple, provided the selected coordinates have finite random norm (as they do
when the law has finite `p`-th moment). For a unit probability law the scalar moment is one, so
the `n`-th largest norm of a coordinate is at most `γ(n)` times the random norm. -/
theorem iInf_enorm_mul_le_blockMinimum_mul (hp : 1 ≤ p) (hn : n ≠ 0)
    {ι : Type*} [Fintype ι] (x : ι → E) (e : Fin n ↪ ι) (hx : lawNorm ν p (x ∘ e) ≠ ∞) :
    (⨅ k, ‖x (e k)‖ₑ) * eLpNorm id p ν ≤ blockMinimum E ν p n * lawNorm ν p x := by
  set z : Fin n → Fin 1 → E := fun k _ ↦ x (e k)
  let f : Fin n × Fin 1 ↪ ι := (Equiv.prodUnique (Fin n) (Fin 1)).toEmbedding.trans e
  have hz (k : Fin n) : lawNorm ν p (z k) = ‖x (e k)‖ₑ * eLpNorm id p ν := by
    rw [aestronglyMeasurable_id.lawNorm_of_subsingleton 0, mul_comm]
  have hf : x ∘ f = Function.uncurry z := by
    funext ⟨k, _⟩
    simp [f, z]
  have hzx : lawNorm ν p (Function.uncurry z) = lawNorm ν p (x ∘ e) := by
    rw [← hf, Function.Embedding.coe_trans, Equiv.coe_toEmbedding, ← Function.comp_assoc,
      lawNorm_comp_equiv]
  calc
    _ ≤ ⨅ k, lawNorm ν p (z k) := by
      simp only [hz]
      exact le_iInf fun k ↦ mul_le_mul_left (iInf_le _ k) _
    _ ≤ blockMinimum E ν p n * lawNorm ν p (Function.uncurry z) :=
      iInf_lawNorm_le_blockMinimum_mul hp hn z (hzx ▸ hx)
    _ ≤ blockMinimum E ν p n * lawNorm ν p x := by
      gcongr
      exact hf ▸ lawNorm_comp_embedding_le hp f x

end Symmetric

end TauCeti.TypeCotype
