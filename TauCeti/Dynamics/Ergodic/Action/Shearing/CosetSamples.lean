/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Defs.Sequences
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.LinearAlgebra.Dual.Interpolation

/-!
# Finite samples for translates of polynomial coordinates

In the shearing argument, a dilation acts by conjugation. A right translation
then moves the resulting point to a nearby coset. Both operations preserve
the degree bound in matrix coordinates.

* `ContinuousOn.exists_cosetSamples` gives one finite set of samples for all
  two-sided translates on a given set. The weights are continuous.
* `TauCeti.Shearing.CosetSamples.exists_strictMono_tendsto_ne` gives a limit
  along a subsequence, also when the argument varies. If the translates leave
  a fixed neighborhood somewhere on a compact set, the limit differs from the
  center of that neighborhood at a sample point.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemma 6.1,
  pp. 362–363, and Lemma 6.8, pp. 369–370. The rescaling argument motivates the
  use of a finite set of samples to detect a change in coset coordinates.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti.Shearing

variable {G J 𝕜 : Type*} [TopologicalSpace G] [TopologicalSpace 𝕜]

/-- Interpolation data on `P` for all two-sided translates of `q`. In the application
`P` is a subgroup and `q` is constant on each left coset of `P`. -/
structure CosetSamples [Mul G] [Semiring 𝕜] (P : Set G) (q : G → J → 𝕜) (k : ℕ) where
  /-- The sample points. -/
  x : Fin k → P
  /-- The weights for interpolation at any point of `P`. -/
  b : Fin k → P → 𝕜
  /-- Each weight is continuous on the sample domain. -/
  continuous : ∀ i, Continuous (b i)
  /-- At a sample point, only the weight of that point contributes. -/
  b_apply : ∀ i j, b j (x i) = if i = j then 1 else 0
  /-- The weights reproduce constant functions. -/
  total : ∀ z, ∑ i, b i z = 1
  /-- Both translations can vary independently of the sample points and weights. -/
  recover : ∀ a c : G, ∀ z : P, q (a * z.val * c) =
    ∑ i, b i z • q (a * (x i).val * c)

attribute [simp] CosetSamples.b_apply CosetSamples.total

/-- If the matrix coordinates are continuous on `P`, a uniform degree bound gives
finite interpolation on `P`. The samples can include a prescribed point `y`. -/
theorem _root_.ContinuousOn.exists_cosetSamples [MulOne G] [Field 𝕜] [IsTopologicalRing 𝕜]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι 𝕜}
    {P : Set G} (hρ : ContinuousOn (matrixCoordinates ρ) P) {q : G → J → 𝕜} {d : ℕ}
    (hq : ∀ j, (fun g ↦ q g j) ∈ polynomialsDegLEVia (matrixCoordinates ρ) d)
    (y : P) :
    ∃ k, ∃ A : CosetSamples P q k, y ∈ range A.x := by
  let c := fun z : P ↦ matrixCoordinates ρ z.val
  let V := polynomialsDegLEVia c d
  have h1 : (fun _ ↦ (1 : 𝕜)) ∈ V := const_mem_polynomialsDegLEVia 1
  obtain ⟨k, x, b, hx, hb, hr⟩ := V.exists_interpolation_at (y := y) ⟨⟨_, h1⟩, one_ne_zero⟩
  refine ⟨k, ⟨x, fun i ↦ (b i).val, ?_, hb, ?_, ?_⟩, hx⟩
  · intro i
    obtain ⟨f, -, hf⟩ := mem_polynomialsDegLEVia_iff.mp (b i).property
    rw [← funext hf]
    exact f.continuous_eval.comp hρ.domRestrict
  · intro z
    simpa only [mul_one] using (hr ⟨_, h1⟩ z).symm
  · intro a b' z
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hv : (fun u : P ↦ q (a * u.val * b') i) ∈ V := by
      simpa only [mul_one, Function.comp_def] using
        comp_mem_polynomialsDegLEVia (translate_mem_polynomialsDegLEVia (hq i) a b')
          (Subtype.val : P → G) (fun j ↦ coord_mem_polynomialsDegLEVia (c := c) j)
    exact hr ⟨_, hv⟩ z

/-- Suppose infinitely many translates have sample vectors in a sequentially compact set
`K` and leave a neighborhood `V` of `y` somewhere on a compact set `B`. Along a subsequence
the translates converge even for varying arguments. The limit differs from `y` at a sample. -/
theorem CosetSamples.exists_strictMono_tendsto_ne [Mul G] [Semiring 𝕜]
    [IsTopologicalSemiring 𝕜] {P : Set G} {q : G → J → 𝕜} {k : ℕ} (A : CosetSamples P q k)
    {F : ℕ → P → J → 𝕜} {K : Set (Fin k → J → 𝕜)} (hK : IsSeqCompact K)
    {B : Set P} (hB : IsCompact B) {y : J → 𝕜} {V : Set (J → 𝕜)} (hV : V ∈ 𝓝 y)
    (he : ∃ᶠ i in atTop, (∃ a c : G, ∀ z : P, F i z = q (a * z.val * c)) ∧
      (fun r ↦ F i (A.x r)) ∈ K ∧ ∃ z ∈ B, F i z ∉ V) :
    ∃ (φ : ℕ → ℕ) (L : P → J → 𝕜), StrictMono φ ∧ (∃ r, L (A.x r) ≠ y) ∧
      ∀ z, Tendsto (fun p : ℕ × P ↦ F (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (L z)) := by
  obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop he
  let Y (i : ℕ) (r : Fin k) := F (ψ i) (A.x r)
  obtain ⟨v, -, φ, hφ, hv⟩ := hK (x := Y) fun i ↦ (h i).2.1
  let L (z : P) := ∑ r, A.b r z • v r
  have ht (z : P) : Tendsto (fun p : ℕ × P ↦ F (ψ (φ p.1)) p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (L z)) := by
    have heq (i : ℕ) (x : P) : F (ψ i) x = ∑ r, A.b r x • Y i r := by
      obtain ⟨a, c, hac⟩ := (h i).1
      simpa only [Y, hac] using A.recover a c x
    simp_rw [heq]
    exact tendsto_finsetSum _ fun r _ ↦
      ((A.continuous r).continuousAt.tendsto.comp tendsto_snd).smul
        ((tendsto_pi_nhds.mp hv r).comp tendsto_fst)
  refine ⟨ψ ∘ φ, L, hψ.comp hφ, ?_, ht⟩
  by_contra! heq
  have hval (r : Fin k) : v r = y := by
    simpa [L, ite_smul] using heq r
  have hl (z) : L z = y := by simp [L, hval, ← Finset.sum_smul]
  have hnear : ∀ᶠ p : ℕ × P in atTop ×ˢ 𝓝ˢ B, F (ψ (φ p.1)) p.2 ∈ V := by
    apply hB.mem_prod_nhdsSet_of_forall
    intro z _
    exact (ht z) (by rwa [hl])
  obtain ⟨i, hi⟩ := hnear.curry.exists
  obtain ⟨z, hz, hout⟩ := (h (φ i)).2.2
  exact hout (hi.self_of_nhdsSet z hz)

end TauCeti.Shearing
