/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Decoupling
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Statistics.Learning.Risk.Basic

/-!
# Testing UMD by decoupling with two binary pasts

At each time an operator can use the past bits of both independent words. Compare the
sums obtained by feeding it the current sign of the first or the second word times a
fixed vector. A single direction of comparison suffices because the operator can also
be tested with the two histories interchanged.

At every exponent, a cube bound with constant `C` gives the same comparison with constant
`C` for operators over any normed field. Conversely, if the operators are linear over ℝ or ℂ
and the input vector has nonzero seminorm, the comparison gives both randomized cube bounds
with constant `C` and hence a real-sign UMD bound with constant `C²`.

Fixing the coordinatewise product of the signs turns the first sum into a deterministic
sign transform of the second. Apply `CubeBound.eLpNorm_sum_units_smul_le` on each such
cube and then take the outer seminorm. The converse uses the rank-one test
`cubeRandomBound_of_operator_decoupling` after converting the second word to unit signs
with `TauCeti.labelUnit`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.4.1–4.4.3, pp. 319–321.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p : ℝ≥0∞} {C : ℝ≥0} {x : X}

/-- For two independent uniform Boolean words of length `n`, let each operator `T k` depend
on the first `k` bits of both words. Apply `T k` to `x` or `-x` according to the current bit
of the first word. The Lᵖ seminorm of the sum is at most `C` times the Lᵖ seminorm of the
sum obtained using the second word's current bits with the same operators. The same `C`
must work for every length `n` and every such family `T`. -/
def BinaryDecouplingBound (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (x : X) (p : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → X →L[𝕜] Y),
    let μ := uniformOn (Set.univ : Set (Fin n → Bool))
    let A := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
      T i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
    eLpNorm (fun z ↦ ∑ i, A i z (if z.1 i then x else -x)) p (μ.prod μ) ≤
      C * eLpNorm (fun z ↦ ∑ i, A i z (if z.2 i then x else -x)) p (μ.prod μ)

/-- The joint-history test written with the two independent words explicitly. -/
theorem binaryDecouplingBound_iff : BinaryDecouplingBound 𝕜 Y x p C ↔
    ∀ (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → X →L[𝕜] Y),
      let μ := uniformOn (Set.univ : Set (Fin n → Bool))
      let A := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
        T i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
      eLpNorm (fun z ↦ ∑ i, A i z (if z.1 i then x else -x)) p (μ.prod μ) ≤
        C * eLpNorm (fun z ↦ ∑ i, A i z (if z.2 i then x else -x)) p (μ.prod μ) :=
  Iff.rfl

/-- Increasing the constant preserves the joint-history comparison. -/
theorem BinaryDecouplingBound.mono {D : ℝ≥0} (h : BinaryDecouplingBound 𝕜 Y x p C)
    (hCD : C ≤ D) : BinaryDecouplingBound 𝕜 Y x p D := by
  intro n T
  exact (h n T).trans (mul_le_mul_left (by exact_mod_cast hCD) _)

/-- The reverse comparison holds for the very same joint predictable operators. -/
theorem BinaryDecouplingBound.eLpNorm_sum_snd_le (h : BinaryDecouplingBound 𝕜 Y x p C)
    (n : ℕ) (T : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → X →L[𝕜] Y) :
    let μ := uniformOn (Set.univ : Set (Fin n → Bool))
    let A := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
      T i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
    eLpNorm (fun z ↦ ∑ i, A i z (if z.2 i then x else -x)) p (μ.prod μ) ≤
      C * eLpNorm (fun z ↦ ∑ i, A i z (if z.1 i then x else -x)) p (μ.prod μ) := by
  intro μ A
  have hs (a : (Fin n → Bool) × (Fin n → Bool) → Y) :
      eLpNorm (a ∘ Prod.swap) p (μ.prod μ) = eLpNorm a p (μ.prod μ) :=
    eLpNorm_comp_measurePreserving .of_discrete Measure.measurePreserving_swap
  rw [← hs, ← hs (fun z ↦ ∑ i, A i z (if z.1 i then x else -x))]
  exact h n (fun k a b ↦ T k b a)

section Forward

variable {𝕜' : Type*} [NormedField 𝕜'] [NormedSpace 𝕜' Y]

private theorem joint_sign_le (h : CubeBound 𝕜' Y p C)
    (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → (Fin k → Bool) → Y) :
    let μ := uniformOn (Set.univ : Set (Fin n → Bool))
    let a := fun (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) ↦
      v i (bitPrefix (finiteWordBits n) i z.1) (bitPrefix (finiteWordBits n) i z.2)
    eLpNorm (fun z ↦ ∑ i, if z.1 i then a i z else -a i z) p (μ.prod μ) ≤
      C * eLpNorm (fun z ↦ ∑ i, if z.2 i then a i z else -a i z) p (μ.prod μ) := by
  intro μ a
  -- With the second word w fixed, multiplying by its signs permutes the product word b.
  let mix {k : ℕ} (w b : Fin k → Bool) := fun i ↦ w i == b i
  have hm : MeasurePreserving (fun z ↦ (mix z.2 z.1, z.2)) (μ.prod μ) (μ.prod μ) := by
    have hi (w : Fin n → Bool) : Function.Involutive (mix w) := by
      intro b
      funext i
      simp only [mix]
      cases w i <;> cases b i <;> rfl
    have hs := (MeasurePreserving.id μ).skew_product (μc := μ) (μd := μ) (g := mix)
      .of_discrete (ae_of_all _ fun w ↦
        ((hi w).toPerm.measurePreserving_uniformOn_univ .of_discrete).map_eq)
    exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)
  rw [← eLpNorm_comp_measurePreserving .of_discrete hm,
    ← eLpNorm_comp_measurePreserving (g := fun z ↦ ∑ i, if z.2 i then a i z else -a i z)
      .of_discrete hm, eLpNorm_prod_eq_eLpNorm_eLpNorm .of_discrete,
    eLpNorm_prod_eq_eLpNorm_eLpNorm .of_discrete, ← eLpNorm_const_mul_ennreal .of_discrete]
  apply eLpNorm_mono_eNorm .of_discrete
  intro b
  let r := finiteWordBits n
  let u (k : ℕ) (t : Fin k → Bool) := v k (mix t (bitPrefix r k b)) t
  have hp (i : Fin n) (w : Fin n → Bool) :
      bitPrefix r i (mix w b) = mix (bitPrefix r i w) (bitPrefix r i b) := by
    funext j
    simp only [mix, bitPrefix_apply, r, finiteWordBits_apply (j.isLt.trans i.isLt)]
  have he (d e : Bool) (y : Y) :
      labelUnit d • (if e then y else -y) = if (e == d) then y else -y := by
    cases d <;> cases e <;> simp
  simpa only [eNorm_eq_self, Function.comp_apply, a, r, hp, u, paleyWalshIncrement_apply,
    fun i : Fin n ↦ finiteWordBits_apply i.isLt, he, mix] using
    h.eLpNorm_sum_units_smul_le n u (fun i ↦ labelUnit (b i))

/-- A cube bound allows either current bit to drive operators predictable
for the joint binary filtration, with no change of constant. -/
theorem CubeBound.binaryDecouplingBound (h : CubeBound 𝕜' Y p C)
    (x : X) : BinaryDecouplingBound 𝕜 Y x p C := by
  intro n T
  simpa only [apply_ite, map_neg] using joint_sign_le h n (fun k a b ↦ T k a b x)

end Forward

section Converse

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

/-- Joint-history decoupling recovers each randomized cube estimate separately.
The input vector need only have nonzero seminorm. -/
theorem BinaryDecouplingBound.cubeRandomBound (h : BinaryDecouplingBound 𝕜 Y x p C)
    (hx : ‖x‖ ≠ 0) (upper : Bool) : CubeRandomBound Y upper p C := by
  apply cubeRandomBound_of_operator_decoupling (𝕜 := 𝕜) x hx
  intro n T
  let μ := uniformOn (Set.univ : Set (Fin n → Bool))
  let A (i : Fin n) (w : Fin n → Bool) := T i (bitPrefix (finiteWordBits n) i w)
  let f (z : (Fin n → Bool) × (Fin n → Bool)) :=
    ∑ i : Fin n, A i z.1 (if z.1 i then x else -x)
  let g (z : (Fin n → Bool) × (Fin n → Bool)) :=
    ∑ i : Fin n, A i z.1 (if z.2 i then x else -x)
  -- Ignore the second history to obtain the one-past operator tests.
  have hl : eLpNorm f p (μ.prod μ) ≤ C * eLpNorm g p (μ.prod μ) := h n (fun k a _ ↦ T k a)
  have hu : eLpNorm g p (μ.prod μ) ≤ C * eLpNorm f p (μ.prod μ) :=
    h.eLpNorm_sum_snd_le n (fun k a _ ↦ T k a)
  let D (w : Fin n → Bool) := ∑ i : Fin n, A i w
    (paleyWalshIncrement (finiteWordBits n) (fun _ _ ↦ x) i w)
  have hf : eLpNorm f p (μ.prod μ) = eLpNorm D p μ := by
    rw [← eLpNorm_comp_measurePreserving (g := D) .of_discrete (measurePreserving_fst (ν := μ))]
    simp only [Function.comp_def, D, f, paleyWalshIncrement_apply,
      fun i : Fin n ↦ finiteWordBits_apply i.isLt]
  let R (z : (Fin n → ℤˣ) × (Fin n → Bool)) := ∑ i : Fin n, A i z.2 (z.1 i • x)
  have hg : eLpNorm g p (μ.prod μ) = eLpNorm R p ((uniformOn Set.univ).prod μ) := by
    let e := Equiv.arrowCongr (Equiv.refl (Fin n)) labelUnit
    have hm := (e.measurePreserving_uniformOn_univ .of_discrete).prod (MeasurePreserving.id μ)
    rw [← eLpNorm_comp_measurePreserving (g := R) .of_discrete
      (hm.comp Measure.measurePreserving_swap)]
    have he (b : Bool) : labelUnit b • x = if b then x else -x := by cases b <;> simp
    simp only [Function.comp_def, g, R, Prod.map_fst, Prod.map_snd, Prod.fst_swap,
      Prod.snd_swap, id_eq, μ, e, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, he]
  rw [hf, hg] at hl hu
  cases upper
  · exact hl
  · exact hu

end Converse

section Characterization

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]

/-- A single joint-history comparison with constant `C` gives the deterministic
real-sign bound `C²`. -/
theorem BinaryDecouplingBound.cubeBound (h : BinaryDecouplingBound 𝕜 Y x p C)
    (hx : ‖x‖ ≠ 0) : CubeBound ℝ Y p (C ^ 2) := by
  rw [sq]
  exact (h.cubeRandomBound hx true).cubeBound (h.cubeRandomBound hx false)

/-- Finiteness of the real-sign UMD constant is equivalent to uniform decoupling
of two binary words with joint predictable operators along any fixed input vector
of nonzero seminorm. -/
theorem beta_ne_top_iff_binaryDecouplingBound (hx : ‖x‖ ≠ 0) :
    beta ℝ Y p ≠ ∞ ↔ ∃ C : ℝ≥0, BinaryDecouplingBound 𝕜 Y x p C := by
  rw [beta_ne_top_iff]
  exact ⟨fun ⟨C, h⟩ ↦ ⟨C, h.binaryDecouplingBound x⟩,
    fun ⟨C, h⟩ ↦ ⟨C ^ 2, h.cubeBound hx⟩⟩

end Characterization

end TauCeti.UMD
