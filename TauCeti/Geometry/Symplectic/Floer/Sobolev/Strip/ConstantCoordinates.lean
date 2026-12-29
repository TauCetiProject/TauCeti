/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.SymmetricPower.Torus
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Bigon
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Cons
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.IndexOne
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Rectangle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Polynomial.RootLocation
import TauCeti.Analysis.SpecialFunctions.Complex.LineRotation
import TauCeti.Data.Sym.Pair
import TauCeti.LinearAlgebra.Span.Range

/-!
# Holomorphic bigons and rectangles with constant coordinates are regular

In a Heegaard diagram of genus `g`, a Whitney disc whose domain is an empty embedded bigon or
rectangle moves one or two points of the generator, and keeps the others at intersection points
`q₁, …, qₙ` of the remaining `α`- and `β`-curves. Its holomorphic representative in the symmetric
power is the strip `z ↦ {q₁, …, qₙ} ∪ w z`, where `w` is the strip of the moving points in `Sym¹ ℂ`
or `Sym² ℂ` (Sarkar–Wang, §3). This file shows that such a strip has an index-one frame
(`TauCeti.StripSobolev.HasIndexOneFrame`) in elementary symmetric coordinates when `w` has one and
the `qᵢ` are distinct transverse intersection points outside the closure of the region swept by
`w`. It is then regular: the linearization of the Cauchy–Riemann equation is onto, with the
derivative of the strip spanning its kernel. This is the regularity which makes the disc count once
in the Heegaard Floer differential.

For bigons and rectangles in `ℂ` the index-one frame of `w` comes from assumptions on `w`: a
holomorphic extension past the two boundary lines, and the asymptotics at the corners. These are the
bounds on `|u'|` for a bigon `u`, and `TauCeti.StripSobolev.IsHolomorphicRectangle` for a rectangle.
They hold for the lens `tanh (θ z / 2)`, but are not derived here for the disc of an arbitrary
embedded bigon or rectangle in a Heegaard diagram.

A constant coordinate `q`, at which an `α`-curve with tangent line `ℝ p₀` meets a `β`-curve with
tangent line `ℝ p₁ ≠ ℝ p₀`, adds one member to the frame. Let `κ ∈ (0, π)` be the angle from the
first line to the second. The holomorphic function `z ↦ exp (κ z) p₀` takes values in `ℝ p₀` on the
line `Im z = 0` and in `ℝ p₁` on the line `Im z = 1`, and it has rate `κ ∈ (0, π)` at both ends, so
it contributes neither to the kernel nor to the cokernel. In elementary symmetric coordinates the
direction in which `q` moves is `-P_z`, where `P_z = ∏_{x ∈ w z} (X - x)`, and the directions in
which `w z` moves are multiplied by `X - q`. These are transverse as `P_z(q) ≠ 0`, uniformly in `z`
because `q` is outside the closure of the set of the points of `w z`; this is the emptiness of the
bigon or rectangle.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `HasIndexOneFrame.cons`, `HasIndexOneFrame.append`: constant coordinates preserve index-one
  frames, and hence regularity.
* `hasIndexOneFrame_cons_ofFn`: holomorphic bigons with constant coordinates in `Sym ℂ (n + 1)`.
* `hasIndexOneFrame_tanh_cons_ofFn`: the example of a lens.
* `IsHolomorphicRectangle.hasIndexOneFrame_append`: holomorphic rectangles with constant coordinates
  in `Sym ℂ (n + 2)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §3.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

namespace HasIndexOneFrame

/-! ### Adjoining one constant coordinate -/

/-- If `q` is outside the closure of the set of the points of the unordered tuples `w z` for
`0 ≤ Im z ≤ 1`, and `w` is Lipschitz in elementary symmetric coordinates, the value at `q` of the
monic polynomial of `w z` is bounded away from zero on a wider strip. -/
private theorem exists_strip_le_norm_eval {m : ℕ} {w : ℂ → Sym ℂ m} {q : ℂ} {ε C : ℝ}
    (hε : 0 < ε) (hq' : q ∉ closure {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ w z})
    (hw : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ∀ z' ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖Sym.coeffEquiv ℂ m (w z) - Sym.coeffEquiv ℂ m (w z')‖ ≤ C * ‖z - z'‖) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∃ d > 0, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε') (1 + ε'),
      d ≤ ‖(Sym.toMonic (w z) : Polynomial ℂ).eval q‖ := by
  obtain ⟨c, hc, hq⟩ : ∃ c > 0, ∀ z : ℂ, z.im ∈ Icc 0 1 → ∀ x ∈ w z, c ≤ ‖q - x‖ := by
    simp only [Metric.mem_closure_iff, not_forall, not_exists, not_and, not_lt] at hq'
    obtain ⟨c, hc, hq'⟩ := hq'
    exact ⟨c, hc, fun z hz x hx ↦ (hq' x ⟨z, hz, hx⟩).trans_eq (dist_eq_norm _ _)⟩
  set A := ∑ k : Fin (m + 1), ‖q‖ ^ (k : ℕ)
  have _hA : 0 ≤ A := by positivity
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hw 0 (by constructor <;> simp <;> linarith) 1
      (by constructor <;> simp <;> linarith))
    simpa using h
  have hd : 0 < c ^ m / 2 := by positivity
  refine ⟨min ε (c ^ m / 2 / (C * A + 1)), lt_min hε (by positivity), min_le_left _ _,
    c ^ m / 2, hd, fun z hz ↦ ?_⟩
  -- compare with the nearest point of the closed strip
  set z' : ℂ := ⟨z.re, max 0 (min 1 z.im)⟩
  have hz' : z'.im ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hzz : ‖z - z'‖ ≤ min ε (c ^ m / 2 / (C * A + 1)) := by
    have h : z - z' = ((z.im - max 0 (min 1 z.im) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z']
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, abs_le]
    have h₀ : 0 < min ε (c ^ m / 2 / (C * A + 1)) := lt_min hε (by positivity)
    obtain ⟨h₁, h₂⟩ := hz
    rcases le_total 1 z.im with h | h <;> rcases le_total 0 z.im with h' | h' <;>
      simp only [min_eq_left h, min_eq_right h, max_eq_right h', max_eq_left h',
        max_eq_right zero_le_one] <;> constructor <;> linarith
  have hle : ‖Sym.coeffEquiv ℂ m (w z) - Sym.coeffEquiv ℂ m (w z')‖ * A ≤ c ^ m / 2 := by
    have h₁ := hw z ⟨by linarith [hz.1, min_le_left ε (c ^ m / 2 / (C * A + 1))],
      by linarith [hz.2, min_le_left ε (c ^ m / 2 / (C * A + 1))]⟩ z'
      ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    have h₂ := hzz.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₂
    calc _ ≤ C * ‖z - z'‖ * A := by gcongr
      _ ≤ ‖z - z'‖ * (C * A + 1) := by linarith [norm_nonneg (z - z')]
      _ ≤ _ := h₂
  have h₁ : c ^ m ≤ ‖(Sym.toMonic (w z') : Polynomial ℂ).eval q‖ := by
    have h := (IsAlgClosed.splits (Sym.toMonic (w z') : Polynomial ℂ)
      ).norm_leadingCoeff_mul_pow_le_norm_eval (u := q) hc.le fun x hx ↦
        hq z' hz' x (by rwa [Sym.roots_toMonic, Sym.mem_coe] at hx)
    rwa [(Sym.monic_toMonic _).leadingCoeff, norm_one, one_mul, Sym.natDegree_toMonic] at h
  have h₂ := (Sym.norm_eval_toMonic_sub_le q (w z) (w z')).trans hle
  have h₃ := norm_sub_norm_le ((Sym.toMonic (w z') : Polynomial ℂ).eval q)
    ((Sym.toMonic (w z) : Polynomial ℂ).eval q)
  rw [norm_sub_rev] at h₃
  linarith

/-- For a map `w` to `Sym ℂ m` whose derivative in elementary symmetric coordinates decays at both
ends of the strip, the vectors `Sym.consDeriv (w z)` are bounded. -/
private theorem exists_norm_consDeriv_le {m : ℕ} {w : ℂ → Sym ℂ m} {ε α β C : ℝ} (hε : 0 < ε)
    (hα : 0 < α) (hβ : β < 0)
    (hw : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ m (w z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)))
    (hC : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖deriv (fun z ↦ Sym.coeffEquiv ℂ m (w z)) z‖ ≤ C * rexp (cornerExponent α β z.re)) :
    ∃ B, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ‖Sym.consDeriv (w z)‖ ≤ B := by
  have h0 : (0 : ℂ) ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) := by constructor <;> simp <;> linarith
  obtain ⟨B, hB⟩ := exists_norm_le_of_norm_deriv_le_mul_exp_cornerExponent hα hβ hw hC
  refine ⟨‖Sym.consDeriv (w 0)‖ + (B + B), fun z hz ↦ ?_⟩
  refine (norm_le_norm_add_norm_sub' _ (Sym.consDeriv (w 0))).trans ?_
  gcongr
  exact (Sym.norm_consDeriv_sub_le _ _).trans ((norm_sub_le _ _).trans
    (add_le_add (hB z hz) (hB 0 h0)))

/-- `Sym.consDeriv` is holomorphic along a map which is holomorphic in elementary symmetric
coordinates. -/
private theorem differentiableOn_consDeriv {m : ℕ} {w : ℂ → Sym ℂ m} {s : Set ℂ}
    (hw : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ m (w z)) s) :
    DifferentiableOn ℂ (fun z ↦ Sym.consDeriv (w z)) s := by
  refine differentiableOn_pi.2 fun k ↦ ?_
  simp only [Sym.consDeriv_eq_neg_snoc]
  cases k using Fin.lastCases with
  | last => simp
  | cast i => simpa [-Sym.coeffEquiv_apply] using (differentiableOn_pi.1 hw i).neg

/-- **Adjoining a constant coordinate.** Let `w` have an index-one frame, and let `q` be outside the
closure of the set of the points of the `w z` for `0 ≤ Im z ≤ 1`. The strip `z ↦ q ::ₛ w z`, whose
boundary conditions allow `q` to move along two lines with independent real directions `p₀` and
`p₁`, also has an index-one frame. -/
theorem cons {m : ℕ} {w : ℂ → Sym ℂ m} {T₀ T₁ : ℝ → Submodule ℝ (Fin m → ℂ)}
    (h : HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ m (w z)) T₀ T₁) {q p₀ p₁ : ℂ}
    (hq : q ∉ closure {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ w z})
    (hp : LinearIndependent ℝ ![p₀, p₁]) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ (m + 1) (q ::ₛ w z))
      (fun s ↦ Submodule.span ℝ {p₀ • Sym.consDeriv (w s)} ⊔
        (T₀ s).map ((consLinear q).restrictScalars ℝ))
      fun s ↦ Submodule.span ℝ {p₁ • Sym.consDeriv (w (s + Complex.I))} ⊔
        (T₁ s).map ((consLinear q).restrictScalars ℝ) := by
  obtain ⟨n, ε, a, α, β, j, ha, hw, haj, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  obtain rfl : m = n := by simpa using ha.rank_eq
  obtain ⟨κ, hκ, r, hr, hκr⟩ := Complex.exists_exp_mul_I_mul_eq_smul_of_linearIndependent hp
  have hd (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      HasDerivAt (fun z ↦ Sym.coeffEquiv ℂ m (w z)) (a j z) z :=
    haj hz ▸ (hw.differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)).hasDerivAt
  obtain ⟨_, _, C, hC⟩ := ha.exists_bounds
  have hC' : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖deriv (fun z ↦ Sym.coeffEquiv ℂ m (w z)) z‖ ≤ C * rexp (cornerExponent (α j) (β j) z.re) :=
    fun z hz ↦ haj hz ▸ (hC z hz).2 j
  obtain ⟨B, hB⟩ := exists_norm_consDeriv_le ha.pos (hα j).1 hβj.2 hw hC'
  obtain ⟨ε', hε', hle, d, hd₀, hdq⟩ := exists_strip_le_norm_eval ha.pos hq fun z hz z' hz' ↦
    norm_sub_le_of_norm_deriv_le_mul_exp_cornerExponent (hα j).1.le hβj.2.le hw hC' hz hz'
  have hsub : Complex.im ⁻¹' Ioo (-ε') (1 + ε') ⊆ Complex.im ⁻¹' Ioo (-ε) (1 + ε) :=
    preimage_mono (Ioo_subset_Ioo (by linarith) (by linarith))
  have hp₀ : p₀ ≠ 0 := by simpa using hp.ne_zero 0
  have key := (ha.mono hε' hle).cons (by simp) (consLinear_injective q)
    (ℓ := Fintype.linearCombination ℂ fun k : Fin (m + 1) ↦ q ^ (k : ℕ))
    (fun v ↦ by simpa only [Fintype.linearCombination_apply, smul_eq_mul] using
      sum_consLinear_mul_pow q v)
    (n := fun z ↦ p₀ • Sym.consDeriv (w z)) ?_ ?_ ?_ κ
  · have hcons (z : ℂ) : (fun i ↦ (Fin.cons (fun z ↦ Complex.exp (κ * z) • p₀ • Sym.consDeriv (w z))
        fun i z ↦ consLinear q (a i z) : Fin (m + 1) → ℂ → Fin (m + 1) → ℂ) i z) =
        Fin.cons (Complex.exp (κ * z) • p₀ • Sym.consDeriv (w z))
          ((consLinear q).restrictScalars ℝ ∘ fun i ↦ a i z) :=
      funext fun i ↦ by cases i using Fin.cases <;> simp
    refine ⟨m + 1, ε', _, _, _, j.succ, key, fun z hz ↦ ?_, fun z hz ↦ ?_, Fin.cases hκ hα, hβj,
      Fin.cases (fun _ ↦ hκ) fun i hi ↦ hβ i (by simpa using hi), fun s ↦ ?_, fun s ↦ ?_⟩
    · exact (Sym.hasDerivAt_coeffEquiv_cons_const q
        (hd z (hsub hz))).differentiableAt.differentiableWithinAt
    · exact (Sym.hasDerivAt_coeffEquiv_cons_const q (hd z (hsub hz))).deriv.symm
    · rw [hcons, Submodule.span_range_fin_cons, range_comp, ← Submodule.map_span, h₀,
        ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.coe_smul,
        Submodule.span_singleton_smul_eq (exp_pos _).ne'.isUnit]
    · have he : Complex.exp (κ * (s + Complex.I)) * p₀ = (rexp (κ * s) * r) • p₁ := by
        rw [mul_add, Complex.exp_add, mul_assoc, hκr, mul_smul, Complex.real_smul (x := rexp _),
          Complex.ofReal_exp, Complex.ofReal_mul]
      rw [hcons, Submodule.span_range_fin_cons, range_comp, ← Submodule.map_span, h₁, smul_smul,
        he, smul_assoc, Submodule.span_singleton_smul_eq (mul_ne_zero (exp_pos _).ne' hr).isUnit]
  · exact (differentiableOn_consDeriv (hw.mono hsub)).const_smul p₀
  · refine ⟨‖p₀‖ * B, fun z hz ↦ ?_⟩
    rw [norm_smul]
    gcongr
    exact hB z (hsub hz)
  · refine ⟨‖p₀‖ * d, by positivity, fun z hz ↦ ?_⟩
    simp only [map_smul, Fintype.linearCombination_apply, smul_eq_mul, Sym.sum_consDeriv_mul_pow,
      norm_mul, norm_neg]
    gcongr
    exact hdq z hz

/-! ### Adjoining several constant coordinates -/

/-- The number of points may be rewritten. -/
private theorem comp_cast {m m' : ℕ} (hm : m' = m) {w : ℂ → Sym ℂ m} {w' : ℂ → Sym ℂ m'}
    (hw : ∀ z, (w' z : Multiset ℂ) = w z) {x₀ v₀ x₁ v₁ : ℝ → Fin m → ℂ}
    (h : HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ m (w z))
      (fun s ↦ torusTangentSpace (x₀ s) (v₀ s)) fun s ↦ torusTangentSpace (x₁ s) (v₁ s)) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ m' (w' z))
      (fun s ↦ torusTangentSpace (x₀ s ∘ Fin.cast hm) (v₀ s ∘ Fin.cast hm))
      fun s ↦ torusTangentSpace (x₁ s ∘ Fin.cast hm) (v₁ s ∘ Fin.cast hm) := by
  subst hm
  obtain rfl : w' = w := funext fun z ↦ Sym.coe_injective (hw z)
  simpa only [Fin.cast_refl, Function.comp_id] using h

/-- **Adjoining constant coordinates.** Let `w` have an index-one frame for the tangent spaces of
two products of curves, and let `q₁, …, qₙ` be distinct points outside the closure of the set of the
points of the `w z` for `0 ≤ Im z ≤ 1`. If two curves with independent real directions `p₀ i` and
`p₁ i` pass through each `q i`, the strip `z ↦ {q₁, …, qₙ} ∪ w z` has an index-one frame for the
tangent spaces of the products of all the curves. -/
theorem append {n k : ℕ} {w : ℂ → Sym ℂ k} {x₀ v₀ x₁ v₁ : ℝ → Fin k → ℂ}
    (h : HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ k (w z))
      (fun s ↦ torusTangentSpace (x₀ s) (v₀ s)) fun s ↦ torusTangentSpace (x₁ s) (v₁ s))
    (hx₀ : ∀ s : ℝ, w s = Sym.ofFn (x₀ s)) (hx₁ : ∀ s : ℝ, w (s + Complex.I) = Sym.ofFn (x₁ s))
    {q p₀ p₁ : Fin n → ℂ} (hq : Injective q)
    (hqw : ∀ i, q i ∉ closure {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ w z})
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ (n + k) ((Sym.ofFn q).append (w z)))
      (fun s ↦ torusTangentSpace (Fin.append q (x₀ s)) (Fin.append p₀ (v₀ s)))
      fun s ↦ torusTangentSpace (Fin.append q (x₁ s)) (Fin.append p₁ (v₁ s)) := by
  induction n with
  | zero =>
    simp only [Subsingleton.elim q Fin.elim0, Subsingleton.elim p₀ Fin.elim0,
      Subsingleton.elim p₁ Fin.elim0, Fin.elim0_append]
    exact h.comp_cast (Nat.zero_add k) fun z ↦ by simp
  | succ n ih =>
    cases q using Fin.consCases with | cons q₀ q =>
    cases p₀ using Fin.consCases with | cons a₀ p₀ =>
    cases p₁ using Fin.consCases with | cons a₁ p₁ =>
    obtain ⟨hq₀, hq⟩ := Fin.cons_injective_iff.1 hq
    have h' := (ih hq (fun i ↦ hqw i.succ) fun i ↦ hp i.succ).cons (q := q₀) ?_ (hp 0)
    · simp only [hx₀, hx₁, ← Sym.ofFn_fin_append, Fin.cons_zero, ← torusTangentSpace_cons]
        at h'
      simp only [Fin.append_cons]
      exact h'.comp_cast (Nat.add_right_comm n 1 k) fun z ↦ by
        simp only [Sym.coe_append, Sym.coe_cons, Sym.ofFn_cons, Multiset.cons_add]
    · refine fun hmem ↦ ?_
      have hsub : {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ (Sym.ofFn q).append (w z)} ⊆
          range q ∪ {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ w z} := by
        rintro x ⟨z, hz, hx⟩
        rcases Sym.mem_append_iff.1 hx with hx | hx
        · exact .inl (Sym.mem_ofFn.1 hx)
        · exact .inr ⟨z, hz, hx⟩
      have h₁ := closure_mono hsub hmem
      rw [closure_union, (finite_range q).isClosed.closure_eq] at h₁
      exact h₁.elim hq₀ (hqw 0)

end HasIndexOneFrame

/-! ### Holomorphic bigons -/

section Bigon

variable {u : ℂ → ℂ} {ε θ₁ θ₂ c C : ℝ} {n : ℕ} {q p₀ p₁ : Fin n → ℂ}

/-- A holomorphic bigon, as a strip in `Sym ℂ 1`, has an index-one frame for the tangent spaces of
its two boundary curves. -/
private theorem hasIndexOneFrame_ofFn_fin_one (hε : 0 < ε) (hθ₁ : θ₁ ∈ Ioo 0 π)
    (hθ₂ : θ₂ ∈ Ioo 0 π) (hu : DifferentiableOn ℂ u (Complex.im ⁻¹' Ioo (-ε) (1 + ε))) (hc : 0 < c)
    (hlow : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv u z‖)
    (hup : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖deriv u z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re)))) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ 1 (Sym.ofFn fun _ : Fin 1 ↦ u z))
      (fun s ↦ torusTangentSpace (fun _ ↦ u s) fun _ ↦ deriv u s)
      fun s ↦ torusTangentSpace (fun _ ↦ u (s + Complex.I)) fun _ ↦ deriv u (s + Complex.I) := by
  have hcoe (z : ℂ) : Sym.coeffEquiv ℂ 1 (Sym.ofFn fun _ ↦ u z) = fun _ ↦ -u z := by
    funext k
    rw [Sym.coeffEquiv_ofFn_apply, Subsingleton.elim k 0]
    simp
  have hderiv (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      HasDerivAt (fun z ↦ Sym.coeffEquiv ℂ 1 (Sym.ofFn fun _ ↦ u z)) (fun _ ↦ -deriv u z) z := by
    simp only [hcoe]
    exact hasDerivAt_pi.2 fun _ ↦ (hu.differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)).hasDerivAt.neg
  have hspan (x v : ℂ) : Submodule.span ℝ (range fun _ : Fin 1 ↦ (fun _ ↦ -v : Fin 1 → ℂ)) =
      torusTangentSpace (fun _ ↦ x) fun _ ↦ v := by
    rw [torusTangentSpace_def]
    congr 2
    funext i k
    simp [rootDeriv_fin_one]
  obtain ⟨c', hc', C', hb⟩ :=
    (isHolomorphicCornerFrame_deriv hε hu hc hlow hup (by linarith [hθ₁.1, hθ₂.1])).exists_bounds
  refine ⟨1, ε, fun _ z _ ↦ -deriv u z, fun _ ↦ θ₁, fun _ ↦ -θ₂, 0, ⟨hε, fun _ ↦ ?_, by simp, c',
    hc', C', fun z hz ↦ ⟨fun x i ↦ ?_, fun _ ↦ ?_⟩⟩, fun z hz ↦ ?_, fun z hz ↦ ?_, fun _ ↦ hθ₁,
    ⟨neg_lt_neg hθ₂.2, neg_lt_zero.2 hθ₂.1⟩, fun i hi ↦ absurd (Subsingleton.elim i 0) hi,
    fun s ↦ hspan _ _, fun s ↦ hspan _ _⟩
  · exact differentiableOn_pi.2 fun _ ↦
      (hu.deriv (isOpen_Ioo.preimage Complex.continuous_im)).neg
  · have h := (hb z hz).1 (fun _ ↦ x i) 0
    rw [Fintype.sum_unique] at h ⊢
    rw [Subsingleton.elim i default] at h ⊢
    simpa [norm_smul, pi_norm_const] using h
  · simpa [pi_norm_const] using (hb z hz).2 0
  · exact (hderiv z hz).differentiableAt.differentiableWithinAt
  · exact (hderiv z hz).deriv.symm

/-- **Holomorphic bigons with constant coordinates.** Let `u` be holomorphic on the strip
`-ε < Im z < 1 + ε`, with `|u'|` comparable there to `exp (min (θ₁ Re z) (-θ₂ Re z))`, where
`θ₁, θ₂ ∈ (0, π)`, as for a bigon with corners of these angles. Let `q₁, …, qₙ` be distinct points
outside the closure of the image of `0 ≤ Im z ≤ 1`, on each of which two curves meet with
independent real directions `p₀ i` and `p₁ i`. Then the strip `z ↦ u z ::ₛ {q₁, …, qₙ}` in
`Sym ℂ (n + 1)` has an index-one frame, for the tangent spaces of the products of the curves. -/
theorem hasIndexOneFrame_cons_ofFn (hε : 0 < ε) (hθ₁ : θ₁ ∈ Ioo 0 π) (hθ₂ : θ₂ ∈ Ioo 0 π)
    (hu : DifferentiableOn ℂ u (Complex.im ⁻¹' Ioo (-ε) (1 + ε))) (hc : 0 < c)
    (hlow : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv u z‖)
    (hup : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖deriv u z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))))
    (hq : Injective q) (hqu : ∀ i, q i ∉ closure (u '' {z | z.im ∈ Icc 0 1}))
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ (n + 1) (u z ::ₛ Sym.ofFn q))
      (fun s ↦ torusTangentSpace (Fin.cons (u s) q) (Fin.cons (deriv u s) p₀))
      fun s ↦ torusTangentSpace (Fin.cons (u (s + Complex.I)) q)
        (Fin.cons (deriv u (s + Complex.I)) p₁) := by
  have h₁ := hasIndexOneFrame_ofFn_fin_one hε hθ₁ hθ₂ hu hc hlow hup
  have key := h₁.append (fun _ ↦ rfl) (fun _ ↦ rfl) hq (fun i hi ↦ hqu i ?_) hp
  · simp only [Fin.append_right_eq_snoc, Fin.snoc_eq_cons_rotate] at key
    convert key using 1
    · funext z
      rw [Sym.cons_eq_append_oneEquiv, Sym.ofFn_eq_oneEquiv]
    · funext s
      exact (torusTangentSpace_comp_perm _ _ (finRotate (n + 1))).symm
    · funext s
      exact (torusTangentSpace_comp_perm _ _ (finRotate (n + 1))).symm
  · refine closure_mono ?_ hi
    rintro x ⟨z, hz, hx⟩
    obtain ⟨-, rfl⟩ := Sym.mem_ofFn.1 hx
    exact ⟨z, hz, rfl⟩

/-- **The lens with constant coordinates.** The strip `z ↦ tanh (θ z / 2)`, for `θ ∈ (0, π)`, which
parametrizes a lens with two corners of angle `θ`, has an index-one frame after adjoining distinct
constant coordinates outside the closed lens, on each of which two curves meet with independent real
directions. -/
theorem hasIndexOneFrame_tanh_cons_ofFn {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hq : Injective q)
    (hqu : ∀ i, q i ∉ closure ((fun z ↦ Complex.tanh (θ / 2 * z)) '' {z | z.im ∈ Icc 0 1}))
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ (n + 1) (Complex.tanh (θ / 2 * z) ::ₛ Sym.ofFn q))
      (fun s ↦ torusTangentSpace (Fin.cons (Complex.tanh (θ / 2 * s)) q)
        (Fin.cons (deriv (fun z ↦ Complex.tanh (θ / 2 * z)) s) p₀))
      fun s ↦ torusTangentSpace (Fin.cons (Complex.tanh (θ / 2 * (s + Complex.I))) q)
        (Fin.cons (deriv (fun z ↦ Complex.tanh (θ / 2 * z)) (s + Complex.I)) p₁) := by
  obtain ⟨ε, hε, c, hc, C, hu, hb⟩ := exists_bounds_deriv_tanh hθ
  exact hasIndexOneFrame_cons_ofFn hε hθ hθ hu hc (fun z hz ↦ (hb z hz).1)
    (fun z hz ↦ (hb z hz).2) hq hqu hp

end Bigon

/-! ### Holomorphic rectangles -/

/-- **Holomorphic rectangles with constant coordinates.** Let `v` be a holomorphic rectangle in
`Sym² ℂ`, whose boundary runs along the torus of the differentiable curves `a₀`, `b₀` on the line
`Im z = 0` and along the torus of the differentiable curves `a₁`, `b₁` on the line `Im z = 1`. Let
`q₁, …, qₙ` be distinct points outside the closure of the set of the points of the pairs `v z` for
`0 ≤ Im z ≤ 1`, on each of which two curves meet with independent real directions `p₀ i` and `p₁ i`.
Then the strip `z ↦ {q₁, …, qₙ} ∪ v z` in `Sym ℂ (n + 2)` has an index-one frame, for the tangent
spaces of the products of all the curves. -/
theorem IsHolomorphicRectangle.hasIndexOneFrame_append {v : ℂ → Sym ℂ 2} {ε : ℝ} {ζ : ℂ}
    (h : IsHolomorphicRectangle v ε ζ) {a₀ b₀ a₁ b₁ : ℝ → ℂ} (ha₀ : Differentiable ℝ a₀)
    (hb₀ : Differentiable ℝ b₀) (ha₁ : Differentiable ℝ a₁) (hb₁ : Differentiable ℝ b₁)
    (hv₀ : ∀ s : ℝ, v s = a₀ s ::ₛ b₀ s ::ₛ .nil)
    (hv₁ : ∀ s : ℝ, v (s + Complex.I) = a₁ s ::ₛ b₁ s ::ₛ .nil) {n : ℕ} {q p₀ p₁ : Fin n → ℂ}
    (hq : Injective q) (hqv : ∀ i, q i ∉ closure {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ v z})
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ Sym.coeffEquiv ℂ (n + 2) ((Sym.ofFn q).append (v z)))
      (fun s ↦ torusTangentSpace (Fin.append q ![a₀ s, b₀ s])
        (Fin.append p₀ ![deriv a₀ s, deriv b₀ s]))
      fun s ↦ torusTangentSpace (Fin.append q ![a₁ s, b₁ s])
        (Fin.append p₁ ![deriv a₁ s, deriv b₁ s]) := by
  exact (h.hasIndexOneFrame ha₀ hb₀ ha₁ hb₁ hv₀ hv₁).append
    (fun s ↦ (hv₀ s).trans (Sym.ofFn_pair _ _).symm)
    (fun s ↦ (hv₁ s).trans (Sym.ofFn_pair _ _).symm) hq hqv hp

end TauCeti.StripSobolev
