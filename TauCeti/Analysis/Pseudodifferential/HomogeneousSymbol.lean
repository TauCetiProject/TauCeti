/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# Homogeneous symbols

A *homogeneous symbol of degree `m`* is a map `a : X × E → (V →L[ℂ] W)` of a position `x` and a
frequency `ξ` that is smooth away from `ξ = 0` and positively homogeneous of real degree `m` in
the frequency: `a (x, t • ξ) = t ^ m • a (x, ξ)` for every `t > 0`. These are the terms
`aₘ₋ⱼ` of a classical symbol `a ∼ ∑ⱼ χ(ξ) aₘ₋ⱼ(x, ξ)`; the leading one is its principal symbol.

A homogeneous term of degree `m` need not extend continuously to `ξ = 0` (think of
`ξ / ‖ξ‖`, of degree `0`), so its value there is a convention: `TauCeti.HomogeneousSymbol` fixes
it to be zero, which makes the carrier extensional on its coefficient, and `HomogeneousSymbol.mk'`
builds a homogeneous symbol from a function given only away from `ξ = 0`. A nonzero
homogeneous symbol has only one degree (`HomogeneousSymbol.degree_eq_of_coefficient_eq`).

The file develops:

* the module structure on homogeneous symbols of a fixed degree, over every scalar ring acting
  on `V →L[ℂ] W` compatibly with `ℝ` (in particular `ℝ` and `ℂ`), with the joint continuity and
  smoothness of straight lines `s ↦ (1 - s) a + s b`
  (`HomogeneousSymbol.continuousOn_coefficient_lineMap`,
  `HomogeneousSymbol.contDiffOn_coefficient_lineMap`),
  and the pointwise composition `HomogeneousSymbol.comp`, which adds degrees and has the identity
  symbol `HomogeneousSymbol.id` of degree `0` as its unit;
* transport along an equality of degrees (`HomogeneousSymbol.castDegree`);
* the symbol `HomogeneousSymbol.ofLinear` of degree `1` given by a continuous real-linear function
  of the frequency, as for first-order operators with constant coefficients;
* the degree-zero symbol `HomogeneousSymbol.ofPositiveBranch` on the real frequency line, with a
  smooth operator-valued coefficient on the positive ray and zero elsewhere;
* the pullback `HomogeneousSymbol.compPosition` of the position along a smooth map, which keeps
  the degree and in particular restricts a symbol to a set of positions, and the linear change
  of variables `HomogeneousSymbol.compProdMap`, `(x, ξ) ↦ a(P x, Q ξ)` for a linear map `P` and a
  linear isomorphism `Q`;
* the image `HomogeneousSymbol.map Φ a`, `(x, ξ) ↦ Φ (a (x, ξ))`, under a continuous real-linear
  map `Φ` of the coefficient spaces, of the same degree;
* the growth bound `HomogeneousSymbol.exists_norm_coefficient_le`: on a compact set of positions,
  `‖a (x, ξ)‖ ≤ C ‖ξ‖ ^ m`, for a proper (for instance finite-dimensional) frequency space; for
  positive degree this makes a homogeneous symbol, with its value `0` at the zero frequency,
  continuous on all of `X × E` (`HomogeneousSymbol.continuous_coefficient`), while a nonzero symbol
  of nonpositive degree is discontinuous at the zero frequency
  (`HomogeneousSymbol.continuous_coefficient_iff`);
* on an inner product space, the symbol `HomogeneousSymbol.normRpow`, which is `‖ξ‖ ^ m` times
  the identity and is homogeneous of every real degree `m`, and the homogeneous extension
  `HomogeneousSymbol.ofSphere m g`, equal to `‖ξ‖ ^ m • g (x, ‖ξ‖⁻¹ • ξ)` at `ξ ≠ 0`, of a map `g`
  smooth off the zero frequency; only the values of `g` on the unit sphere matter
  (`HomogeneousSymbol.ofSphere_congr`), and every homogeneous symbol is the extension of its own
  coefficient (`HomogeneousSymbol.ofSphere_coefficient`);
* between Hilbert spaces, the pointwise adjoint `HomogeneousSymbol.adjoint`,
  `(x, ξ) ↦ a (x, ξ)†`, of the same degree; it reverses composition
  (`HomogeneousSymbol.adjoint_comp`).

Spatial and frequency derivatives are developed in
`TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Deriv`, higher Fréchet and mixed coordinate
derivatives in `TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.IteratedFDeriv`, and cut-off
terms `χ(ξ) • a(x, ξ)` with their symbol estimates in
`TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Cutoff`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2.
* The positive-branch construction adapts the half-line argument in `PeriodicFourierSymbol.lean`
  and `CircleFourierPseudodifferential.lean` of Alpha Squared Labs and Codex's
  [Lean-Atiyah-Singer](https://github.com/alpha-squared-labs/Lean-Atiyah-Singer) formalization.
-/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace TauCeti

/-- A homogeneous symbol of real degree `m`: a map `X × E → (V →L[ℂ] W)` of a position and a
frequency that vanishes at the zero frequency, is smooth away from it, and is positively
homogeneous of degree `m` in the frequency. -/
@[ext]
structure HomogeneousSymbol (X E V W : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (m : ℝ) where
  /-- The value at a position and a frequency. -/
  coefficient : X × E → V →L[ℂ] W
  zero_covector : ∀ x, coefficient (x, 0) = 0
  contDiffOn_coefficient : ContDiffOn ℝ ∞ coefficient {p | p.2 ≠ 0}
  homogeneous : ∀ x ξ (t : ℝ), 0 < t → coefficient (x, t • ξ) = t ^ m • coefficient (x, ξ)

attribute [simp] HomogeneousSymbol.zero_covector

namespace HomogeneousSymbol

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' : ℝ}

/-- Homogeneous symbols are determined by their values at nonzero frequencies. -/
theorem ext_of_ne_zero {a b : HomogeneousSymbol X E V W m}
    (h : ∀ x ξ, ξ ≠ 0 → a.coefficient (x, ξ) = b.coefficient (x, ξ)) : a = b := by
  ext1
  funext ⟨x, ξ⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · exact h x ξ hξ

/-- Rescaling the frequency by `t > 0` rescales the norm of a homogeneous symbol of degree `m` by
`t ^ m`. -/
theorem norm_homogeneous (a : HomogeneousSymbol X E V W m) (x : X) (ξ : E) {t : ℝ} (ht : 0 < t) :
    ‖a.coefficient (x, t • ξ)‖ = t ^ m * ‖a.coefficient (x, ξ)‖ := by
  rw [a.homogeneous x ξ t ht, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le m)]

/-- A homogeneous symbol of degree `m` bounded at a position `x` by `C ⟨ξ⟩ ^ m'` at all
frequencies of norm at least `R`, for some `m' < m`, vanishes at `x`: homogeneity transports the
extra decay at large frequencies to every frequency. -/
theorem coefficient_eq_zero_of_norm_le {m' : ℝ} (hm : m' < m) (a : HomogeneousSymbol X E V W m)
    {x : X} {C R : ℝ} (h : ∀ ξ : E, R ≤ ‖ξ‖ → ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m' / 2))
    (ξ : E) : a.coefficient (x, ξ) = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact a.zero_covector x
  rw [← norm_le_zero_iff]
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set D := max C 0 * 2 ^ (|m'| / 2) * ‖ξ‖ ^ m'
  -- For large `t`, homogeneity at `t • ξ` and the bound there give
  -- `t ^ m ‖a (x, ξ)‖ ≤ D t ^ m'`.
  have key : ∀ᶠ t in atTop, ‖a.coefficient (x, ξ)‖ ≤ D * t ^ (m' - m) := by
    filter_upwards [eventually_ge_atTop (max R 1 / ‖ξ‖), eventually_gt_atTop 0] with t ht ht0
    have htξ : max R 1 ≤ ‖t • ξ‖ := by
      rwa [norm_smul, Real.norm_of_nonneg ht0.le, ← div_le_iff₀ hξ0]
    have h' := (h (t • ξ) (le_of_max_le_left htξ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hw := Real.one_add_sq_rpow_le_two_rpow_mul_abs_rpow (t := ‖t • ξ‖)
      (by rw [abs_norm]; exact le_of_max_le_right htξ) m'
    rw [abs_norm] at hw
    rw [a.norm_homogeneous x ξ ht0] at h'
    simp only [norm_smul, Real.norm_of_nonneg ht0.le, Real.mul_rpow ht0.le hξ0.le] at h' hw
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos ht0 m)
    calc t ^ m * ‖a.coefficient (x, ξ)‖
        ≤ max C 0 * (2 ^ (|m'| / 2) * (t ^ m' * ‖ξ‖ ^ m')) :=
          h'.trans (mul_le_mul_of_nonneg_left hw (le_max_right C 0))
      _ = t ^ m * (D * t ^ (m' - m)) := by
          rw [Real.rpow_sub ht0]
          field_simp
          ring
  have hlim : Tendsto (fun t : ℝ => D * t ^ (m' - m)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (by linarith : 0 < m - m')).const_mul D
  exact ge_of_tendsto hlim key

section Regularity

variable (a : HomogeneousSymbol X E V W m)

theorem contDiffAt_coefficient {p : X × E} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ a.coefficient p :=
  a.contDiffOn_coefficient.contDiffAt ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds hp)

theorem differentiableAt_coefficient {p : X × E} (hp : p.2 ≠ 0) :
    DifferentiableAt ℝ a.coefficient p :=
  (a.contDiffAt_coefficient hp).differentiableAt (by simp)

theorem continuousOn_coefficient : ContinuousOn a.coefficient {p | p.2 ≠ 0} :=
  a.contDiffOn_coefficient.continuousOn

end Regularity

section mk'

open Classical in
/-- The homogeneous symbol of degree `m` defined by a function `f` that is smooth and positively
homogeneous of degree `m` away from the zero frequency; its value at the zero frequency is set
to zero, whatever `f` does there. -/
noncomputable def mk' (f : X × E → V →L[ℂ] W) (hf : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0})
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ)) :
    HomogeneousSymbol X E V W m where
  coefficient p := if p.2 = 0 then 0 else f p
  zero_covector _ := by simp
  contDiffOn_coefficient := hf.congr fun _ hp ↦ by simp_all
  homogeneous x ξ t ht := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · simp [hξ, smul_ne_zero ht.ne' hξ, hhom x ξ hξ t ht]

@[simp]
theorem coefficient_mk'_of_ne_zero (f : X × E → V →L[ℂ] W) (hf : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0})
    (hhom : ∀ x ξ, ξ ≠ 0 → ∀ t : ℝ, 0 < t → f (x, t • ξ) = t ^ m • f (x, ξ)) {x : X} {ξ : E}
    (hξ : ξ ≠ 0) : (mk' f hf hhom).coefficient (x, ξ) = f (x, ξ) := by
  simp [mk', hξ]

/-- Rebuilding a homogeneous symbol from its own coefficient gives back the symbol. -/
@[simp]
theorem mk'_coefficient (a : HomogeneousSymbol X E V W m) :
    mk' a.coefficient a.contDiffOn_coefficient (fun x ξ _ t ht ↦ a.homogeneous x ξ t ht) = a :=
  ext_of_ne_zero fun _ _ hξ ↦ coefficient_mk'_of_ne_zero _ _ _ hξ

end mk'

/-! ### The vector space of homogeneous symbols of a fixed degree -/

instance : Zero (HomogeneousSymbol X E V W m) :=
  ⟨⟨0, fun _ ↦ rfl, contDiffOn_const, fun _ _ _ _ ↦ by simp⟩⟩

instance : Add (HomogeneousSymbol X E V W m) :=
  ⟨fun a b ↦ ⟨a.coefficient + b.coefficient, fun _ ↦ by simp,
    a.contDiffOn_coefficient.add b.contDiffOn_coefficient,
    fun x ξ t ht ↦ by simp [a.homogeneous x ξ t ht, b.homogeneous x ξ t ht]⟩⟩

instance : Neg (HomogeneousSymbol X E V W m) :=
  ⟨fun a ↦ ⟨-a.coefficient, fun _ ↦ by simp, a.contDiffOn_coefficient.neg,
    fun x ξ t ht ↦ by simp [a.homogeneous x ξ t ht]⟩⟩

instance : Sub (HomogeneousSymbol X E V W m) :=
  ⟨fun a b ↦ ⟨a.coefficient - b.coefficient, fun _ ↦ by simp,
    a.contDiffOn_coefficient.sub b.contDiffOn_coefficient,
    fun x ξ t ht ↦ by simp [a.homogeneous x ξ t ht, b.homogeneous x ξ t ht, smul_sub]⟩⟩

instance {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)] [SMulCommClass ℝ R (V →L[ℂ] W)]
    [ContinuousConstSMul R (V →L[ℂ] W)] : SMul R (HomogeneousSymbol X E V W m) :=
  ⟨fun c a ↦ ⟨c • a.coefficient, fun _ ↦ by simp, a.contDiffOn_coefficient.const_smul c,
    fun x ξ t ht ↦ by
      simp only [Pi.smul_apply, a.homogeneous x ξ t ht]
      exact (smul_comm (t ^ m) c _).symm⟩⟩

@[simp]
theorem coefficient_zero : (0 : HomogeneousSymbol X E V W m).coefficient = 0 :=
  (rfl)

/-- **Uniqueness of the degree.** A nonzero homogeneous symbol has only one degree: if its
coefficient is also the coefficient of a homogeneous symbol of degree `m'`, then `m' = m`. -/
theorem degree_eq_of_coefficient_eq {a : HomogeneousSymbol X E V W m}
    {b : HomogeneousSymbol X E V W m'} (h : b.coefficient = a.coefficient) (ha : a ≠ 0) :
    m' = m := by
  obtain ⟨⟨x, ξ⟩, hp⟩ : ∃ p, a.coefficient p ≠ 0 := by
    by_contra! H
    exact ha (HomogeneousSymbol.ext (funext H))
  have h₂ := b.norm_homogeneous x ξ (two_pos (α := ℝ))
  rw [h, a.norm_homogeneous x ξ two_pos] at h₂
  exact ((Real.rpow_right_inj two_pos (by norm_num)).1
    (mul_right_cancel₀ (norm_ne_zero_iff.2 hp) h₂)).symm

@[simp]
theorem coefficient_add (a b : HomogeneousSymbol X E V W m) :
    (a + b).coefficient = a.coefficient + b.coefficient :=
  (rfl)

@[simp]
theorem coefficient_neg (a : HomogeneousSymbol X E V W m) : (-a).coefficient = -a.coefficient :=
  (rfl)

@[simp]
theorem coefficient_sub (a b : HomogeneousSymbol X E V W m) :
    (a - b).coefficient = a.coefficient - b.coefficient :=
  (rfl)

@[simp]
theorem coefficient_smul {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (c : R)
    (a : HomogeneousSymbol X E V W m) : (c • a).coefficient = c • a.coefficient :=
  (rfl)

theorem coefficient_injective :
    Function.Injective (coefficient : HomogeneousSymbol X E V W m → X × E → V →L[ℂ] W) :=
  fun _ _ ↦ HomogeneousSymbol.ext

instance : AddCommGroup (HomogeneousSymbol X E V W m) :=
  coefficient_injective.addCommGroup _ coefficient_zero coefficient_add coefficient_neg
    coefficient_sub (fun _ _ ↦ coefficient_smul _ _) (fun _ _ ↦ coefficient_smul _ _)

instance {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)] [SMulCommClass ℝ R (V →L[ℂ] W)]
    [ContinuousConstSMul R (V →L[ℂ] W)] : Module R (HomogeneousSymbol X E V W m) :=
  coefficient_injective.module R
    { toFun := coefficient, map_zero' := coefficient_zero, map_add' := coefficient_add }
    coefficient_smul

@[simp]
theorem coefficient_sum {ι : Type*} (s : Finset ι) (f : ι → HomogeneousSymbol X E V W m) :
    (∑ i ∈ s, f i).coefficient = ∑ i ∈ s, (f i).coefficient :=
  map_sum (AddMonoidHom.mk' coefficient coefficient_add) f s

/-- The coefficient of a real affine combination `(1 - s) a + s b` of homogeneous symbols is the
same combination of their coefficients. -/
@[simp]
theorem coefficient_lineMap (a b : HomogeneousSymbol X E V W m) (s : ℝ) (p : X × E) :
    (AffineMap.lineMap a b s).coefficient p =
      AffineMap.lineMap (a.coefficient p) (b.coefficient p) s := by
  simp [AffineMap.lineMap_apply_module]

/-- The straight line `s ↦ (1 - s) a + s b` between two homogeneous symbols is jointly continuous
in the time and the point at every nonzero frequency. -/
theorem continuousOn_coefficient_lineMap (a b : HomogeneousSymbol X E V W m) :
    ContinuousOn (fun q : ℝ × X × E ↦ (AffineMap.lineMap a b q.1).coefficient q.2)
      {q | q.2.2 ≠ 0} := by
  simp only [coefficient_lineMap]
  exact ContinuousOn.lineMap (a.continuousOn_coefficient.comp continuous_snd.continuousOn
    fun _ hq ↦ hq) (b.continuousOn_coefficient.comp continuous_snd.continuousOn fun _ hq ↦ hq)
    continuous_fst.continuousOn

/-- The straight line `s ↦ (1 - s) a + s b` between two homogeneous symbols is jointly smooth in
the time and the point at every nonzero frequency. -/
theorem contDiffOn_coefficient_lineMap (a b : HomogeneousSymbol X E V W m) :
    ContDiffOn ℝ ∞ (fun q : ℝ × X × E ↦ (AffineMap.lineMap a b q.1).coefficient q.2)
      {q | q.2.2 ≠ 0} := by
  simp only [coefficient_lineMap]
  exact ContDiffOn.lineMap (a.contDiffOn_coefficient.comp contDiff_snd.contDiffOn fun _ hq ↦ hq)
    (b.contDiffOn_coefficient.comp contDiff_snd.contDiffOn fun _ hq ↦ hq) contDiff_fst.contDiffOn

/-! ### Changing the degree -/

/-- Transport a homogeneous symbol along an equality of degrees, for instance to identify the
degrees `m' + m - 1` and `m' - 1 + m`, which are equal but not definitionally so. -/
def castDegree (h : m = m') (a : HomogeneousSymbol X E V W m) : HomogeneousSymbol X E V W m' where
  coefficient := a.coefficient
  zero_covector := a.zero_covector
  contDiffOn_coefficient := a.contDiffOn_coefficient
  homogeneous := h ▸ a.homogeneous

@[simp]
theorem coefficient_castDegree (h : m = m') (a : HomogeneousSymbol X E V W m) :
    (a.castDegree h).coefficient = a.coefficient :=
  (rfl)

@[simp]
theorem castDegree_rfl (a : HomogeneousSymbol X E V W m) : a.castDegree rfl = a :=
  (rfl)

@[simp]
theorem castDegree_castDegree {m'' : ℝ} (h : m = m') (h' : m' = m'')
    (a : HomogeneousSymbol X E V W m) :
    (a.castDegree h).castDegree h' = a.castDegree (h.trans h') :=
  (rfl)

/-- In a family `a i` of homogeneous symbols whose degrees depend on the index, the coefficient of
`a i` depends only on the value of `i`, although the types of `a i` and `a i'` differ. -/
theorem coefficient_congr_index {ι : Type*} {d : ι → ℝ}
    (a : (i : ι) → HomogeneousSymbol X E V W (d i)) {i i' : ι} (h : i = i') :
    (a i).coefficient = (a i').coefficient := by
  subst h
  rfl

/-! Transport along an equality of degrees commutes with the vector space operations. -/

@[simp]
theorem castDegree_zero (h : m = m') :
    (0 : HomogeneousSymbol X E V W m).castDegree h = 0 :=
  (rfl)

@[simp]
theorem castDegree_add (h : m = m') (a b : HomogeneousSymbol X E V W m) :
    (a + b).castDegree h = a.castDegree h + b.castDegree h :=
  (rfl)

@[simp]
theorem castDegree_neg (h : m = m') (a : HomogeneousSymbol X E V W m) :
    (-a).castDegree h = -a.castDegree h :=
  (rfl)

@[simp]
theorem castDegree_sub (h : m = m') (a b : HomogeneousSymbol X E V W m) :
    (a - b).castDegree h = a.castDegree h - b.castDegree h :=
  (rfl)

@[simp]
theorem castDegree_smul {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (h : m = m') (c : R)
    (a : HomogeneousSymbol X E V W m) : (c • a).castDegree h = c • a.castDegree h :=
  (rfl)

/-! ### Composition -/

/-- The pointwise composition of homogeneous symbols of degrees `m'` and `m` is a homogeneous
symbol of degree `m' + m`. -/
def comp (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    HomogeneousSymbol X E V U (m' + m) where
  coefficient p := (b.coefficient p).comp (a.coefficient p)
  zero_covector x := by simp
  contDiffOn_coefficient :=
    -- Composition of `ℂ`-linear maps, viewed as a continuous `ℝ`-bilinear map.
    ((((ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ).contDiff.comp_contDiffOn
      b.contDiffOn_coefficient).clm_apply a.contDiffOn_coefficient).congr fun _ _ ↦ by simp
  homogeneous x ξ t ht := by
    ext v
    simp [b.homogeneous x ξ t ht, a.homogeneous x ξ t ht, smul_smul, Real.rpow_add ht, mul_comm]

@[simp]
theorem coefficient_comp (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m)
    (p : X × E) : (b.comp a).coefficient p = (b.coefficient p).comp (a.coefficient p) :=
  (rfl)

/-- If the composite `b a` of two homogeneous symbols vanishes, so does the composite of their
values at every point. -/
theorem coefficient_comp_coefficient_eq_zero {b : HomogeneousSymbol X E W U m'}
    {a : HomogeneousSymbol X E V W m} (h : b.comp a = 0) (p : X × E) :
    b.coefficient p ∘L a.coefficient p = 0 := by
  simpa using congrFun (congrArg coefficient h) p

@[simp]
theorem comp_add (b : HomogeneousSymbol X E W U m') (a₁ a₂ : HomogeneousSymbol X E V W m) :
    b.comp (a₁ + a₂) = b.comp a₁ + b.comp a₂ := by
  ext1; funext p; simp [ContinuousLinearMap.comp_add]

@[simp]
theorem add_comp (b₁ b₂ : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    (b₁ + b₂).comp a = b₁.comp a + b₂.comp a := by
  ext1; funext p; simp [ContinuousLinearMap.add_comp]

@[simp]
theorem comp_zero (b : HomogeneousSymbol X E W U m') :
    b.comp (0 : HomogeneousSymbol X E V W m) = 0 := by
  ext1; funext p; simp

@[simp]
theorem zero_comp (a : HomogeneousSymbol X E V W m) :
    (0 : HomogeneousSymbol X E W U m').comp a = 0 := by
  ext1; funext p; simp

@[simp]
theorem comp_neg (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    b.comp (-a) = -b.comp a := by
  ext1; funext p; simp

@[simp]
theorem neg_comp (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    (-b).comp a = -b.comp a := by
  ext1; funext p; simp

@[simp]
theorem comp_sub (b : HomogeneousSymbol X E W U m') (a₁ a₂ : HomogeneousSymbol X E V W m) :
    b.comp (a₁ - a₂) = b.comp a₁ - b.comp a₂ := by
  ext1; funext p; simp [ContinuousLinearMap.comp_sub]

@[simp]
theorem sub_comp (b₁ b₂ : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    (b₁ - b₂).comp a = b₁.comp a - b₂.comp a := by
  ext1; funext p; simp [ContinuousLinearMap.sub_comp]

@[simp]
theorem comp_smul (c : ℂ) (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    b.comp (c • a) = c • b.comp a := by
  ext1; funext p; simp

@[simp]
theorem smul_comp (c : ℂ) (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    (c • b).comp a = c • b.comp a := by
  ext1; funext p; simp [ContinuousLinearMap.smul_comp]

/-- Composing with a transported symbol transports the composition. -/
@[simp]
theorem comp_castDegree {m'' : ℝ} (h : m = m'') (b : HomogeneousSymbol X E W U m')
    (a : HomogeneousSymbol X E V W m) :
    b.comp (a.castDegree h) = (b.comp a).castDegree (by rw [h]) := (rfl)

/-- Composing a transported symbol transports the composition. -/
@[simp]
theorem castDegree_comp {m'' : ℝ} (h : m' = m'') (b : HomogeneousSymbol X E W U m')
    (a : HomogeneousSymbol X E V W m) :
    (b.castDegree h).comp a = (b.comp a).castDegree (by rw [h]) := (rfl)

/-- Composition of homogeneous symbols is associative, up to transport of the degree. -/
theorem comp_assoc {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U'] {m'' : ℝ}
    (c : HomogeneousSymbol X E U U' m'') (b : HomogeneousSymbol X E W U m')
    (a : HomogeneousSymbol X E V W m) :
    (c.comp b).comp a = (c.comp (b.comp a)).castDegree (add_assoc m'' m' m).symm := (rfl)

variable (X E V) in
/-- The identity homogeneous symbol of degree `0`: the identity of `V` at every nonzero
frequency, and zero at the zero frequency by the convention of `HomogeneousSymbol`. It is the
unit for `HomogeneousSymbol.comp`. -/
noncomputable def id : HomogeneousSymbol X E V V 0 :=
  mk' (fun _ ↦ ContinuousLinearMap.id ℂ V) contDiffOn_const fun _ _ _ _ _ ↦ by simp

@[simp]
theorem coefficient_id {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (id X E V).coefficient (x, ξ) = ContinuousLinearMap.id ℂ V :=
  coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Composing with the identity symbol on the right does nothing, up to transport of the
degree. -/
@[simp]
theorem comp_id (b : HomogeneousSymbol X E V W m) :
    b.comp (id X E V) = b.castDegree (add_zero m).symm :=
  ext_of_ne_zero fun _ _ hξ ↦ by simp [hξ]

/-- Composing with the identity symbol on the left does nothing, up to transport of the
degree. -/
@[simp]
theorem id_comp (a : HomogeneousSymbol X E V W m) :
    (id X E W).comp a = a.castDegree (zero_add m).symm :=
  ext_of_ne_zero fun _ _ hξ ↦ by simp [hξ]

variable (X) in
/-- The homogeneous symbol of degree `1` given at every position by a continuous real-linear
function `L` of the frequency, such as the principal symbol `∑ⱼ i ξⱼ Aⱼ` of a first-order operator
`∑ⱼ Aⱼ ∂ⱼ` with constant coefficients. -/
def ofLinear (L : E →L[ℝ] (V →L[ℂ] W)) : HomogeneousSymbol X E V W 1 where
  coefficient p := L p.2
  zero_covector _ := map_zero L
  contDiffOn_coefficient := (L.contDiff.comp contDiff_snd).contDiffOn
  homogeneous _ _ _ _ := by rw [Real.rpow_one, map_smul]

@[simp]
theorem coefficient_ofLinear (L : E →L[ℝ] (V →L[ℂ] W)) (p : X × E) :
    (ofLinear X L).coefficient p = L p.2 := (rfl)

/-- The degree-zero homogeneous symbol on the real frequency line that equals `g x` at positive
frequencies and vanishes at nonpositive frequencies. -/
noncomputable def ofPositiveBranch (g : X → V →L[ℂ] W) (hg : ContDiff ℝ ∞ g) :
    HomogeneousSymbol X ℝ V W 0 where
  coefficient p := if 0 < p.2 then g p.1 else 0
  zero_covector _ := by simp
  contDiffOn_coefficient p hp := by
    refine ContDiffAt.contDiffWithinAt ?_
    rcases (show p.2 ≠ 0 from hp).lt_or_gt with hneg | hpos
    · exact contDiffAt_const.congr_of_eventuallyEq <| (show ∀ᶠ q in 𝓝 p, q.2 < 0 from
        continuous_snd.continuousAt (Iio_mem_nhds hneg)).mono fun q hq ↦ ite_eq_right hq.not_gt
    · exact (hg.comp contDiff_fst).contDiffAt.congr_of_eventuallyEq <| (show ∀ᶠ q in 𝓝 p,
        0 < q.2 from continuous_snd.continuousAt (Ioi_mem_nhds hpos)).mono fun q hq ↦ ite_eq_left hq
  homogeneous _ _ _ ht := by simp [smul_eq_mul, mul_pos_iff_of_pos_left ht]

/-- The coefficient of a positive-branch symbol at an arbitrary position and frequency. -/
@[simp]
theorem coefficient_ofPositiveBranch (g : X → V →L[ℂ] W) (hg : ContDiff ℝ ∞ g) (p : X × ℝ) :
    (ofPositiveBranch g hg).coefficient p = if 0 < p.2 then g p.1 else 0 := (rfl)

/-! ### Pullback in the position -/

section CompPosition

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- Pullback in the position along a smooth map `g`: the coefficient `a (g y, ξ)` is again
homogeneous of degree `m`. It restricts the symbol to the positions in the range of `g`, read in
the parameter of `g`. -/
def compPosition (a : HomogeneousSymbol X E V W m) (g : Y → X) (hg : ContDiff ℝ ∞ g) :
    HomogeneousSymbol Y E V W m where
  coefficient p := a.coefficient (g p.1, p.2)
  zero_covector y := a.zero_covector (g y)
  contDiffOn_coefficient :=
    a.contDiffOn_coefficient.comp ((hg.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp ↦ hp
  homogeneous y ξ t ht := a.homogeneous (g y) ξ t ht

@[simp]
theorem coefficient_compPosition (a : HomogeneousSymbol X E V W m) (g : Y → X)
    (hg : ContDiff ℝ ∞ g) (p : Y × E) :
    (a.compPosition g hg).coefficient p = a.coefficient (g p.1, p.2) :=
  (rfl)

variable (g : Y → X) (hg : ContDiff ℝ ∞ g)

@[simp]
theorem zero_compPosition : (0 : HomogeneousSymbol X E V W m).compPosition g hg = 0 :=
  (rfl)

@[simp]
theorem add_compPosition (a b : HomogeneousSymbol X E V W m) :
    (a + b).compPosition g hg = a.compPosition g hg + b.compPosition g hg :=
  (rfl)

@[simp]
theorem neg_compPosition (a : HomogeneousSymbol X E V W m) :
    (-a).compPosition g hg = -a.compPosition g hg :=
  (rfl)

@[simp]
theorem sub_compPosition (a b : HomogeneousSymbol X E V W m) :
    (a - b).compPosition g hg = a.compPosition g hg - b.compPosition g hg :=
  (rfl)

@[simp]
theorem smul_compPosition {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (c : R)
    (a : HomogeneousSymbol X E V W m) : (c • a).compPosition g hg = c • a.compPosition g hg :=
  (rfl)

@[simp]
theorem comp_compPosition (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    (b.comp a).compPosition g hg = (b.compPosition g hg).comp (a.compPosition g hg) :=
  (rfl)

@[simp]
theorem compPosition_compPosition (a : HomogeneousSymbol X E V W m) (g' : Z → Y)
    (hg' : ContDiff ℝ ∞ g') :
    (a.compPosition g hg).compPosition g' hg' = a.compPosition (g ∘ g') (hg.comp hg') :=
  (rfl)

end CompPosition

/-! ### Linear change of variables -/

section CompProdMap

variable {X' X'' E' E'' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup X''] [NormedSpace ℝ X''] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-- A linear change of variables `(x, ξ) ↦ a(P x, Q ξ)` in a homogeneous symbol of degree `m`, for
a linear map `P` of positions and a linear isomorphism `Q` of frequencies. -/
def compProdMap (a : HomogeneousSymbol X E V W m) (P : X' →L[ℝ] X) (Q : E' ≃L[ℝ] E) :
    HomogeneousSymbol X' E' V W m where
  coefficient := a.coefficient ∘ P.prodMap (Q : E' →L[ℝ] E)
  zero_covector x := by simp
  contDiffOn_coefficient := a.contDiffOn_coefficient.comp
    (P.prodMap (Q : E' →L[ℝ] E)).contDiff.contDiffOn fun p hp => by simpa using hp
  homogeneous x ξ t ht := by simpa using a.homogeneous (P x) (Q ξ) t ht

@[simp]
theorem coefficient_compProdMap (a : HomogeneousSymbol X E V W m) (P : X' →L[ℝ] X)
    (Q : E' ≃L[ℝ] E) (p : X' × E') :
    (a.compProdMap P Q).coefficient p = a.coefficient (P p.1, Q p.2) :=
  (rfl)

variable (P : X' →L[ℝ] X) (Q : E' ≃L[ℝ] E)

@[simp]
theorem zero_compProdMap : (0 : HomogeneousSymbol X E V W m).compProdMap P Q = 0 :=
  (rfl)

@[simp]
theorem add_compProdMap (a b : HomogeneousSymbol X E V W m) :
    (a + b).compProdMap P Q = a.compProdMap P Q + b.compProdMap P Q :=
  (rfl)

@[simp]
theorem neg_compProdMap (a : HomogeneousSymbol X E V W m) :
    (-a).compProdMap P Q = -a.compProdMap P Q :=
  (rfl)

@[simp]
theorem sub_compProdMap (a b : HomogeneousSymbol X E V W m) :
    (a - b).compProdMap P Q = a.compProdMap P Q - b.compProdMap P Q :=
  (rfl)

@[simp]
theorem smul_compProdMap {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (c : R)
    (a : HomogeneousSymbol X E V W m) : (c • a).compProdMap P Q = c • a.compProdMap P Q :=
  (rfl)

@[simp]
theorem comp_compProdMap (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    (b.comp a).compProdMap P Q = (b.compProdMap P Q).comp (a.compProdMap P Q) :=
  (rfl)

/-- The identity change of variables leaves a homogeneous symbol unchanged. -/
@[simp]
theorem compProdMap_id (a : HomogeneousSymbol X E V W m) :
    a.compProdMap (.id ℝ X) (.refl ℝ E) = a :=
  (rfl)

/-- Two successive linear changes of variables compose: first `(P, Q)`, then `(P', Q')`. -/
@[simp]
theorem compProdMap_compProdMap (a : HomogeneousSymbol X E V W m) (P' : X'' →L[ℝ] X')
    (Q' : E'' ≃L[ℝ] E') :
    (a.compProdMap P Q).compProdMap P' Q' = a.compProdMap (P.comp P') (Q'.trans Q) :=
  (rfl)

end CompProdMap

/-! ### Images under maps of the coefficient spaces -/

section Map

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : HomogeneousSymbol X E V W m)

/-- The image `(x, ξ) ↦ Φ (a (x, ξ))` of a homogeneous symbol under a continuous real-linear map
`Φ` of the coefficient spaces is a homogeneous symbol of the same degree. For instance, a scalar
symbol `p` gives the symbol `p · Id` with values in the endomorphisms of any space. -/
def map : HomogeneousSymbol X E V' W' m where
  coefficient := Φ ∘ a.coefficient
  zero_covector x := by simp
  contDiffOn_coefficient := Φ.contDiff.comp_contDiffOn a.contDiffOn_coefficient
  homogeneous x ξ t ht := by simp [a.homogeneous x ξ t ht]

@[simp]
theorem coefficient_map (p : X × E) : (a.map Φ).coefficient p = Φ (a.coefficient p) :=
  (rfl)

@[simp]
protected theorem map_zero : (0 : HomogeneousSymbol X E V W m).map Φ = 0 := by
  ext1; funext p; simp

@[simp]
protected theorem map_add (b : HomogeneousSymbol X E V W m) :
    (a + b).map Φ = a.map Φ + b.map Φ := by
  ext1; funext p; simp

@[simp]
protected theorem map_neg : (-a).map Φ = -a.map Φ := by
  ext1; funext p; simp

@[simp]
protected theorem map_sub (b : HomogeneousSymbol X E V W m) :
    (a - b).map Φ = a.map Φ - b.map Φ := by
  ext1; funext p; simp

@[simp]
theorem map_castDegree (h : m = m') : (a.castDegree h).map Φ = (a.map Φ).castDegree h :=
  (rfl)

end Map

/-! ### Growth bounds and continuity at the zero frequency -/

section Growth

variable (a : HomogeneousSymbol X E V W m)

/-- **Growth of a homogeneous symbol.** On a compact set of positions, a homogeneous symbol of
degree `m` on a proper (for instance finite-dimensional) frequency space satisfies
`‖a (x, ξ)‖ ≤ C ‖ξ‖ ^ m`. -/
theorem exists_norm_coefficient_le [ProperSpace E] {K : Set X} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ‖a.coefficient (x, ξ)‖ ≤ C * ‖ξ‖ ^ m := by
  -- `a` is bounded on the compact set `K × sphere 0 1`, and homogeneity rescales to it.
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
    (a.continuousOn_coefficient.mono fun p hp ↦ by
      rintro h
      simpa [h] using (mem_prod.1 hp).2)
  refine ⟨max C 0, le_max_right _ _, fun x hx ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simpa using mul_nonneg (le_max_right C 0) (Real.rpow_nonneg (norm_nonneg (0 : E)) m)
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hs : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by simp [norm_smul, hn.ne']
  have h1 : a.coefficient (x, ξ) = ‖ξ‖ ^ m • a.coefficient (x, ‖ξ‖⁻¹ • ξ) := by
    rw [← a.homogeneous _ _ _ hn, smul_inv_smul₀ hn.ne']
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (x, _) (mk_mem_prod hx hs)).trans (le_max_left _ _))
    (by positivity)

/-- **Continuity at the zero frequency.** A homogeneous symbol of positive degree on a proper
frequency space is bounded by `C ‖ξ‖ ^ m` near each position, so it tends to its value `0` at the
zero frequency. It is therefore continuous on all of `X × E`, for a weakly locally compact (for
instance finite-dimensional) space of positions. -/
theorem continuous_coefficient [ProperSpace E] [WeaklyLocallyCompactSpace X] (hm : 0 < m) :
    Continuous a.coefficient := by
  refine continuous_iff_continuousAt.2 fun ⟨x, ξ⟩ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨C, -, hC⟩ := a.exists_norm_coefficient_le hK
    have hlim : Tendsto (fun q : X × E ↦ C * ‖q.2‖ ^ m) (𝓝 (x, 0)) (𝓝 0) := by
      have hcont : Continuous fun q : X × E ↦ C * ‖q.2‖ ^ m :=
        continuous_const.mul ((continuous_norm.comp continuous_snd).rpow_const
          fun _ ↦ Or.inr hm.le)
      simpa [Real.zero_rpow hm.ne'] using hcont.tendsto (x, 0)
    rw [ContinuousAt, a.zero_covector]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [prod_mem_nhds hKx univ_mem] with q hq
    exact hC q.1 hq.1 q.2
  · exact (a.contDiffAt_coefficient hξ).continuousAt

/-- **Discontinuity at the zero frequency.** A homogeneous symbol of nonpositive degree that is
continuous at a point `(x, 0)` vanishes at every frequency over `x`: as `t → 0⁺` the norm
`‖a (x, t • ξ)‖ = t ^ m ‖a (x, ξ)‖` stays at least `‖a (x, ξ)‖`, while it tends to the value `0`
at the zero frequency. -/
theorem coefficient_eq_zero_of_continuousAt (hm : m ≤ 0) {x : X}
    (h : ContinuousAt a.coefficient (x, 0)) (ξ : E) : a.coefficient (x, ξ) = 0 := by
  have hray : Tendsto (fun t : ℝ ↦ (x, t • ξ)) (𝓝[>] 0) (𝓝 (x, 0)) := by
    have hc : Continuous fun t : ℝ ↦ (x, t • ξ) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ ↦ ‖a.coefficient (x, t • ξ)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h.tendsto.comp hray).norm
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [a.norm_homogeneous x ξ ht.1]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le hm)

/-- A homogeneous symbol of nonpositive degree is continuous on all of `X × E` only if it is zero.
Compare `HomogeneousSymbol.continuous_coefficient` for positive degree. -/
theorem continuous_coefficient_iff_eq_zero (hm : m ≤ 0) : Continuous a.coefficient ↔ a = 0 := by
  refine ⟨fun h ↦ HomogeneousSymbol.ext (funext fun ⟨x, ξ⟩ ↦ ?_), ?_⟩
  · simpa using a.coefficient_eq_zero_of_continuousAt hm h.continuousAt ξ
  · rintro rfl
    rw [coefficient_zero]
    exact continuous_zero

/-- A nonzero homogeneous symbol on a proper frequency space is continuous on all of `X × E`
exactly when its degree is positive. -/
theorem continuous_coefficient_iff [ProperSpace E] [WeaklyLocallyCompactSpace X] (ha : a ≠ 0) :
    Continuous a.coefficient ↔ 0 < m := by
  refine ⟨fun h ↦ ?_, a.continuous_coefficient⟩
  by_contra! hm
  exact ha ((a.continuous_coefficient_iff_eq_zero hm).1 h)

end Growth

end HomogeneousSymbol

/-! ### Powers of the frequency norm -/

namespace HomogeneousSymbol

variable (X : Type*) {E : Type*} (V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (E) in
/-- The homogeneous symbol `‖ξ‖ ^ m` times the identity of `V`, of degree `m`, set to `0` at
`ξ = 0`. -/
noncomputable def normRpow (m : ℝ) : HomogeneousSymbol X E V V m :=
  mk' (fun p ↦ ‖p.2‖ ^ m • ContinuousLinearMap.id ℂ V)
    (fun p hp ↦ ((((contDiffAt_norm ℝ hp).comp p contDiffAt_snd).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hp)).smul contDiffAt_const).contDiffWithinAt)
    fun x ξ _ t ht ↦ by
      simp only [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg ξ),
        mul_smul]

@[simp]
theorem coefficient_normRpow_of_ne_zero (m : ℝ) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (normRpow X E V m).coefficient (x, ξ) = ‖ξ‖ ^ m • ContinuousLinearMap.id ℂ V :=
  coefficient_mk'_of_ne_zero _ _ _ hξ

/-- Composing powers of the frequency norm adds the exponents. -/
@[simp]
theorem normRpow_comp_normRpow (m m' : ℝ) :
    (normRpow X E V m).comp (normRpow X E V m') = normRpow X E V (m + m') :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    ext v
    simp [hξ, Real.rpow_add (norm_pos_iff.mpr hξ), mul_smul, smul_comm (‖ξ‖ ^ m)]

end HomogeneousSymbol

/-! ### Homogeneous extension from the unit sphere -/

namespace HomogeneousSymbol

variable {X E V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

variable (m) in
/-- The homogeneous symbol of degree `m` that agrees with `g` on the unit sphere of frequencies:
its value at `ξ ≠ 0` is `‖ξ‖ ^ m • g (x, ‖ξ‖⁻¹ • ξ)`. Only the values of `g` on the unit sphere
matter (`HomogeneousSymbol.ofSphere_congr`); smoothness off the zero frequency is assumed so that
the extension is smooth. -/
noncomputable def ofSphere (g : X × E → V →L[ℂ] W) (hg : ContDiffOn ℝ ∞ g {p | p.2 ≠ 0}) :
    HomogeneousSymbol X E V W m :=
  mk' (fun p ↦ ‖p.2‖ ^ m • g (p.1, ‖p.2‖⁻¹ • p.2)) (hg.norm_rpow_smul_comp_normalize m)
    fun x ξ _ t ht ↦ by
      have hdir : (t * ‖ξ‖)⁻¹ • (t • ξ) = ‖ξ‖⁻¹ • ξ := by
        rw [smul_smul]
        simp [ht.ne']
      simp only [norm_smul, Real.norm_of_nonneg ht.le, hdir, Real.mul_rpow ht.le (norm_nonneg ξ),
        mul_smul]

@[simp]
theorem coefficient_ofSphere_of_ne_zero (g : X × E → V →L[ℂ] W)
    (hg : ContDiffOn ℝ ∞ g {p | p.2 ≠ 0}) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (ofSphere m g hg).coefficient (x, ξ) = ‖ξ‖ ^ m • g (x, ‖ξ‖⁻¹ • ξ) :=
  coefficient_mk'_of_ne_zero _ _ _ hξ

/-- On the unit sphere of frequencies the homogeneous extension of `g` is `g`. -/
theorem coefficient_ofSphere_of_norm_eq_one (g : X × E → V →L[ℂ] W)
    (hg : ContDiffOn ℝ ∞ g {p | p.2 ≠ 0}) {x : X} {ξ : E} (hξ : ‖ξ‖ = 1) :
    (ofSphere m g hg).coefficient (x, ξ) = g (x, ξ) := by
  rw [coefficient_ofSphere_of_ne_zero g hg (norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)), hξ]
  simp

/-- The homogeneous extension only depends on the values on the unit sphere. -/
theorem ofSphere_congr {g g' : X × E → V →L[ℂ] W} (hg : ContDiffOn ℝ ∞ g {p | p.2 ≠ 0})
    (hg' : ContDiffOn ℝ ∞ g' {p | p.2 ≠ 0}) (h : ∀ x ξ, ‖ξ‖ = 1 → g (x, ξ) = g' (x, ξ)) :
    ofSphere m g hg = ofSphere m g' hg' :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_ofSphere_of_ne_zero g hg hξ, coefficient_ofSphere_of_ne_zero g' hg' hξ,
      h x _ (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hξ)]

/-- A homogeneous symbol is the homogeneous extension of its values on the unit sphere. -/
@[simp]
theorem ofSphere_coefficient (a : HomogeneousSymbol X E V W m) :
    ofSphere m a.coefficient a.contDiffOn_coefficient = a :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [coefficient_ofSphere_of_ne_zero _ _ hξ, a.homogeneous x ξ _ (inv_pos.mpr hn), smul_smul,
      ← Real.mul_rpow hn.le (by positivity)]
    simp [hn.ne']

end HomogeneousSymbol

/-! ### Pointwise adjoints -/

namespace HomogeneousSymbol

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m m' : ℝ}

/-- The pointwise adjoint `(x, ξ) ↦ a (x, ξ)†` of a homogeneous symbol between Hilbert spaces.
Since positive homogeneity only involves real scalars, it is a homogeneous symbol of the same
degree. -/
noncomputable def adjoint (a : HomogeneousSymbol X E V W m) : HomogeneousSymbol X E W V m :=
  a.map ContinuousLinearMap.adjointRealCLM

@[simp]
theorem coefficient_adjoint (a : HomogeneousSymbol X E V W m) (p : X × E) :
    a.adjoint.coefficient p = ContinuousLinearMap.adjoint (a.coefficient p) :=
  ContinuousLinearMap.adjointRealCLM_apply _

@[simp]
theorem adjoint_adjoint (a : HomogeneousSymbol X E V W m) : a.adjoint.adjoint = a := by
  ext1; funext p; simp

@[simp]
theorem adjoint_zero : (0 : HomogeneousSymbol X E V W m).adjoint = 0 := by
  ext1; funext p; simp

@[simp]
theorem adjoint_add (a b : HomogeneousSymbol X E V W m) :
    (a + b).adjoint = a.adjoint + b.adjoint := by
  ext1; funext p; simp

@[simp]
theorem adjoint_neg (a : HomogeneousSymbol X E V W m) : (-a).adjoint = -a.adjoint := by
  ext1; funext p; simp

@[simp]
theorem adjoint_sub (a b : HomogeneousSymbol X E V W m) :
    (a - b).adjoint = a.adjoint - b.adjoint := by
  ext1; funext p; simp

@[simp]
theorem adjoint_castDegree (h : m = m') (a : HomogeneousSymbol X E V W m) :
    (a.castDegree h).adjoint = a.adjoint.castDegree h :=
  (rfl)

/-- The adjoint of a composition is the composition of the adjoints in the reverse order, up to
transport of the degree. -/
@[simp]
theorem adjoint_comp (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m) :
    (b.comp a).adjoint = (a.adjoint.comp b.adjoint).castDegree (add_comm m m') := by
  ext1; funext p; simp [ContinuousLinearMap.adjoint_comp]

variable (X E V) in
@[simp]
theorem adjoint_id : (id X E V).adjoint = id X E V :=
  ext_of_ne_zero fun _ _ hξ ↦ by simp [hξ, ContinuousLinearMap.adjoint_id]

end HomogeneousSymbol

end TauCeti
