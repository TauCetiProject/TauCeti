/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Isotropic Mihlin bounds for operator-valued symbols

An operator-valued symbol `m : ℝᵈ → 𝓛(X, Y)` satisfies an *isotropic Mihlin bound* `B` at the
exponent `p` (`TauCeti.MihlinBound`) when it is a Fourier symbol, continuous on each open
dyadic Whitney cube, and its mixed coordinate derivatives `∂ᴬm`, one for each set `A` of
coordinates, are controlled as follows. On each open Whitney cube the derivatives exist off
finitely many coordinate hyperplanes, the *cuts* of that cube; jumps across the faces of the
cubes and across the cuts are allowed. For each `A` and each frequency `ξ`, the dyadic orbit
`{‖2ᵏξ‖∞^|A| ∂ᴬm(2ᵏξ) : k ∈ ℤ}` of weighted derivatives at regular points has Rademacher `p`-bound
`C A` (`TauCeti.RadBound`, tested with Steinhaus phases), and `∑ A, C A ≤ B`. Each Rademacher test
varies the single dyadic scale `k` with `ξ` fixed. The empty set of coordinates gives the symbol
itself.

This is a piecewise, orbitwise variant of the Mihlin class in the operator-valued Mihlin
multiplier theorem on UMD spaces of Hytönen, van Neerven, Veraar and Weis (Definition 5.5.9 there).
That class asks for smooth symbols off the origin and R-bounds the weighted derivatives over all
`ξ ≠ 0` at once; here the R-bounds are taken along each dyadic orbit separately, and the symbol
and its derivatives may jump across the faces of the Whitney cubes and across the cuts.

The derivatives are bundled as a family `D : Finset ι → ℝᵈ → 𝓛(X, Y)` with `D ∅ = m` and the
coordinate derivative identities `∂ᵢ D A = D (insert i A)` for `i ∉ A` at regular points
(`TauCeti.IsMihlinFamily`).

The class is preserved by sums and complex multiples, with the bounds `B + B'` and `‖c‖ B`.
Precomposition with a common dyadic dilation and
reflections of the coordinates, `ξ ↦ (2ʲ σᵢ ξᵢ)ᵢ` with `|σᵢ| = 1`, preserves each Mihlin bound,
since it permutes the open Whitney cubes and the weights `‖ξ‖∞^|A|` absorb the chain-rule
factors. A symbol depending only on the signs of the coordinates, such as a tensor product of
directional Hilbert transforms, has Mihlin bound its supremum norm: all its mixed derivatives
vanish at regular points and each dyadic orbit is a single operator.

## Main declarations

* `TauCeti.mihlinRegularSet`: the points of the open Whitney cubes off their cuts.
* `TauCeti.IsMihlinFamily`: a family of piecewise mixed coordinate derivatives with Rademacher
  bounds on dyadic orbits.
* `TauCeti.MihlinBound`: the isotropic Mihlin bound of an operator-valued symbol.
* `TauCeti.MihlinBound.add`, `TauCeti.MihlinBound.smul`: closure under sums and complex
  multiples.
* `TauCeti.MihlinBound.comp_two_zpow_mul_mul`, `TauCeti.mihlinBound_comp_two_zpow_mul_mul_iff`:
  invariance under dyadic dilations and coordinate reflections.
* `TauCeti.mihlinBound_of_sign_eq`, `TauCeti.mihlinBound_const`: symbols which only depend on the
  signs of the coordinates, in particular constant symbols.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Definition 5.5.9 and Theorem 5.5.10.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology Pointwise

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-! ### The regular set -/

/-- The regular points for a choice of finitely many coordinate cuts `cuts k s i` in each open
Whitney cube of scale `2 ^ k` and shape `s`: the points of the open Whitney cubes none of whose
coordinates is a cut of its cube. -/
def mihlinRegularSet (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ) : Set (EuclideanSpace ℝ ι) :=
  {ξ | ∃ k, ∃ s ∈ dyadicWhitneyShapes,
    WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) ∧ ∀ i, ξ i ∉ cuts k s i}

theorem mem_mihlinRegularSet {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
    {ξ : EuclideanSpace ℝ ι} :
    ξ ∈ mihlinRegularSet cuts ↔ ∃ k, ∃ s ∈ dyadicWhitneyShapes,
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) ∧
        ∀ i, ξ i ∉ cuts k s i :=
  Iff.rfl

/-- More cuts leave fewer regular points. -/
theorem mihlinRegularSet_anti : Antitone (mihlinRegularSet (ι := ι)) := by
  rintro cuts cuts' h ξ ⟨k, s, hs, hξ, hcut⟩
  exact ⟨k, s, hs, hξ, fun i hi ↦ hcut i (h k s i hi)⟩

/-- No coordinate of a regular point vanishes. -/
theorem apply_ne_zero_of_mem_mihlinRegularSet {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
    {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ mihlinRegularSet cuts) (i : ι) : ξ i ≠ 0 := by
  obtain ⟨k, s, -, hint, -⟩ := hξ
  exact apply_ne_zero_of_mem_interior_dyadicCube hint i

/-! ### Mihlin families -/

/-- A family `D A`, indexed by the sets `A` of coordinates, of piecewise mixed coordinate
derivatives off the coordinate cuts `cuts`, with Rademacher `p`-bounds `C A` on dyadic orbits.
Each `D A` is continuous at the regular points; there its partial derivative in a coordinate
`i ∉ A` is `D (insert i A)`; and for every `ξ` the weighted values
`‖2ᵏξ‖∞ ^ |A| • D A (2ᵏξ)` at the regular points of the dyadic orbit of `ξ` have Rademacher
`p`-bound `C A`. The weight is the supremum norm of the coordinates. -/
structure IsMihlinFamily (p : ℝ) (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ)
    (D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y) (C : Finset ι → ℝ≥0) : Prop where
  /-- Each derivative is continuous at the regular points. -/
  continuousOn : ∀ A, ContinuousOn (D A) (mihlinRegularSet cuts)
  /-- At a regular point, the partial derivative of `D A` in a coordinate `i ∉ A` is
  `D (insert i A)`. -/
  hasDerivAt : ∀ A, ∀ i ∉ A, ∀ ξ ∈ mihlinRegularSet cuts,
    HasDerivAt (fun t : ℝ ↦ D A (ξ + t • EuclideanSpace.single i 1)) (D (insert i A) ξ) 0
  /-- The weighted derivatives at the regular points of each dyadic orbit have Rademacher
  `p`-bound `C A`. -/
  radBound : ∀ A ξ, RadBound p {T | ∃ k : ℤ, (2 : ℝ) ^ k • ξ ∈ mihlinRegularSet cuts ∧
    T = ‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ ^ A.card • D A ((2 : ℝ) ^ k • ξ)} (C A)

namespace IsMihlinFamily

variable {p : ℝ} {cuts cuts' : ℤ → (ι → Fin 4) → ι → Finset ℝ}
  {D E : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y} {C C' : Finset ι → ℝ≥0}

/-- A Mihlin family stays one for finer cuts and larger bounds. -/
theorem mono (h : IsMihlinFamily p cuts D C) (hcuts : cuts ≤ cuts') (hC : C ≤ C') :
    IsMihlinFamily p cuts' D C' where
  continuousOn A := (h.continuousOn A).mono (mihlinRegularSet_anti hcuts)
  hasDerivAt A i hi ξ hξ := h.hasDerivAt A i hi ξ (mihlinRegularSet_anti hcuts hξ)
  radBound A ξ := (h.radBound A ξ).mono
    (fun _ ⟨k, hk, hT⟩ ↦ ⟨k, mihlinRegularSet_anti hcuts hk, hT⟩) (hC A)

/-- Sums of Mihlin families with the same cuts are Mihlin families, with the sums of the
bounds. -/
theorem add (hp : 1 ≤ p) (hD : IsMihlinFamily p cuts D C) (hE : IsMihlinFamily p cuts E C') :
    IsMihlinFamily p cuts (D + E) (C + C') where
  continuousOn A := (hD.continuousOn A).add (hE.continuousOn A)
  hasDerivAt A i hi ξ hξ := (hD.hasDerivAt A i hi ξ hξ).add (hE.hasDerivAt A i hi ξ hξ)
  radBound A ξ := ((hD.radBound A ξ).add hp (hE.radBound A ξ)).mono
    (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, _, ⟨k, hk, rfl⟩, by simp [smul_add]⟩) le_rfl

/-- Complex multiples of a Mihlin family are Mihlin families, with the bounds multiplied by the
modulus. -/
theorem smul (hD : IsMihlinFamily p cuts D C) (c : ℂ) :
    IsMihlinFamily p cuts (c • D) (‖c‖₊ • C) where
  continuousOn A := (hD.continuousOn A).const_smul c
  hasDerivAt A i hi ξ hξ := (hD.hasDerivAt A i hi ξ hξ).const_smul c
  radBound A ξ := ((hD.radBound A ξ).smul c).mono
    (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, by simp [smul_comm c]⟩) le_rfl

end IsMihlinFamily

/-! ### Mihlin bounds -/

/-- **Isotropic Mihlin bound.** The operator-valued symbol `m` on `ℝᵈ` has Mihlin bound `B` at the
exponent `p` if it is a Fourier symbol, continuous on each open dyadic Whitney cube, and has a
Mihlin family of piecewise mixed coordinate derivatives `D` (`TauCeti.IsMihlinFamily`), for some
finite coordinate cuts in each cube, with `D ∅ = m` and Rademacher bounds summing to at most `B`.
Both the faces of the Whitney cubes and the cuts may carry jumps of `m` and of its derivatives. -/
structure MihlinBound (p : ℝ) (m : EuclideanSpace ℝ ι → X →L[ℂ] Y) (B : ℝ≥0) : Prop where
  /-- The symbol is essentially bounded with measurable orbits. -/
  isFourierSymbol : IsFourierSymbol volume m
  /-- The symbol is continuous on each open dyadic Whitney cube. -/
  continuousOn : ∀ k, ∀ s ∈ dyadicWhitneyShapes,
    ContinuousOn m (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s)))
  /-- The symbol is the order-zero member of a Mihlin family with total bound at most `B`. -/
  exists_isMihlinFamily : ∃ (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ)
    (D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y) (C : Finset ι → ℝ≥0),
    D ∅ = m ∧ ∑ A, C A ≤ B ∧ IsMihlinFamily p cuts D C

namespace MihlinBound

variable {p : ℝ} {m n : EuclideanSpace ℝ ι → X →L[ℂ] Y} {B B' : ℝ≥0}

/-- A Mihlin bound is also a Mihlin bound for every larger constant. -/
theorem mono (h : MihlinBound p m B) (hB : B ≤ B') : MihlinBound p m B' := by
  obtain ⟨cuts, D, C, hD, hC, hf⟩ := h.exists_isMihlinFamily
  exact ⟨h.isFourierSymbol, h.continuousOn, cuts, D, C, hD, hC.trans hB, hf⟩

/-- Sums of symbols with Mihlin bounds `B` and `B'` have Mihlin bound `B + B'`. -/
theorem add (hp : 1 ≤ p) (hm : MihlinBound p m B) (hn : MihlinBound p n B') :
    MihlinBound p (m + n) (B + B') := by
  obtain ⟨cuts, D, C, hD, hC, hf⟩ := hm.exists_isMihlinFamily
  obtain ⟨cuts', E, C', hE, hC', hg⟩ := hn.exists_isMihlinFamily
  refine ⟨hm.isFourierSymbol.add hn.isFourierSymbol,
    fun k s hs ↦ (hm.continuousOn k s hs).add (hn.continuousOn k s hs), cuts ⊔ cuts', D + E,
    C + C', by rw [Pi.add_apply, hD, hE], ?_,
    (hf.mono le_sup_left le_rfl).add hp (hg.mono le_sup_right le_rfl)⟩
  simpa only [Pi.add_apply, Finset.sum_add_distrib] using add_le_add hC hC'

/-- A complex multiple `c • m` of a symbol with Mihlin bound `B` has Mihlin bound `‖c‖ B`. -/
theorem smul (hm : MihlinBound p m B) (c : ℂ) : MihlinBound p (c • m) (‖c‖₊ * B) := by
  obtain ⟨cuts, D, C, hD, hC, hf⟩ := hm.exists_isMihlinFamily
  refine ⟨hm.isFourierSymbol.smul c, fun k s hs ↦ (hm.continuousOn k s hs).const_smul c, cuts,
    c • D, ‖c‖₊ • C, by rw [Pi.smul_apply, hD], ?_, hf.smul c⟩
  simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left hC zero_le

end MihlinBound

omit [Fintype ι] [DecidableEq ι] in
/-- At a point with nonzero coordinates, a symbol which only depends on the signs of the
coordinates there is locally constant. -/
private theorem eventually_eq_of_forall_sign_eq [Finite ι] {m : EuclideanSpace ℝ ι → X →L[ℂ] Y}
    (hm : ∀ ξ η : EuclideanSpace ℝ ι, (∀ i, ξ i ≠ 0) →
      (∀ i, SignType.sign (ξ i) = SignType.sign (η i)) → m ξ = m η)
    {ξ : EuclideanSpace ℝ ι} (hξ : ∀ i, ξ i ≠ 0) : ∀ᶠ η in 𝓝 ξ, m η = m ξ := by
  have hi (i : ι) : ∀ᶠ η in 𝓝 ξ, SignType.sign (ξ i) = SignType.sign (η i) := by
    have hc := (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt (x := ξ)
    rcases (hξ i).lt_or_gt with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with η hη
      rw [sign_neg h, sign_neg hη]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with η hη
      rw [sign_pos h, sign_pos hη]
  filter_upwards [eventually_all.2 hi] with η hη using (hm ξ η hξ hη).symm

/-- **Sign symbols.** A symbol which, at the points with nonzero coordinates, only depends on the
signs of the coordinates and is bounded by `B`, such as a tensor product of directional Hilbert
transform symbols `-i sgn ξᵢ`, has Mihlin bound `B`: its mixed derivatives vanish at the regular
points, and each of its dyadic orbits consists of a single operator. -/
theorem mihlinBound_of_sign_eq {p : ℝ} {m : EuclideanSpace ℝ ι → X →L[ℂ] Y} {B : ℝ≥0}
    (hm : ∀ ξ η : EuclideanSpace ℝ ι, (∀ i, ξ i ≠ 0) →
      (∀ i, SignType.sign (ξ i) = SignType.sign (η i)) → m ξ = m η)
    (hB : ∀ ξ : EuclideanSpace ℝ ι, (∀ i, ξ i ≠ 0) → ‖m ξ‖ ≤ B) : MihlinBound p m B := by
  -- `m` is locally constant, so continuous, on the open conull set `U` of points with nonzero
  -- coordinates, which contains every regular set.
  have hU : IsOpen {ξ : EuclideanSpace ℝ ι | ∀ i, ξ i ≠ 0} := isOpen_iff_mem_nhds.2
    fun ξ hξ ↦ eventually_all.2 fun i ↦
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.eventually_ne (hξ i)
  have hcont : ContinuousOn m {ξ | ∀ i, ξ i ≠ 0} := fun ξ hξ ↦
    (continuousAt_const.congr ((eventually_eq_of_forall_sign_eq hm hξ).mono fun _ h ↦ h.symm))
      |>.continuousWithinAt
  have hreg (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ) :
      mihlinRegularSet cuts ⊆ {ξ | ∀ i, ξ i ≠ 0} := fun _ hξ ↦
    apply_ne_zero_of_mem_mihlinRegularSet hξ
  refine ⟨isFourierSymbol_iff.mpr ⟨⟨B, EuclideanSpace.ae_forall_apply_ne_zero.mono hB⟩,
      fun x ↦ ?_⟩, fun k s _ ↦ hcont.mono fun ξ hξ ↦ apply_ne_zero_of_mem_interior_dyadicCube hξ,
    fun _ _ _ ↦ ∅, fun A ↦ if A = ∅ then m else 0, fun A ↦ if A = ∅ then B else 0, by simp,
    by simp, ⟨fun A ↦ ?_, fun A i _ ξ hξ ↦ ?_, fun A ξ ↦ ?_⟩⟩
  · have h := (hcont.clm_apply (continuousOn_const : ContinuousOn (fun _ ↦ x) _))
      |>.aestronglyMeasurable (μ := volume) hU.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem EuclideanSpace.ae_forall_apply_ne_zero] at h
  · split_ifs
    · exact hcont.mono (hreg _)
    · exact continuousOn_const
  · simp only [(Finset.insert_nonempty i A).ne_empty, ite_false]
    split_ifs
    · have ht : Tendsto (fun t : ℝ ↦ ξ + t • EuclideanSpace.single i (1 : ℝ)) (𝓝 0) (𝓝 ξ) :=
        (by fun_prop : Continuous fun t : ℝ ↦ ξ + t • EuclideanSpace.single i (1 : ℝ)).tendsto'
          0 ξ (by simp)
      exact (hasDerivAt_const (0 : ℝ) (m ξ)).congr_of_eventuallyEq
        (ht.eventually (eventually_eq_of_forall_sign_eq hm (hreg _ hξ)))
    · exact hasDerivAt_const _ _
  · -- Each dyadic orbit is `{m ξ}` at order zero and `{0}` at positive orders; it is empty
    -- unless `ξ` has nonzero coordinates.
    have hsign (k : ℤ) (i : ι) :
        SignType.sign (ξ i) = SignType.sign (((2 : ℝ) ^ k • ξ) i) := by
      simp [sign_mul, sign_pos, zpow_pos]
    split_ifs with hA
    · by_cases hξ : ∀ i, ξ i ≠ 0
      · refine (radBound_singleton p (m ξ)).mono ?_ (hB ξ hξ)
        rintro _ ⟨k, -, rfl⟩
        simp [hA, hm ξ _ hξ (hsign k)]
      · refine (radBound_singleton p (0 : X →L[ℂ] Y)).mono ?_ (by simp)
        rintro _ ⟨k, hk, -⟩
        refine absurd (fun i h ↦ apply_ne_zero_of_mem_mihlinRegularSet hk i ?_) hξ
        simp [h]
    · refine (radBound_singleton p (0 : X →L[ℂ] Y)).mono ?_ (by simp)
      rintro _ ⟨k, -, rfl⟩
      simp

/-- Constant symbols have Mihlin bound their norm. -/
theorem mihlinBound_const (p : ℝ) (T : X →L[ℂ] Y) :
    MihlinBound p (fun _ : EuclideanSpace ℝ ι ↦ T) ‖T‖₊ :=
  mihlinBound_of_sign_eq (fun _ _ _ _ ↦ rfl) fun _ _ ↦ le_rfl

/-! ### Dyadic dilations and coordinate reflections -/

section ChangeOfCoordinates

variable {σ : ι → ℝ} {j : ℤ}

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate reflection `σ i` with `|σ i| = 1` squares to `1`. -/
private theorem mul_self_eq_one_of_abs (hσ : ∀ i, |σ i| = 1) (i : ι) : σ i * σ i = 1 := by
  rw [← abs_mul_self, abs_mul, hσ i, one_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The scale factors `2 ^ j σᵢ` of the dilation-reflection do not vanish. -/
private theorem two_zpow_mul_ne_zero (hσ : ∀ i, |σ i| = 1) (i : ι) : (2 : ℝ) ^ j * σ i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero j two_ne_zero)
    (left_ne_zero_of_mul_eq_one (mul_self_eq_one_of_abs hσ i))

/-- The shape of the Whitney cube onto which the coordinate reflections `σ` map the cube of
shape `s`: the reflected coordinates have the reversed index. -/
private def reflectShape (σ : ι → ℝ) (s : ι → Fin 4) : ι → Fin 4 :=
  fun i ↦ if σ i = 1 then s i else Fin.rev (s i)

private theorem reflectShape_mem_dyadicWhitneyShapes {s : ι → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) : reflectShape σ s ∈ dyadicWhitneyShapes := by
  obtain ⟨i, hi⟩ := mem_dyadicWhitneyShapes.mp hs
  refine mem_dyadicWhitneyShapes.mpr ⟨i, ?_⟩
  unfold reflectShape
  split_ifs <;> rcases hi with hi | hi <;> simp [hi]

omit [Fintype ι] [DecidableEq ι] in
/-- The dilation by `2 ^ j` composed with the reflections `σ` of the coordinates maps the open
Whitney cube of scale `2 ^ k` and shape `s` into the one of scale `2 ^ (k + j)` and shape
`reflectShape σ s`. -/
private theorem mem_interior_dyadicCube_reflectShape [Finite ι] (hσ : ∀ i, |σ i| = 1) {k : ℤ}
    {s : ι → Fin 4} {x : ι → ℝ}
    (hx : x ∈ interior (dyadicCube k (dyadicWhitneyPosition s))) :
    (fun i ↦ (2 : ℝ) ^ j * σ i * x i) ∈
      interior (dyadicCube (k + j) (dyadicWhitneyPosition (reflectShape σ s))) := by
  rw [interior_dyadicCube] at hx ⊢
  intro i _
  obtain ⟨hl, hr⟩ := hx i (mem_univ i)
  have hj : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hl hr
  simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    zpow_add₀ (two_ne_zero' ℝ), reflectShape, mem_Ioo]
  rcases (abs_eq zero_le_one).mp (hσ i) with h | h
  · simp only [h, ↓reduceIte, mul_one]
    constructor <;> nlinarith [mul_lt_mul_of_pos_right hl hj, mul_lt_mul_of_pos_right hr hj]
  · have hne : σ i ≠ 1 := by rw [h]; norm_num
    have hrev : ((Fin.rev (s i) : ℕ) : ℝ) = 3 - (s i : ℕ) := by
      rw [Fin.val_rev]
      have := (s i).isLt
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [hne, ↓reduceIte, hrev]
    rw [h]
    constructor <;> nlinarith [mul_lt_mul_of_pos_right hl hj, mul_lt_mul_of_pos_right hr hj]

omit [DecidableEq ι] in
/-- Coordinate reflections preserve the supremum norm, and the dilation by `2 ^ j` scales it. -/
private theorem norm_two_zpow_mul_mul (hσ : ∀ i, |σ i| = 1) (x : ι → ℝ) :
    ‖fun i ↦ (2 : ℝ) ^ j * σ i * x i‖ = 2 ^ j * ‖x‖ := by
  have hσx : ‖fun i ↦ σ i * x i‖ = ‖x‖ := by
    have habs (i : ι) : ‖σ i * x i‖ = ‖x i‖ := by rw [norm_mul, Real.norm_eq_abs, hσ i, one_mul]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    · rw [habs]
      exact norm_le_pi_norm x i
    · rw [← habs]
      exact norm_le_pi_norm (fun i ↦ σ i * x i) i
  have heq : (fun i ↦ (2 : ℝ) ^ j * σ i * x i) = (2 : ℝ) ^ j • fun i ↦ σ i * x i := by
    ext i
    simp [mul_assoc]
  rw [heq, norm_smul, hσx, Real.norm_of_nonneg (zpow_pos two_pos j).le]

/-- The cuts of the Whitney cubes for a symbol precomposed with `ξ ↦ (2 ^ j σᵢ ξᵢ)ᵢ`: the
preimages of the cuts of the image cubes. -/
private def reflectCuts (σ : ι → ℝ) (j : ℤ) (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ) :
    ℤ → (ι → Fin 4) → ι → Finset ℝ :=
  fun k s i ↦ (cuts (k + j) (reflectShape σ s) i).image fun t ↦ t / ((2 : ℝ) ^ j * σ i)

private theorem mem_mihlinRegularSet_two_zpow_mul_mul (hσ : ∀ i, |σ i| = 1)
    {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ} {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ mihlinRegularSet (reflectCuts σ j cuts)) :
    WithLp.toLp 2 (fun i ↦ (2 : ℝ) ^ j * σ i * ξ i) ∈ mihlinRegularSet cuts := by
  obtain ⟨k, s, hs, hint, hcut⟩ := hξ
  refine ⟨k + j, reflectShape σ s, reflectShape_mem_dyadicWhitneyShapes hs,
    mem_interior_dyadicCube_reflectShape hσ hint,
    fun i hi ↦ hcut i (Finset.mem_image.mpr ⟨_, hi, ?_⟩)⟩
  simp [mul_div_cancel_left₀ _ (two_zpow_mul_ne_zero hσ i)]

omit [Fintype ι] [DecidableEq ι] in
private theorem toLp_two_zpow_mul_mul_smul (r : ℝ) (ξ : EuclideanSpace ℝ ι) :
    (WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * (r • ξ) i) =
      r • WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * ξ i := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- The map `ξ ↦ (2 ^ j σₗ ξₗ)ₗ` takes the coordinate line through `ξ` in the direction `i` to
the coordinate line through the image, rescaled by `2 ^ j σᵢ`. -/
private theorem toLp_two_zpow_mul_mul_add_smul_single (ξ : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    (WithLp.toLp 2 fun l ↦
      (2 : ℝ) ^ j * σ l * (ξ + t • EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) l) =
      (WithLp.toLp 2 fun l ↦ (2 : ℝ) ^ j * σ l * ξ l) +
        ((2 : ℝ) ^ j * σ i * t) • EuclideanSpace.single i 1 := by
  ext l
  by_cases hl : l = i
  · subst hl
    simp
    ring
  · simp [hl]

/-- A Mihlin family precomposed with `L ξ = (2 ^ j σᵢ ξᵢ)ᵢ` and multiplied by the chain-rule
factors `∏_{i ∈ A} 2 ^ j σᵢ` is a Mihlin family for the preimage cuts, with the same bounds. -/
private theorem IsMihlinFamily.comp_two_zpow_mul_mul {p : ℝ}
    {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ} {D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {C : Finset ι → ℝ≥0} (hf : IsMihlinFamily p cuts D C) (hσ : ∀ i, |σ i| = 1) :
    IsMihlinFamily p (reflectCuts σ j cuts) (fun A ξ ↦ (∏ i ∈ A, (2 : ℝ) ^ j * σ i) •
      D A (WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * ξ i)) C := by
  set L : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun ξ ↦ WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * ξ i with hL
  have hLc : Continuous L := by fun_prop
  have hreg {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ mihlinRegularSet (reflectCuts σ j cuts)) :
      L ξ ∈ mihlinRegularSet cuts :=
    mem_mihlinRegularSet_two_zpow_mul_mul hσ hξ
  have hLsmul (r : ℝ) (ξ : EuclideanSpace ℝ ι) : L (r • ξ) = r • L ξ :=
    toLp_two_zpow_mul_mul_smul r ξ
  -- `set` cannot abstract `L` inside the applied lambda of the goal, so fold it in by
  -- definitional unfolding: the restated goal is the original one with `L ξ` beta-reduced.
  suffices IsMihlinFamily p (reflectCuts σ j cuts)
      (fun A ξ ↦ (∏ i ∈ A, (2 : ℝ) ^ j * σ i) • D A (L ξ)) C from this
  refine ⟨fun A ↦ ?_, fun A i hi ξ hξ ↦ ?_, fun A ξ ↦ ?_⟩
  · exact (continuousOn_const (c := ∏ i ∈ A, (2 : ℝ) ^ j * σ i)).smul
      ((hf.continuousOn A).comp hLc.continuousOn fun ξ hξ ↦ hreg hξ)
  · -- Chain rule along the coordinate line, which `L` maps to a rescaled coordinate line.
    have hD : HasDerivAt (fun t : ℝ ↦ D A (L ξ + t • EuclideanSpace.single i 1))
        (D (insert i A) (L ξ)) ((fun t : ℝ ↦ (2 : ℝ) ^ j * σ i * t) 0) := by
      simpa using hf.hasDerivAt A i hi (L ξ) (hreg hξ)
    have h := (hD.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul ((2 : ℝ) ^ j * σ i))).const_smul
      (∏ l ∈ A, (2 : ℝ) ^ j * σ l)
    simp only [mul_one] at h
    convert h using 1
    · ext1 t
      simp [hL, toLp_two_zpow_mul_mul_add_smul_single]
    · rw [Finset.prod_insert hi, mul_comm, mul_smul]
  · -- Up to the sign `∏ σᵢ`, the weighted orbit of `ξ` is the weighted orbit of `L ξ`.
    refine ((hf.radBound A (L ξ)).smul ((∏ i ∈ A, σ i : ℝ) : ℂ)).mono ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨_, ⟨k, by simpa [hLsmul] using hreg hk, rfl⟩, ?_⟩
      have hnorm : ‖WithLp.ofLp (L ((2 : ℝ) ^ k • ξ))‖ =
          (2 : ℝ) ^ j * ‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ := norm_two_zpow_mul_mul hσ _
      have hscalar (r : ℝ) : (∏ i ∈ A, (2 : ℝ) ^ j * σ i) * r ^ A.card =
          (∏ i ∈ A, σ i) * ((2 : ℝ) ^ j * r) ^ A.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
        ring
      dsimp only
      simp only [← hLsmul, hnorm, Complex.coe_smul, smul_smul]
      rw [← hscalar, mul_comm]
    · have h1 : ‖((∏ i ∈ A, σ i : ℝ) : ℂ)‖₊ = 1 := by
        simp [← NNReal.coe_inj, hσ]
      rw [h1, one_mul]

/-- **Dilations and reflections.** Precomposing a symbol with the dilation by a power `2 ^ j` and
reflections `σ` of the coordinates, `ξ ↦ (2 ^ j σᵢ ξᵢ)ᵢ`, preserves its Mihlin bounds. -/
theorem MihlinBound.comp_two_zpow_mul_mul {p : ℝ} {m : EuclideanSpace ℝ ι → X →L[ℂ] Y} {B : ℝ≥0}
    (hm : MihlinBound p m B) (j : ℤ) (hσ : ∀ i, |σ i| = 1) :
    MihlinBound p (fun ξ ↦ m (WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * ξ i)) B := by
  obtain ⟨cuts, D, C, hD, hC, hf⟩ := hm.exists_isMihlinFamily
  refine ⟨hm.isFourierSymbol.comp_quasiMeasurePreserving
      (EuclideanSpace.quasiMeasurePreserving_toLp_mul (two_zpow_mul_ne_zero hσ)), fun k s hs ↦
    (hm.continuousOn (k + j) _ (reflectShape_mem_dyadicWhitneyShapes hs)).comp
      (by fun_prop) fun ξ hξ ↦ mem_interior_dyadicCube_reflectShape hσ hξ, reflectCuts σ j cuts,
    _, C, by simp [hD], hC, hf.comp_two_zpow_mul_mul hσ⟩

/-- Dilations by powers of two and coordinate reflections preserve Mihlin bounds in both
directions. -/
theorem mihlinBound_comp_two_zpow_mul_mul_iff {p : ℝ} {m : EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {B : ℝ≥0} (j : ℤ) (hσ : ∀ i, |σ i| = 1) :
    MihlinBound p (fun ξ ↦ m (WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * ξ i)) B ↔
      MihlinBound p m B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_two_zpow_mul_mul j hσ⟩
  convert h.comp_two_zpow_mul_mul (-j) hσ using 2 with ξ
  congr 1
  ext i
  have h2 : (2 : ℝ) ^ j * ((2 : ℝ) ^ j)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ two_ne_zero)
  simp only [zpow_neg]
  linear_combination (-(σ i * σ i) * ξ i) * h2 - ξ i * mul_self_eq_one_of_abs hσ i

end ChangeOfCoordinates

end TauCeti
