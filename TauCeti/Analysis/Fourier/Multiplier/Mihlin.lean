/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Isotropic Mihlin bounds for operator-valued symbols

An operator-valued symbol `m : ℝᵈ → 𝓛(X, Y)` satisfies an *isotropic Mihlin bound* `B` at the
exponent `p` (`TauCeti.MihlinBound`) when it is a Fourier symbol, continuous on each open
dyadic Whitney cube, and its mixed coordinate derivatives `∂ᴬm`, one for each set `A` of
coordinates, are controlled as follows. On each open Whitney cube the derivatives exist off
finitely many coordinate hyperplanes, the *cuts* of that cube. The symbol may jump across the
faces of the cubes, and its derivatives of positive order may also jump across the cuts. For each
`A` and each frequency `ξ`, the dyadic orbit `{‖2ᵏξ‖∞^|A| ∂ᴬm(2ᵏξ) : k ∈ ℤ}` of weighted
derivatives at regular points has Rademacher `p`-bound `C A` (`TauCeti.RadBound`, tested with
Steinhaus phases), and `∑ A, C A ≤ B`. Each Rademacher test varies the single dyadic scale `k`
with `ξ` fixed. The empty set of coordinates gives the symbol itself.
For `0 < p` the Fourier-symbol condition is automatic: it follows from the order-zero member of a
Mihlin family, because the regular set is open and has full measure.

This is a piecewise, orbitwise variant of the Mihlin class in the operator-valued Mihlin
multiplier theorem on UMD spaces of Hytönen, van Neerven, Veraar and Weis (Definition 5.5.9 there).
That class asks for smooth symbols off the origin and R-bounds the weighted derivatives over all
`ξ ≠ 0` at once; here the R-bounds are taken along each dyadic orbit separately, the symbol may
jump across the faces of the Whitney cubes, and its derivatives of positive order may also jump
across the cuts.

The derivatives are bundled as a family `D : Finset ι → ℝᵈ → 𝓛(X, Y)` with `D ∅ = m` and the
coordinate derivative identities `∂ᵢ D A = D (insert i A)` for `i ∉ A` at regular points
(`TauCeti.IsMihlinFamily`).

The class is preserved by sums, complex multiples and pointwise operator composition, with
bounds `B + B'`, `‖c‖ B` and `B₂ * B₁`, respectively; sums and composition require `1 ≤ p`.
Composition uses the mixed-derivative
Leibniz formula; summing the bounds counts only disjoint pairs of coordinate sets, giving the
product bound without a dimension-dependent loss.
Precomposition with a common dyadic dilation and
reflections of the coordinates, `ξ ↦ (2ʲ σᵢ ξᵢ)ᵢ` with `|σᵢ| = 1`, preserves each Mihlin bound,
since it permutes the open Whitney cubes and the weights `‖ξ‖∞^|A|` absorb the chain-rule
factors. A symbol depending only on the signs of the coordinates, such as a tensor product of
directional Hilbert transforms, has Mihlin bound its supremum norm: all its mixed derivatives
vanish at regular points and each dyadic orbit is a single operator.
A Mihlin bound of a scalar symbol `m • id_X` on a nonzero fibre, for instance on `ℂ`, is a Mihlin
bound of `m • id_Y` on every fibre `Y`, at every exponent `1 ≤ q`: a Rademacher bound of a family
of scalar operators on a nonzero fibre bounds the moduli of the scalars, and on every fibre
scalars of modulus at most `C` have Rademacher bound `C` by the contraction principle.

## Main declarations

* `TauCeti.mihlinRegularSet`: the points of the open Whitney cubes off their cuts.
* `TauCeti.IsMihlinFamily`: a family of piecewise mixed coordinate derivatives with Rademacher
  bounds on dyadic orbits.
* `TauCeti.MihlinBound`: the isotropic Mihlin bound of an operator-valued symbol.
* `TauCeti.isOpen_mihlinRegularSet`, `TauCeti.ae_mem_mihlinRegularSet`: the regular set is open
  and, in positive dimension, has full measure.
* `TauCeti.IsMihlinFamily.isFourierSymbol`: for `0 < p`, the order-zero member of a Mihlin family
  is a Fourier symbol.
* `TauCeti.MihlinBound.of_isMihlinFamily`: a Mihlin bound from a Mihlin family and continuity on
  the open Whitney cubes, for `0 < p`.
* `TauCeti.MihlinBound.add`, `TauCeti.MihlinBound.smul`, `TauCeti.MihlinBound.comp`: closure
  under sums, complex multiples and pointwise composition.
* `TauCeti.IsMihlinFamily.comp`: the mixed-derivative Leibniz family for operator composition.
* `TauCeti.MihlinBound.comp_two_zpow_mul_mul`, `TauCeti.mihlinBound_comp_two_zpow_mul_mul_iff`:
  invariance under dyadic dilations and coordinate reflections.
* `TauCeti.mihlinBound_of_sign_eq`, `TauCeti.mihlinBound_const`: symbols which only depend on the
  signs of the coordinates, in particular constant symbols.
* `TauCeti.MihlinBound.smul_id`: scalar symbols keep their Mihlin bounds on every fibre.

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

/-- The points of an open Whitney cube with no coordinate on a cut of the cube are regular. -/
theorem toLp_mem_mihlinRegularSet {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
    {k : ℤ} {s : ι → Fin 4} (hs : s ∈ dyadicWhitneyShapes) {x : ι → ℝ}
    (hx : x ∈ univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)) :
    WithLp.toLp 2 x ∈ mihlinRegularSet cuts :=
  mem_mihlinRegularSet.2 ⟨k, s, hs, by
    rw [interior_dyadicCube]
    exact fun i hi ↦ (hx i hi).1, fun i ↦ by simpa using (hx i (mem_univ i)).2⟩

/-- More cuts leave fewer regular points. -/
theorem mihlinRegularSet_anti : Antitone (mihlinRegularSet (ι := ι)) := by
  rintro cuts cuts' h ξ ⟨k, s, hs, hξ, hcut⟩
  exact ⟨k, s, hs, hξ, fun i hi ↦ hcut i (h k s i hi)⟩

/-- No coordinate of a regular point vanishes. -/
theorem apply_ne_zero_of_mem_mihlinRegularSet {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
    {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ mihlinRegularSet cuts) (i : ι) : ξ i ≠ 0 := by
  obtain ⟨k, s, -, hint, -⟩ := hξ
  exact apply_ne_zero_of_mem_interior_dyadicCube hint i

/-- A regular frequency is nonzero, including when the coordinate type is empty. -/
theorem ne_zero_of_mem_mihlinRegularSet {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
    {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ mihlinRegularSet cuts) : ξ ≠ 0 := by
  obtain ⟨k, s, hs, -, -⟩ := mem_mihlinRegularSet.mp hξ
  obtain ⟨i, -⟩ := mem_dyadicWhitneyShapes.mp hs
  intro hzero
  exact apply_ne_zero_of_mem_mihlinRegularSet hξ i (by simp [hzero])

omit [Fintype ι] [DecidableEq ι] in
/-- The points of one open Whitney cube none of whose coordinates is a cut of that cube form an
open set. -/
theorem isOpen_setOf_mem_interior_and_forall_notMem [Finite ι] (k : ℤ) (s : ι → Fin 4)
    (cuts : ι → Finset ℝ) :
    IsOpen {ξ : EuclideanSpace ℝ ι |
      WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) ∧ ∀ i, ξ i ∉ cuts i} := by
  simp only [ofPred_and, ofPred_forall]
  exact (isOpen_interior.preimage (PiLp.continuous_ofLp 2 _)).inter
    (isOpen_iInter_of_finite fun i ↦ (cuts i).finite_toSet.isClosed.isOpen_compl.preimage
      (f := fun ξ : EuclideanSpace ℝ ι ↦ ξ i) (PiLp.continuous_apply 2 _ i))

/-- The regular set is open. -/
theorem isOpen_mihlinRegularSet (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ) :
    IsOpen (mihlinRegularSet cuts) := by
  rw [isOpen_iff_mem_nhds]
  rintro ξ ⟨k, s, hs, hξ, hcut⟩
  exact mem_of_superset ((isOpen_setOf_mem_interior_and_forall_notMem k s (cuts k s)).mem_nhds
    ⟨hξ, hcut⟩) fun η hη ↦ ⟨k, s, hs, hη⟩

/-- In positive dimension almost every frequency is regular: the faces of the Whitney cubes and
the cuts lie on countably many coordinate hyperplanes. -/
theorem ae_mem_mihlinRegularSet [Nonempty ι] (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ) :
    ∀ᵐ ξ : EuclideanSpace ℝ ι, ξ ∈ mihlinRegularSet cuts := by
  have hgood : ∀ᵐ x : ι → ℝ, (∀ i (k n : ℤ), x i ≠ (n : ℝ) * 2 ^ k) ∧
      ∀ k s i (c : cuts k s i), x i ≠ c := by
    simp only [volume_pi]
    exact (ae_all_iff.2 fun i ↦ ae_all_iff.2 fun k ↦ ae_all_iff.2 fun n ↦
      Measure.ae_eval_ne _ i _).and (ae_all_iff.2 fun k ↦ ae_all_iff.2 fun s ↦
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun c ↦ Measure.ae_eval_ne _ i _)
  filter_upwards [(PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving.ae hgood]
    with ξ ⟨hdy, hcut⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hξ : WithLp.ofLp ξ ≠ 0 := fun h ↦ hdy i₀ 0 0 (by simp [h])
  obtain ⟨⟨k, s⟩, ⟨hs, hmem⟩, -⟩ := existsUnique_mem_dyadicCube_whitneyPosition_nonzero hξ
  refine ⟨k, s, hs, ?_, fun i hi ↦ hcut k s i ⟨_, hi⟩ rfl⟩
  rw [interior_dyadicCube]
  intro i _
  obtain ⟨hl, hr⟩ := (mem_dyadicCube_whitneyPosition.mp hmem) i
  have hne := hdy i k (dyadicWhitneyPosition s i)
  simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hne ⊢
  constructor
  · exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
  · linarith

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

/-- On a dyadic orbit based at a point of supremum norm at least one, replacing the norm
weight by the scale to the derivative order preserves the Rademacher bound. The scale index
map may repeat or omit scales. -/
theorem radBound_dilate {κ : Type*} (hp : 1 ≤ p) (hD : IsMihlinFamily p cuts D C)
    (A : Finset ι) {ξ : EuclideanSpace ℝ ι} (hξ : 1 ≤ ‖WithLp.ofLp ξ‖) {k : κ → ℤ}
    (hreg : ∀ j, (2 : ℝ) ^ k j • ξ ∈ mihlinRegularSet cuts) :
    RadBound p (range fun j ↦ ((2 : ℝ) ^ k j) ^ A.card • D A ((2 : ℝ) ^ k j • ξ))
      (C A) := by
  have hn : ‖WithLp.ofLp ξ‖ ≠ 0 := by linarith
  have hc : ((‖WithLp.ofLp ξ‖⁻¹ ^ A.card : ℝ) : ℂ) ∈ Metric.closedBall 0 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖WithLp.ofLp ξ‖⁻¹ ^ A.card)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hξ)
  refine ((hD.radBound A ξ).closedBall_smul hp).mono ?_ le_rfl
  rintro _ ⟨j, rfl⟩
  refine mem_smul.mpr ⟨_, hc, _, ⟨k j, hreg j, rfl⟩, ?_⟩
  have hw : ‖WithLp.ofLp ((2 : ℝ) ^ k j • ξ)‖ = (2 : ℝ) ^ k j * ‖WithLp.ofLp ξ‖ := by
    simp [norm_smul, Real.norm_of_nonneg (zpow_pos two_pos (k j)).le]
  rw [hw, Complex.coe_smul, smul_smul]
  congr 1
  rw [mul_pow, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hn, one_pow, mul_one]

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
The symbol and its derivatives may jump across the faces of the Whitney cubes; inside an open cube
`m` is continuous, and only its derivatives of positive order may jump across the cuts. -/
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

/-- The order-zero member of a Mihlin family is a Fourier symbol, for `0 < p`. -/
theorem IsMihlinFamily.isFourierSymbol {p : ℝ} {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
    {D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y} {C : Finset ι → ℝ≥0} (hp : 0 < p)
    (hD : IsMihlinFamily p cuts D C) : IsFourierSymbol volume (D ∅) := by
  -- In dimension zero the frequency space is a point. In positive dimension `D ∅` is bounded by
  -- the order-zero Rademacher bound and continuous on the regular set, which is open and has
  -- full measure.
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 (ξ : EuclideanSpace ℝ ι) : ξ = 0 := by
      ext i
      exact isEmptyElim i
    rw [show D ∅ = fun _ ↦ D ∅ 0 from funext fun ξ ↦ by rw [h0 ξ]]
    exact (D ∅ 0).isFourierSymbol_const volume
  have hR := ae_mem_mihlinRegularSet (ι := ι) cuts
  refine isFourierSymbol_iff.mpr ⟨⟨C ∅, hR.mono fun ξ hξ ↦
    (hD.radBound ∅ ξ).norm_le hp ⟨0, by simpa using hξ, by simp⟩⟩, fun x ↦ ?_⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hR]
  exact ((hD.continuousOn ∅).clm_apply continuousOn_const).aestronglyMeasurable
    (isOpen_mihlinRegularSet cuts).measurableSet

/-- For `0 < p`, a symbol continuous on each open Whitney cube which is the order-zero member of a
Mihlin family has the Mihlin bound given by the sum of the Rademacher bounds of the family; the
Fourier symbol condition is automatic (`TauCeti.IsMihlinFamily.isFourierSymbol`). -/
theorem MihlinBound.of_isMihlinFamily {p : ℝ}
    {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ} {D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {C : Finset ι → ℝ≥0} {m : EuclideanSpace ℝ ι → X →L[ℂ] Y} {B : ℝ≥0} (hp : 0 < p)
    (hm : ∀ k, ∀ s ∈ dyadicWhitneyShapes,
      ContinuousOn m (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    (hD : IsMihlinFamily p cuts D C) (hDm : D ∅ = m) (hC : ∑ A, C A ≤ B) :
    MihlinBound p m B :=
  ⟨hDm ▸ hD.isFourierSymbol hp, hm, cuts, D, C, hDm, hC, hD⟩

/-! ### Pointwise operator composition -/

section Composition

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {p : ℝ} {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
  {D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y}
  {E : Finset ι → EuclideanSpace ℝ ι → Y →L[ℂ] Z}
  {C K : Finset ι → ℝ≥0}

private theorem hasDerivAt_mihlin_comp (hE : IsMihlinFamily p cuts E K)
    (hD : IsMihlinFamily p cuts D C) (A : Finset ι) (i : ι) (hi : i ∉ A)
    (ξ : EuclideanSpace ℝ ι) (hξ : ξ ∈ mihlinRegularSet cuts) :
    HasDerivAt (fun t : ℝ ↦ ∑ S ∈ A.powerset,
      (E S (ξ + t • EuclideanSpace.single i 1)).comp
        (D (A \ S) (ξ + t • EuclideanSpace.single i 1)))
      (∑ S ∈ (insert i A).powerset, (E S ξ).comp (D (insert i A \ S) ξ)) 0 := by
  have hterm (S : Finset ι) (hS : S ∈ A.powerset) :
      HasDerivAt (fun t : ℝ ↦ (E S (ξ + t • EuclideanSpace.single i 1)).comp
        (D (A \ S) (ξ + t • EuclideanSpace.single i 1)))
        ((E S ξ).comp (D (insert i (A \ S)) ξ) +
          (E (insert i S) ξ).comp (D (A \ S) ξ)) 0 := by
    -- Composition is complex bilinear; the coordinate curve has a real parameter.
    simpa only [zero_smul, add_zero, ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.compL_apply] using
      ((ContinuousLinearMap.compL ℂ X Y Z).bilinearRestrictScalars ℝ ℝ).hasDerivAt_of_bilinear
      (fun _ ↦ hE.hasDerivAt S i (fun h ↦ hi (Finset.mem_powerset.mp hS h)) ξ hξ)
      (fun _ ↦ hD.hasDerivAt (A \ S) i (fun h ↦ hi (Finset.mem_sdiff.mp h).1) ξ hξ)
  have hsum : (∑ S ∈ (insert i A).powerset, (E S ξ).comp (D (insert i A \ S) ξ)) =
      ∑ S ∈ A.powerset, ((E S ξ).comp (D (insert i (A \ S)) ξ) +
        (E (insert i S) ξ).comp (D (A \ S) ξ)) := by
    rw [Finset.sum_powerset_insert hi, Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.insert_sdiff_of_notMem _ (fun h ↦ hi (Finset.mem_powerset.mp hS h))]
    · apply Finset.sum_congr rfl
      intro S _
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi]
  rw [hsum]
  exact HasDerivAt.fun_sum hterm

private theorem radBound_mihlin_comp (hp : 1 ≤ p) (hE : IsMihlinFamily p cuts E K)
    (hD : IsMihlinFamily p cuts D C) (A : Finset ι) (ξ : EuclideanSpace ℝ ι) :
    RadBound p {T | ∃ k : ℤ, (2 : ℝ) ^ k • ξ ∈ mihlinRegularSet cuts ∧
      T = ‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ ^ A.card •
        ∑ S ∈ A.powerset, (E S ((2 : ℝ) ^ k • ξ)).comp
          (D (A \ S) ((2 : ℝ) ^ k • ξ))}
      (∑ S ∈ A.powerset, K S * C (A \ S)) := by
  let family (S : Finset ι) := {T | ∃ k : ℤ,
    (2 : ℝ) ^ k • ξ ∈ mihlinRegularSet cuts ∧
      T = ‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ ^ A.card •
        (E S ((2 : ℝ) ^ k • ξ)).comp (D (A \ S) ((2 : ℝ) ^ k • ξ))}
  have hfamily (S : Finset ι) (hS : S ∈ A.powerset) :
      RadBound p (family S) (K S * C (A \ S)) := by
    refine ((hE.radBound S ξ).comp (hD.radBound (A \ S) ξ)).mono ?_ le_rfl
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨_, ⟨k, hk, rfl⟩, _, ⟨k, hk, rfl⟩, ?_⟩
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, ← pow_add,
      add_comm, Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hS)]
  refine (RadBound.finsetSum hp A.powerset hfamily).mono ?_ le_rfl
  rintro _ ⟨k, hk, rfl⟩
  rw [Finset.smul_sum]
  exact Set.finsetSum_mem_finsetSum _ family _ fun S _ ↦ ⟨k, hk, rfl⟩

/-- For `1 ≤ p`, the Leibniz family for pointwise operator composition of two Mihlin families
with the same coordinate cuts is a Mihlin family with those cuts. Each mixed derivative has
the sum of the products of the bounds over complementary coordinate sets. -/
theorem IsMihlinFamily.comp (hp : 1 ≤ p) (hE : IsMihlinFamily p cuts E K)
    (hD : IsMihlinFamily p cuts D C) :
    IsMihlinFamily p cuts
      (fun A ξ ↦ ∑ S ∈ A.powerset, (E S ξ).comp (D (A \ S) ξ))
      (fun A ↦ ∑ S ∈ A.powerset, K S * C (A \ S)) where
  continuousOn A := continuousOn_finsetSum _ fun S _ ↦
    (hE.continuousOn S).clm_comp (hD.continuousOn (A \ S))
  hasDerivAt := hasDerivAt_mihlin_comp hE hD
  radBound := radBound_mihlin_comp hp hE hD

/-- For `1 ≤ p`, the pointwise composition of composable operator-valued symbols with Mihlin
bounds `B₂` and `B₁` has Mihlin bound `B₂ * B₁`. The symbols may have different coordinate cuts. -/
theorem MihlinBound.comp {m : EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {n : EuclideanSpace ℝ ι → Y →L[ℂ] Z} {B₁ B₂ : ℝ≥0} (hp : 1 ≤ p)
    (hn : MihlinBound p n B₂) (hm : MihlinBound p m B₁) :
    MihlinBound p (fun ξ ↦ (n ξ).comp (m ξ)) (B₂ * B₁) := by
  obtain ⟨cutsE, E, K, hE, hK, hfE⟩ := hn.exists_isMihlinFamily
  obtain ⟨cutsD, D, C, hD, hC, hfD⟩ := hm.exists_isMihlinFamily
  refine ⟨hn.isFourierSymbol.comp hm.isFourierSymbol,
    fun k s hs ↦ (hn.continuousOn k s hs).clm_comp (hm.continuousOn k s hs),
    cutsE ⊔ cutsD, _, _, by simp [hE, hD], ?_,
    (hfE.mono le_sup_left le_rfl).comp hp (hfD.mono le_sup_right le_rfl)⟩
  -- The Leibniz terms are indexed by disjoint pairs, a subset of all pairs of coordinate sets.
  calc
    ∑ A, ∑ S ∈ A.powerset, K S * C (A \ S) ≤ (∑ S, K S) * ∑ T, C T := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
      apply Finset.sum_le_sum_of_injOn (fun a ↦ (a.2, a.1 \ a.2))
      · intro a ha b hb hab
        obtain ⟨hS, hT⟩ := Prod.mk.inj hab
        have ha' := Finset.mem_powerset.mp (Finset.mem_sigma.mp ha).2
        have hb' := Finset.mem_powerset.mp (Finset.mem_sigma.mp hb).2
        have hA : a.1 = b.1 := by
          calc
            a.1 = a.2 ∪ (a.1 \ a.2) := (Finset.union_sdiff_of_subset ha').symm
            _ = b.2 ∪ (b.1 \ b.2) := congrArg₂ (· ∪ ·) hS hT
            _ = b.1 := Finset.union_sdiff_of_subset hb'
        exact Sigma.ext hA (by simpa using hS)
      · simp
      · intro _ _
        exact le_rfl
      · intro _ _ _
        exact zero_le
    _ ≤ B₂ * B₁ := mul_le_mul' hK hC

/-- Multiplication by the `a`-th power of a scalar symbol of Mihlin bound `K` multiplies
an operator-valued Mihlin bound `B` by at most `K ^ a`. The scalar symbol acts on the output
fibre, so no relation between the input and output spaces is required. -/
theorem MihlinBound.pow_smul {m : EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {q : EuclideanSpace ℝ ι → ℂ} {B K : ℝ≥0} (hp : 1 ≤ p)
    (hm : MihlinBound p m B)
    (hq : MihlinBound p (fun ξ ↦ q ξ • ContinuousLinearMap.id ℂ Y) K) (a : ℕ) :
    MihlinBound p (fun ξ ↦ q ξ ^ a • m ξ) (K ^ a * B) := by
  induction a with
  | zero => simpa only [pow_zero, one_smul, one_mul] using hm
  | succ a ih =>
    simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      smul_smul, pow_succ', mul_assoc] using hq.comp hp ih

end Composition

/-! ### Sign and constant symbols -/

/-- **Sign symbols.** A symbol which, at the points with nonzero coordinates, only depends on the
signs of the coordinates and is bounded by `B`, such as a tensor product of directional Hilbert
transform symbols `-i sgn ξᵢ`, has Mihlin bound `B`: its mixed derivatives vanish at the regular
points, and each of its dyadic orbits consists of a single operator. -/
theorem mihlinBound_of_sign_eq {p : ℝ} {m : EuclideanSpace ℝ ι → X →L[ℂ] Y} {B : ℝ≥0}
    (hm : ∀ ξ η : EuclideanSpace ℝ ι, (∀ i, ξ i ≠ 0) →
      (∀ i, SignType.sign (ξ i) = SignType.sign (η i)) → m ξ = m η)
    (hB : ∀ ξ : EuclideanSpace ℝ ι, (∀ i, ξ i ≠ 0) → ‖m ξ‖ ≤ B) : MihlinBound p m B := by
  -- Near points with nonzero coordinates the signs, hence `m`, are locally constant, so `m` is
  -- continuous on the open conull set of such points, which contains every regular set.
  have hloc {ξ : EuclideanSpace ℝ ι} (hξ : ∀ i, ξ i ≠ 0) : m =ᶠ[𝓝 ξ] fun _ ↦ m ξ := by
    have hi (i : ι) : ∀ᶠ η in 𝓝 ξ, SignType.sign (η i) = SignType.sign (ξ i) :=
      ((continuousAt_sign_of_ne_zero (hξ i)).comp (f := fun η : EuclideanSpace ℝ ι ↦ η i)
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt).eventually (p := (· = _))
          (by simp [nhds_discrete])
    filter_upwards [eventually_all.2 hi] with η hη using (hm ξ η hξ fun i ↦ (hη i).symm).symm
  have hU : IsOpen {ξ : EuclideanSpace ℝ ι | ∀ i, ξ i ≠ 0} := isOpen_iff_mem_nhds.2
    fun ξ hξ ↦ eventually_all.2 fun i ↦
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.eventually_ne (hξ i)
  have hcont : ContinuousOn m {ξ | ∀ i, ξ i ≠ 0} := fun ξ hξ ↦
    (continuousAt_const.congr (hloc hξ).symm).continuousWithinAt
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
    · exact (hasDerivAt_const (0 : ℝ) (m ξ)).congr_of_eventuallyEq <|
        (by fun_prop : Continuous fun t : ℝ ↦ ξ + t • EuclideanSpace.single i (1 : ℝ)).tendsto'
          0 ξ (by simp) |>.eventually (hloc (hreg _ hξ))
    · exact hasDerivAt_const _ _
  · -- Each dyadic orbit is `{m ξ}` at order zero and `{0}` at positive orders; it is empty
    -- unless `ξ` has nonzero coordinates.
    have hsign (k : ℤ) (i : ι) : SignType.sign (ξ i) = SignType.sign (((2 : ℝ) ^ k • ξ) i) := by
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

/-! ### Scalar symbols on other fibres -/

/-- **Scalar symbols on other fibres.** If a scalar symbol `m • id_X` on a nonzero fibre `X` has
Mihlin bound `B` at an exponent `0 < p`, then `m • id_Y` has Mihlin bound `B` at every exponent
`1 ≤ q` on every complex normed fibre `Y`. In particular a Mihlin bound of a scalar symbol on `ℂ`
holds on every fibre. -/
theorem MihlinBound.smul_id [Nontrivial X] {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    {m : EuclideanSpace ℝ ι → ℂ} {B : ℝ≥0}
    (hm : MihlinBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) B) :
    MihlinBound q (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ Y) B := by
  obtain ⟨cuts, D, C, hD, hC, hf⟩ := hm.exists_isMihlinFamily
  -- A contraction `L` with `L (c • id_X) = c • id_Y`: read off `c` by a norming functional `Λ`
  -- of `id_X`, then multiply `id_Y` by it.
  obtain ⟨Λ, hΛn, hΛ1⟩ := exists_dual_vector'' ℂ (ContinuousLinearMap.id ℂ X)
  rw [ContinuousLinearMap.norm_id, RCLike.ofReal_one] at hΛ1
  have hΛ (T : X →L[ℂ] X) : ‖Λ T‖ ≤ ‖T‖ :=
    (Λ.le_of_opNorm_le hΛn T).trans_eq (one_mul _)
  let L : (X →L[ℂ] X) →L[ℂ] Y →L[ℂ] Y :=
    (ContinuousLinearMap.toSpanSingleton ℂ (ContinuousLinearMap.id ℂ Y)).comp Λ
  have hL (c : ℂ) : L (c • ContinuousLinearMap.id ℂ X) = c • ContinuousLinearMap.id ℂ Y := by
    simp [L, hΛ1]
  have hmL : (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ Y) =
      fun ξ ↦ L (m ξ • ContinuousLinearMap.id ℂ X) := funext fun ξ ↦ (hL (m ξ)).symm
  refine ⟨hm.isFourierSymbol.smul_id, fun k s hs ↦ ?_, cuts, fun A ξ ↦ L (D A ξ), C,
    by simp only [hD, hmL], hC, ⟨fun A ↦ L.continuous.comp_continuousOn (hf.continuousOn A),
      fun A i hi ξ hξ ↦
        (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf.hasDerivAt A i hi ξ hξ),
      fun A ξ ↦ ?_⟩⟩
  · rw [hmL]
    exact L.continuous.comp_continuousOn (hm.continuousOn k s hs)
  -- Each weighted derivative on `Y` is `c • id_Y` with `‖c‖` at most the norm of the
  -- corresponding member of the family on `X`, hence at most its Rademacher bound.
  refine (radBound_closedBall_smul_singleton hq (C A) (ContinuousLinearMap.id ℂ Y)).mono ?_
    (mul_le_of_le_one_right zero_le ContinuousLinearMap.norm_id_le)
  rintro _ ⟨k, hk, rfl⟩
  set S := ‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ ^ A.card • D A ((2 : ℝ) ^ k • ξ)
  have hS : ‖S‖ ≤ C A := (hf.radBound A ξ).norm_le hp ⟨k, hk, rfl⟩
  refine Set.mem_smul.2 ⟨Λ S, mem_closedBall_zero_iff.2 ((hΛ S).trans hS), _, rfl, ?_⟩
  simp only [S, L, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_assoc]

/-! ### Dyadic dilations and coordinate reflections -/

section ChangeOfCoordinates

variable {σ : ι → ℝ} {j : ℤ}

omit [Fintype ι] [DecidableEq ι] in
/-- The scale factors `2 ^ j σᵢ` of the dilation-reflection do not vanish. -/
private theorem two_zpow_mul_ne_zero (hσ : ∀ i, |σ i| = 1) (i : ι) : (2 : ℝ) ^ j * σ i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero j two_ne_zero) (abs_ne_zero.mp ((hσ i).symm ▸ one_ne_zero))

/-- The cuts of the Whitney cubes for a symbol precomposed with `ξ ↦ (2 ^ j σᵢ ξᵢ)ᵢ`: the
preimages of the cuts of the image cubes. -/
private def reflectCuts (σ : ι → ℝ) (j : ℤ) (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ) :
    ℤ → (ι → Fin 4) → ι → Finset ℝ :=
  fun k s i ↦
    (cuts (k + j) (reflectDyadicWhitneyShape σ s) i).image fun t ↦ t / ((2 : ℝ) ^ j * σ i)

private theorem mem_mihlinRegularSet_two_zpow_mul_mul (hσ : ∀ i, |σ i| = 1)
    {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ} {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ mihlinRegularSet (reflectCuts σ j cuts)) :
    WithLp.toLp 2 (fun i ↦ (2 : ℝ) ^ j * σ i * ξ i) ∈ mihlinRegularSet cuts := by
  obtain ⟨k, s, hs, hint, hcut⟩ := hξ
  refine ⟨k + j, reflectDyadicWhitneyShape σ s,
    reflectDyadicWhitneyShape_mem_dyadicWhitneyShapes σ hs,
    mem_interior_dyadicCube_reflectDyadicWhitneyShape hσ j hint,
    fun i hi ↦ hcut i (Finset.mem_image.mpr ⟨_, hi, ?_⟩)⟩
  simp [mul_div_cancel_left₀ _ (two_zpow_mul_ne_zero hσ i)]

/-- A Mihlin family precomposed with `L ξ = (2 ^ j σᵢ ξᵢ)ᵢ` and multiplied by the chain-rule
factors `∏_{i ∈ A} 2 ^ j σᵢ` is a Mihlin family for the preimage cuts, with the same bounds. -/
private theorem IsMihlinFamily.comp_two_zpow_mul_mul {p : ℝ}
    {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ} {D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y}
    {C : Finset ι → ℝ≥0} (hf : IsMihlinFamily p cuts D C) (hσ : ∀ i, |σ i| = 1) :
    IsMihlinFamily p (reflectCuts σ j cuts) (fun A ξ ↦ (∏ i ∈ A, (2 : ℝ) ^ j * σ i) •
      D A (WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * ξ i)) C := by
  set L : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun ξ ↦ WithLp.toLp 2 fun i ↦ (2 : ℝ) ^ j * σ i * ξ i with hL
  have hreg {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ mihlinRegularSet (reflectCuts σ j cuts)) :
      L ξ ∈ mihlinRegularSet cuts :=
    mem_mihlinRegularSet_two_zpow_mul_mul hσ hξ
  have hLsmul (r : ℝ) (ξ : EuclideanSpace ℝ ι) : L (r • ξ) = r • L ξ := by
    ext; simp only [hL, PiLp.smul_apply, smul_eq_mul]; ring
  -- `set` cannot abstract `L` inside the applied lambda of the goal, so fold it in by
  -- definitional unfolding: the restated goal is the original one with `L ξ` beta-reduced.
  suffices IsMihlinFamily p (reflectCuts σ j cuts)
      (fun A ξ ↦ (∏ i ∈ A, (2 : ℝ) ^ j * σ i) • D A (L ξ)) C from this
  refine ⟨fun A ↦ ?_, fun A i hi ξ hξ ↦ ?_, fun A ξ ↦ ?_⟩
  · exact (continuousOn_const (c := ∏ i ∈ A, (2 : ℝ) ^ j * σ i)).smul
      ((hf.continuousOn A).comp (by fun_prop : Continuous L).continuousOn fun _ ↦ hreg)
  · -- Chain rule along the coordinate line, which `L` maps to a rescaled coordinate line.
    have hD : HasDerivAt (fun t : ℝ ↦ D A (L ξ + t • EuclideanSpace.single i 1))
        (D (insert i A) (L ξ)) ((fun t : ℝ ↦ (2 : ℝ) ^ j * σ i * t) 0) := by
      simpa using hf.hasDerivAt A i hi (L ξ) (hreg hξ)
    have h := (hD.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul ((2 : ℝ) ^ j * σ i))).const_smul
      (∏ l ∈ A, (2 : ℝ) ^ j * σ l)
    simp only [mul_one] at h
    have hline (t : ℝ) : L (ξ + t • EuclideanSpace.single i 1) =
        L ξ + ((2 : ℝ) ^ j * σ i * t) • EuclideanSpace.single i 1 := by
      ext l; by_cases hl : l = i <;> simp [hL, hl, mul_add]
    convert h using 1
    · ext1 t
      simp [hline]
    · rw [Finset.prod_insert hi, mul_comm, mul_smul]
  · -- Up to the sign `∏ σᵢ`, the weighted orbit of `ξ` is the weighted orbit of `L ξ`.
    refine ((hf.radBound A (L ξ)).smul ((∏ i ∈ A, σ i : ℝ) : ℂ)).mono ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨_, ⟨k, by simpa [hLsmul] using hreg hk, rfl⟩, ?_⟩
      have hnorm : ‖WithLp.ofLp (L ((2 : ℝ) ^ k • ξ))‖ =
          (2 : ℝ) ^ j * ‖WithLp.ofLp ((2 : ℝ) ^ k • ξ)‖ := by
        rw [show WithLp.ofLp (L ((2 : ℝ) ^ k • ξ)) =
            (2 : ℝ) ^ j • (σ * WithLp.ofLp ((2 : ℝ) ^ k • ξ)) by ext; simp [hL]; ring,
          norm_smul, Pi.norm_mul_of_forall_norm_eq_one (by simpa [Real.norm_eq_abs] using hσ),
          Real.norm_of_nonneg (zpow_pos two_pos j).le]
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
    (hm.continuousOn (k + j) _ (reflectDyadicWhitneyShape_mem_dyadicWhitneyShapes σ hs)).comp
      (by fun_prop) fun ξ hξ ↦ mem_interior_dyadicCube_reflectDyadicWhitneyShape hσ j hξ,
    reflectCuts σ j cuts, _, C, by simp [hD], hC, hf.comp_two_zpow_mul_mul hσ⟩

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
  linear_combination (-(σ i * σ i) * ξ i) * h2 -
    ξ i * mul_self_eq_one_iff.mpr ((abs_eq zero_le_one).mp (hσ i))

end ChangeOfCoordinates

end TauCeti
