/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.Topology.Algebra.Group.Height
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Constant terms along a subgroup

Let `Γ` and `N` be subgroups of a topological group `𝒢`, with `Γ ∩ N` discrete and cocompact in the
locally compact group `N`. The *constant term* of a left `Γ`-invariant function `f` on `𝒢` along `N`
is the mean of `f` over the compact space `(Γ ∩ N) \ N`,

  `f_N(g) = ∫_{(Γ ∩ N) \ N} f(n g) dn`,

for the invariant measure of total mass one. For `𝒢 = G(𝔸_F)`, `Γ = G(F)` and `N = N_P(𝔸_F)` the
adelic points of the unipotent radical of a rational parabolic subgroup `P`, this is the constant
term of an automorphic form along `P`, and a form is cuspidal when all of these vanish for proper
`P`. For a Fuchsian group `Γ` in `SL₂(ℝ)` and the group `N` of unipotent elements fixing a cusp of
`Γ`, it is the zeroth Fourier coefficient there.

The definition `Subgroup.constantTerm` averages against the orbit cutoff measure of `Γ ∩ N` for a
Haar measure of `N`. It does not depend on the Haar measure (`Subgroup.constantTerm_eq_average`),
and for Borel measurable left `Γ`-invariant `f` it is the average over any fundamental domain
(`Subgroup.constantTerm_eq_setAverage`). It can also be written as an integral against a compactly
supported probability measure on `N`, the same for all `f`
(`Subgroup.exists_isProbabilityMeasure_constantTerm_eq_integral`); regularity and growth of `f` pass
to the constant term through this formula. A bound of `f` by a power of a height passes to the
constant term without any measurability, since `f` takes on `N g` only the values that it takes on
`C g` for a fixed compact subset `C` of `N`
(`Subgroup.exists_isCompact_forall_exists_apply_mul_eq`).

## Main results

* `Subgroup.constantTerm`: the constant term of `f` along `N`.
* `Subgroup.constantTerm_comp_mul_right`: it commutes with right translation.
* `Subgroup.constantTerm_smul_of_mul_left`: it commutes with multiplication by a left `N`-invariant
  scalar function.
* `Subgroup.constantTerm_congr_subgroupOf`: it depends on `Γ` only through `Γ ∩ N`.
* `Subgroup.constantTerm_mul_left`: it is left `N`-invariant.
* `Subgroup.constantTerm_mul_left_eq_constantTerm_comp_mul_left`: for `γ` normalising `Γ`, the
  constant term of `f` along `γ N γ⁻¹` at `γ g` is that of `x ↦ f (γ x)` along `N` at `g`.
* `Subgroup.constantTerm_mul_left_of_map_conj_eq`: if moreover `f` is left invariant under `γ`, the
  constant term along `γ N γ⁻¹` at `γ g` is the constant term along `N` at `g`. So the constant term
  along `N` is left invariant under the elements normalising `Γ` and `N` under which `f` is
  (`Subgroup.constantTerm_mul_left_of_mem_normalizer`); for a parabolic subgroup `P` and an
  automorphic form `f` these include the rational points of `P`.
* `Subgroup.constantTerm_mul_left_of_mem_sup`: both invariances together.
* `Subgroup.constantTerm_eq_of_continuousMulEquiv`: transport along an isomorphism `N ≃ₜ* N'`, for
  subgroups of possibly different groups. In particular the constant term along `N` can be computed
  in any subgroup containing `N` (`Subgroup.constantTerm_subgroupOf`).
* `Subgroup.constantTerm_constantTerm`: taking the constant term is idempotent.
* `Subgroup.constantTerm_eq_self`: a left `N`-invariant function is its own constant term. In
  particular the constant term along the trivial subgroup is the identity
  (`Subgroup.constantTerm_bot`).
* `Subgroup.integrable_cutoffMeasure_subgroupOf`: for continuous `f`, the function `n ↦ f(n g)` is
  integrable over the compact space `(Γ ∩ N) \ N`.
* `Subgroup.continuous_constantTerm`, `TauCeti.HasModerateGrowth.constantTerm`: the constant term is
  continuous, and has moderate growth if `f` does.
* `TauCeti.GroupHeight.exists_forall_norm_constantTerm_le`: if `f` is bounded by a multiple of a
  real power of a height, so is its constant term, with the same exponent.
* `Subgroup.norm_constantTerm_sub_le`: a bound for `f(n g) - v` for all `n ∈ N` bounds the distance
  of the constant term at `g` to `v`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definition 6.13.
-/

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace Subgroup

variable {𝒢 V : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (Γ N : Subgroup 𝒢) [LocallyCompactSpace N]

/-- The **constant term** of `f` along `N`: the mean of `n ↦ f (n * g)` over `(Γ ∩ N) \ N`. It has
this meaning when `Γ ∩ N` is discrete and cocompact in `N` and `f` is continuous and left invariant
under `Γ`. The Haar measure of `N` used here does not matter, see
`Subgroup.constantTerm_eq_average`. -/
def constantTerm (f : 𝒢 → V) (g : 𝒢) : V :=
  letI : MeasurableSpace N := borel N
  haveI : BorelSpace N := ⟨rfl⟩
  ⨍ n : N, f (n * g) ∂(Γ.subgroupOf N).cutoffMeasure haar

/-- The constant term as an average for the chosen Haar measure of `N`. -/
theorem constantTerm_def [mN : MeasurableSpace N] [BorelSpace N] (f : 𝒢 → V) (g : 𝒢) :
    Γ.constantTerm N f g = ⨍ n : N, f (n * g) ∂(Γ.subgroupOf N).cutoffMeasure haar := by
  obtain rfl : mN = borel N := BorelSpace.measurable_eq
  rfl

/-- The constant term can be computed with any Haar measure on `N`. -/
theorem constantTerm_eq_average [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [μ.IsHaarMeasure] (f : 𝒢 → V) (g : 𝒢) :
    Γ.constantTerm N f g = ⨍ n : N, f (n * g) ∂(Γ.subgroupOf N).cutoffMeasure μ := by
  have h : (haar : Measure N) = (haarScalarFactor haar μ : ℝ≥0∞) • μ :=
    (isMulLeftInvariant_eq_smul haar μ).trans (ENNReal.smul_def _ _)
  rw [constantTerm_def, h, Subgroup.cutoffMeasure, Measure.cutoffMeasure_smul,
    TauCeti.average_smul_measure
      (ENNReal.coe_ne_zero.mpr (haarScalarFactor_pos_of_isHaarMeasure haar μ).ne')
      ENNReal.coe_ne_top]

/-! ### Formal properties -/

variable {Γ N} in
/-- A bound for `f` on the coset `N g` bounds the constant term at `g`. -/
theorem norm_constantTerm_le {f : 𝒢 → V} {g : 𝒢} {c : ℝ} (h : ∀ n ∈ N, ‖f (n * g)‖ ≤ c) :
    ‖Γ.constantTerm N f g‖ ≤ c := by
  borelize ↥N
  rw [constantTerm_def, ← Measure.restrict_univ (μ := (Γ.subgroupOf N).cutoffMeasure haar)]
  exact TauCeti.norm_setAverage_le_of_norm_le_const ((norm_nonneg _).trans (h 1 N.one_mem))
    fun n _ ↦ h n n.property

@[simp]
theorem constantTerm_zero : Γ.constantTerm N (0 : 𝒢 → V) = 0 := by
  ext g
  simp [constantTerm]

/-- The constant term commutes with multiplication by a left `N`-invariant scalar function. -/
theorem constantTerm_smul_of_mul_left {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] {a : 𝒢 → 𝕜}
    (ha : ∀ n ∈ N, ∀ x, a (n * x) = a x) (f : 𝒢 → V) :
    Γ.constantTerm N (fun x ↦ a x • f x) = fun g ↦ a g • Γ.constantTerm N f g := by
  have : SMulCommClass ℝ 𝕜 V := (ContinuousConstSMul.smulCommClass_real 𝕜 V).symm
  ext g
  simp only [constantTerm, ha _ (Subtype.property _), average_eq', integral_smul]

@[simp]
theorem constantTerm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] (c : 𝕜) (f : 𝒢 → V) :
    Γ.constantTerm N (c • f) = c • Γ.constantTerm N f := by
  simpa only [Pi.smul_def] using
    constantTerm_smul_of_mul_left Γ N (a := fun _ ↦ c) (fun _ _ _ ↦ rfl) f

/-- The constant term along `N` depends on `Γ` only through `Γ ∩ N`. -/
theorem constantTerm_congr_subgroupOf {Γ' : Subgroup 𝒢} (h : Γ.subgroupOf N = Γ'.subgroupOf N)
    (f : 𝒢 → V) : Γ.constantTerm N f = Γ'.constantTerm N f := by
  ext g
  simp only [constantTerm, h]

@[simp]
theorem constantTerm_neg (f : 𝒢 → V) : Γ.constantTerm N (-f) = -Γ.constantTerm N f := by
  ext g
  simp [constantTerm]

/-- The constant term commutes with right translation. -/
theorem constantTerm_comp_mul_right (f : 𝒢 → V) (y : 𝒢) :
    Γ.constantTerm N (fun x ↦ f (x * y)) = fun g ↦ Γ.constantTerm N f (g * y) := by
  ext g
  simp only [constantTerm, mul_assoc]

omit [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace N] in
variable {Γ N} in
/-- If `f` is left invariant under `Γ ∩ N`, then so is `n ↦ f (n * g)` on `N`. -/
theorem apply_coe_mul_mul {W : Type*} {f : 𝒢 → W} (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x)
    (g : 𝒢) {γ : N} (hγ : γ ∈ Γ.subgroupOf N) (n : N) : f ((γ * n : N) * g) = f (n * g) := by
  rw [coe_mul, mul_assoc]
  exact hinv γ ⟨mem_subgroupOf.mp hγ, γ.property⟩ _

omit [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace N] in
variable {Γ N} in
/-- `Subgroup.apply_coe_mul_mul` for the action of `Γ ∩ N` on `N`. -/
private theorem apply_smul_coe_mul {W : Type*} {f : 𝒢 → W}
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (g : 𝒢) (γ : Γ.subgroupOf N) (n : N) :
    f ((γ • n : N) * g) = f (n * g) := by
  rw [Subgroup.smul_def, smul_eq_mul]
  exact apply_coe_mul_mul hinv g γ.property n

section Discrete

variable [SecondCountableTopology N] [T2Space N] [DiscreteTopology (Γ.subgroupOf N)]

/-! ### Fundamental domains and transport of structure -/

variable {Γ N} in
/-- The constant term of a Borel measurable left `Γ ∩ N`-invariant function is its average over any
fundamental domain for `Γ ∩ N` in `N`. -/
theorem constantTerm_eq_setAverage [MeasurableSpace N] [BorelSpace N] {μ : Measure N}
    [μ.IsHaarMeasure] {D : Set N} (hD : IsFundamentalDomain (Γ.subgroupOf N) D μ) {f : 𝒢 → V}
    (hf : Measurable[borel 𝒢, borel V] f) (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N f g = ⨍ n in D, f (n * g) ∂μ := by
  borelize 𝒢 V
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  rw [constantTerm_eq_average Γ N μ]
  exact (identDistrib_cutoffMeasure_restrict hD (F := fun n : N ↦ f (n * g))
    (hf.comp (by fun_prop : Continuous fun n : N ↦ (n : 𝒢) * g).measurable)
    (apply_smul_coe_mul hinv g)).average_eq

/-- **Transport of structure along an isomorphism of `N`.** Let `φ : N ≃ₜ* N'` be an isomorphism of
topological groups carrying `Γ ∩ N` onto `Γ' ∩ N'`, and let `f'` be Borel measurable and left
invariant under `Γ' ∩ N'`. If the function `n ↦ f' (n * g')` on `N'` is carried by `φ` to the
function `n ↦ f (n * g)` on `N`, the constant term of `f'` along `N'` at `g'` is the constant term
of `f` along `N` at `g`. The ambient groups of `N` and `N'` need not be isomorphic. -/
theorem constantTerm_eq_of_continuousMulEquiv {𝒢' : Type*} [Group 𝒢'] [TopologicalSpace 𝒢']
    [IsTopologicalGroup 𝒢'] {Γ' N' : Subgroup 𝒢'} [LocallyCompactSpace N'] (φ : N ≃ₜ* N')
    (hφ : ∀ n : N, (φ n : 𝒢') ∈ Γ' ↔ (n : 𝒢) ∈ Γ) {f : 𝒢 → V} {f' : 𝒢' → V}
    (hf : Measurable[borel 𝒢', borel V] f')
    (hinv : ∀ γ ∈ Γ' ⊓ N', ∀ x, f' (γ * x) = f' x) {g : 𝒢} {g' : 𝒢'}
    (h : ∀ n : N, f' (φ n * g') = f (n * g)) :
    Γ'.constantTerm N' f' g' = Γ.constantTerm N f g := by
  borelize 𝒢' ↥N ↥N' V
  have := φ.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have := φ.toHomeomorph.symm.isEmbedding.t2Space
  -- `φ` restricts to a bijection of the discrete subgroups, preserving counting measure
  let σ : Γ.subgroupOf N ≃ Γ'.subgroupOf N' :=
    φ.toEquiv.subtypeEquiv fun n ↦ (hφ n).symm
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  have : Countable (Γ'.subgroupOf N') := σ.symm.injective.countable
  let σm : Γ.subgroupOf N ≃ᵐ Γ'.subgroupOf N' :=
    ⟨σ, measurable_of_countable _, measurable_of_countable _⟩
  have hσ : MeasurePreserving σm count count := σ.measurePreserving_count
  let T : N ≃ᵐ N' := φ.toHomeomorph.toMeasurableEquiv
  have hTφ (n : N) : T n = φ n := congrFun (Homeomorph.toMeasurableEquiv_coe _) n
  have hσφ (l : Γ.subgroupOf N) : (σm l : N') = φ l := rfl -- by definition of `σ`
  have hT (l : Γ.subgroupOf N) (n : N) : T (l • n) = σm l • T n := by
    rw [hTφ, hTφ, Subgroup.smul_def, Subgroup.smul_def, smul_eq_mul, smul_eq_mul, map_mul, hσφ]
  -- compare the Haar measure `μ` of `N` with its image, a Haar measure of `N'`
  let μ : Measure N := haar
  have : (μ.map T).IsHaarMeasure := φ.isHaarMeasure_map μ
  have : HasOrbitCutoff (count : Measure (Γ'.subgroupOf N')) N' :=
    hσ.map_eq ▸ ((isOrbitCutoff_orbitCutoff (count : Measure (Γ.subgroupOf N))).map
      σm.measurable T hT).hasOrbitCutoff
  rw [constantTerm_eq_average _ _ (μ.map T), constantTerm_eq_average _ _ μ]
  refine ((identDistrib_cutoffMeasure_comp hσ ⟨T.measurable, rfl⟩ hT (F := fun n ↦ f' (n * g'))
    (hf.comp (by fun_prop : Continuous fun n : N' ↦ (n : 𝒢') * g').measurable)
    (apply_smul_coe_mul hinv g')).average_eq.symm).trans ?_
  exact congrArg (fun F : N → V ↦ ⨍ n, F n ∂(Γ.subgroupOf N).cutoffMeasure μ)
    (funext fun n ↦ by rw [Function.comp_apply, hTφ, h])

/-- **Transport of structure.** An isomorphism `e` of topological groups carrying `Γ` to `Γ'` and
`N` to `N'` carries the constant term of `f ∘ e` along `N` to the constant term of `f` along `N'`,
for Borel measurable `f` left invariant under `Γ' ∩ N'`. -/
theorem constantTerm_map_continuousMulEquiv {𝒢' : Type*} [Group 𝒢'] [TopologicalSpace 𝒢']
    [IsTopologicalGroup 𝒢'] (e : 𝒢 ≃ₜ* 𝒢') {Γ' N' : Subgroup 𝒢'} [LocallyCompactSpace N']
    (hΓ : Γ.map (e : 𝒢 →* 𝒢') = Γ') (hN : N.map (e : 𝒢 →* 𝒢') = N') {f : 𝒢' → V}
    (hf : Measurable[borel 𝒢', borel V] f)
    (hinv : ∀ γ ∈ Γ' ⊓ N', ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ'.constantTerm N' f (e g) = Γ.constantTerm N (f ∘ e) g := by
  subst hΓ hN
  let eN : N ≃ₜ* N.map (e : 𝒢 →* 𝒢') := e.subgroupMap N
  have he (n : N) : (eN n : 𝒢') = e n := e.coe_subgroupMap_apply N n
  exact constantTerm_eq_of_continuousMulEquiv Γ N eN (fun n ↦ by simp [he]) hf hinv
    fun n ↦ by simp [he]

omit [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] in
/-- **Constant terms inside a subgroup.** Let `M ≤ N` and let `f` be Borel measurable and left
invariant under `Γ ∩ M`. The constant term of `f` along `M` at a point `n * g` of the coset `N g`
can be computed in the group `N`: it is the constant term at `n` of the function `x ↦ f (x * g)` on
`N`. -/
theorem constantTerm_subgroupOf {M : Subgroup 𝒢} [LocallyCompactSpace M]
    [LocallyCompactSpace (M.subgroupOf N)] [SecondCountableTopology M] [T2Space M]
    [DiscreteTopology (Γ.subgroupOf M)] (hMN : M ≤ N) {f : 𝒢 → V}
    (hf : Measurable[borel 𝒢, borel V] f) (hinv : ∀ γ ∈ Γ ⊓ M, ∀ x, f (γ * x) = f x)
    (n : N) (g : 𝒢) :
    (Γ.subgroupOf N).constantTerm (M.subgroupOf N) (fun x : N ↦ f (x * g)) n =
      Γ.constantTerm M f (n * g) := by
  borelize 𝒢 ↥N V
  have hf' : Measurable fun x : N ↦ f (x * g) :=
    hf.comp (by fun_prop : Continuous fun x : N ↦ (x : 𝒢) * g).measurable
  refine constantTerm_eq_of_continuousMulEquiv Γ M (subgroupOfContinuousMulEquivOfLe hMN).symm
    (fun m ↦ by rw [subgroupOfContinuousMulEquivOfLe_symm_apply, mem_subgroupOf]) hf'
    (fun γ hγ x ↦ ?_) fun m ↦ ?_
  · rw [coe_mul, mul_assoc]
    exact hinv γ ⟨mem_subgroupOf.mp hγ.1, mem_subgroupOf.mp hγ.2⟩ _
  · rw [subgroupOfContinuousMulEquivOfLe_symm_apply, coe_mul, mul_assoc]

/-- **Constant terms along conjugate subgroups.** For `γ` in the normalizer of `Γ` and
`N' = γ N γ⁻¹`, the constant term of `f` along `N'` at `γ g` is the constant term of `x ↦ f (γ x)`
along `N` at `g`, if `f` is left invariant under `Γ ∩ N'`. -/
theorem constantTerm_mul_left_eq_constantTerm_comp_mul_left {γ : 𝒢}
    (hγ : γ ∈ normalizer (Γ : Set 𝒢)) {N' : Subgroup 𝒢} [LocallyCompactSpace N']
    (hN : N.map (MulAut.conj γ) = N') {f : 𝒢 → V}
    (hf : Measurable[borel 𝒢, borel V] f) (hinv : ∀ δ ∈ Γ ⊓ N', ∀ x, f (δ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N' f (γ * g) = Γ.constantTerm N (fun x ↦ f (γ * x)) g := by
  let c : 𝒢 ≃ₜ* 𝒢 := TauCeti.ContinuousAut.conj γ
  have hc (x : 𝒢) : c x = γ * x * γ⁻¹ := TauCeti.ContinuousAut.conj_apply γ x
  have hcγ : (c : 𝒢 →* 𝒢) = MulAut.conj γ := MonoidHom.ext fun x ↦ by simp [hc]
  have hΓ : Γ.map (c : 𝒢 →* 𝒢) = Γ := by
    rw [hcγ]
    exact mem_normalizer_iff_map_conj_eq.mp hγ
  have h := constantTerm_map_continuousMulEquiv Γ N c hΓ (hcγ ▸ hN) hf hinv (g * γ)
  have hfc : f ∘ c = fun x ↦ f (γ * (x * γ⁻¹)) := funext fun x ↦ by
    rw [Function.comp_apply, hc, mul_assoc]
  rw [hfc, constantTerm_comp_mul_right Γ N (fun x ↦ f (γ * x)), hc] at h
  simpa [mul_assoc] using h

/-- For `γ` in the normalizer of `Γ` and `N' = γ N γ⁻¹`, the constant term along `N'` at `γ g` is
the constant term along `N` at `g`, if `f` is left invariant under `γ` and `Γ ∩ N'`. -/
theorem constantTerm_mul_left_of_map_conj_eq {γ : 𝒢} (hγ : γ ∈ normalizer (Γ : Set 𝒢))
    {N' : Subgroup 𝒢}
    [LocallyCompactSpace N'] (hN : N.map (MulAut.conj γ) = N') {f : 𝒢 → V}
    (hf : Measurable[borel 𝒢, borel V] f) (hγf : ∀ x, f (γ * x) = f x)
    (hinv : ∀ δ ∈ Γ ⊓ N', ∀ x, f (δ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N' f (γ * g) = Γ.constantTerm N f g := by
  simpa only [hγf] using
    constantTerm_mul_left_eq_constantTerm_comp_mul_left Γ N hγ hN hf hinv g

/-- The constant term along `N` is left invariant under each element normalising `Γ` and `N` under
which `f` is, if `f` is left invariant under `Γ ∩ N`. -/
theorem constantTerm_mul_left_of_mem_normalizer {γ : 𝒢} (hγ : γ ∈ normalizer (Γ : Set 𝒢))
    (hN : γ ∈ normalizer (N : Set 𝒢)) {f : 𝒢 → V} (hf : Measurable[borel 𝒢, borel V] f)
    (hγf : ∀ x, f (γ * x) = f x) (hinv : ∀ δ ∈ Γ ⊓ N, ∀ x, f (δ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N f (γ * g) = Γ.constantTerm N f g :=
  constantTerm_mul_left_of_map_conj_eq Γ N hγ (mem_normalizer_iff_map_conj_eq.mp hN) hf hγf hinv g

/-! ### Invariance under `N` -/

/-- The constant term along `N` is left `N`-invariant. -/
theorem constantTerm_mul_left {n : 𝒢} (hn : n ∈ N) {f : 𝒢 → V}
    (hf : Measurable[borel 𝒢, borel V] f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N f (n * g) = Γ.constantTerm N f g := by
  borelize 𝒢 ↥N V
  let μ : Measure N := haar
  simp only [constantTerm_eq_average Γ N μ]
  by_cases hfin : IsFiniteMeasure ((Γ.subgroupOf N).cutoffMeasure μ)
  · have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
    -- `N` has a discrete subgroup of finite covolume, so it is unimodular
    have := (Γ.subgroupOf N).isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure (μ := μ)
    have h := (identDistrib_cutoffMeasure_mul_right (ν := (count : Measure (Γ.subgroupOf N)))
      (μ := μ) (⟨n, hn⟩ : N) (F := fun n : N ↦ f (n * g))
      (hf.comp (by fun_prop : Continuous fun n : N ↦ (n : 𝒢) * g).measurable)
      (apply_smul_coe_mul hinv g)).average_eq
    simpa only [coe_mul, mul_assoc] using h
  · -- averages for an infinite measure are zero
    simp [average_eq, measureReal_def, not_isFiniteMeasure_iff.mp hfin]

/-- Let `Δ` be a group of elements normalising `Γ` and `N`. If `f` is left invariant under `Δ` and
`Γ ∩ N`, its constant term along `N` is left invariant under the subgroup generated by `N` and
`Δ`. -/
theorem constantTerm_mul_left_of_mem_sup {Δ : Subgroup 𝒢}
    (hΔ : Δ ≤ normalizer (Γ : Set 𝒢) ⊓ normalizer (N : Set 𝒢)) {γ : 𝒢} (hγ : γ ∈ N ⊔ Δ) {f : 𝒢 → V}
    (hf : Measurable[borel 𝒢, borel V] f)
    (hΔf : ∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) (hinv : ∀ δ ∈ Γ ⊓ N, ∀ x, f (δ * x) = f x) (g : 𝒢) :
    Γ.constantTerm N f (γ * g) = Γ.constantTerm N f g := by
  rw [sup_eq_closure] at hγ
  induction hγ using closure_induction generalizing g with
  | mem γ hγ =>
    rcases hγ with hγ | hγ
    · exact constantTerm_mul_left Γ N hγ hf hinv g
    · exact constantTerm_mul_left_of_mem_normalizer Γ N (hΔ hγ).1 (hΔ hγ).2 hf (hΔf γ hγ) hinv g
  | one => rw [one_mul]
  | mul x y _ _ hx hy => rw [mul_assoc, hx, hy]
  | inv x _ hx => rw [← hx, mul_inv_cancel_left]

/-- Taking the constant term along `N` twice is the same as taking it once. -/
theorem constantTerm_constantTerm {f : 𝒢 → V} (hf : Measurable[borel 𝒢, borel V] f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) :
    Γ.constantTerm N (Γ.constantTerm N f) = Γ.constantTerm N f := by
  borelize ↥N
  ext g
  let μ : Measure N := haar
  rw [constantTerm_eq_average Γ N μ (Γ.constantTerm N f)]
  simp only [constantTerm_mul_left Γ N (Subtype.property _) hf hinv g]
  by_cases hV : CompleteSpace V
  · by_cases hfin : IsFiniteMeasure ((Γ.subgroupOf N).cutoffMeasure μ)
    · exact average_const _ _
    · simp [constantTerm_eq_average Γ N μ, average_eq, measureReal_def,
        not_isFiniteMeasure_iff.mp hfin]
  · -- integrals with values in an incomplete space are zero
    simp only [constantTerm_eq_average Γ N μ, average_of_not_completeSpace hV]

/-! ### Compact quotients -/

variable [CompactSpace (N ⧸ Γ.subgroupOf N)]

/-- **The constant term as an integral over a compact set.** There are a compact set `C ⊆ N` and a
probability measure `ρ` on `N` carried by `C` such that `f_N(g) = ∫ f (n * g) dρ(n)` for all
Borel measurable left `Γ ∩ N`-invariant functions `f`. -/
theorem exists_isProbabilityMeasure_constantTerm_eq_integral.{w} [MeasurableSpace N]
    [BorelSpace N] :
    ∃ (C : Set N) (ρ : Measure N), IsCompact C ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ n ∂ρ, n ∈ C) ∧
      ∀ {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : 𝒢 → V},
        Measurable[borel 𝒢, borel V] f → (∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) → ∀ g,
          Γ.constantTerm N f g = ∫ n, f (n * g) ∂ρ := by
  obtain ⟨C, hC, hΛC⟩ := (QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ
    (Γ := Γ.subgroupOf N)).mp inferInstance
  obtain ⟨D, hDC, hDm, hD⟩ :=
    (Γ.subgroupOf N).exists_isFundamentalDomain_subset_of_isCompact hC hΛC
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  let μ : Measure N := haar
  have hμ₀ : μ D ≠ 0 := (hD μ).measure_ne_zero (NeZero.ne μ)
  have hμ : μ D ≠ ∞ := ((measure_mono hDC).trans_lt hC.measure_lt_top).ne
  refine ⟨C, (μ D)⁻¹ • μ.restrict D, hC, ⟨?_⟩, ?_, fun hf hinv g ↦ ?_⟩
  · simp [ENNReal.inv_mul_cancel hμ₀ hμ]
  · exact Measure.ae_smul_measure ((ae_restrict_mem hDm).mono fun n hn ↦ hDC hn) _
  · rw [constantTerm_eq_setAverage (hD μ) hf hinv, setAverage_eq']

variable {Γ N} in
omit [NormedSpace ℝ V] in
/-- If `f` is continuous and left invariant under `Γ ∩ N`, and `(Γ ∩ N) \ N` is compact, then
`n ↦ f (n * g)` is integrable over `(Γ ∩ N) \ N`, for every Haar measure of `N`. -/
theorem integrable_cutoffMeasure_subgroupOf [MeasurableSpace N] [BorelSpace N]
    {μ : Measure N} [μ.IsHaarMeasure] {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (g : 𝒢) :
    Integrable (fun n : N ↦ f (n * g)) ((Γ.subgroupOf N).cutoffMeasure μ) := by
  obtain ⟨C, hC, hΛC⟩ := (QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ
    (Γ := Γ.subgroupOf N)).mp inferInstance
  exact (Γ.subgroupOf N).integrable_cutoffMeasure_of_isCompact hC hΛC (by fun_prop)
    fun _ hγ ↦ apply_coe_mul_mul hinv g hγ

/-- The constant term is additive on continuous left `Γ ∩ N`-invariant functions. -/
theorem constantTerm_add {f f' : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (hf' : Continuous f')
    (hinv' : ∀ γ ∈ Γ ⊓ N, ∀ x, f' (γ * x) = f' x) :
    Γ.constantTerm N (f + f') = Γ.constantTerm N f + Γ.constantTerm N f' := by
  borelize ↥N
  ext g
  simp only [Pi.add_apply, constantTerm_eq_average Γ N haar]
  exact average_fun_add (integrable_cutoffMeasure_subgroupOf hf hinv g)
    (integrable_cutoffMeasure_subgroupOf hf' hinv' g)

/-- The constant term is subtractive on continuous left `Γ ∩ N`-invariant functions. -/
theorem constantTerm_sub {f f' : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) (hf' : Continuous f')
    (hinv' : ∀ γ ∈ Γ ⊓ N, ∀ x, f' (γ * x) = f' x) :
    Γ.constantTerm N (f - f') = Γ.constantTerm N f - Γ.constantTerm N f' := by
  rw [sub_eq_add_neg, constantTerm_add Γ N hf hinv hf'.neg fun γ hγ x ↦ by simp [hinv' γ hγ x],
    constantTerm_neg, sub_eq_add_neg]

/-- A constant function is its own constant term. -/
@[simp]
theorem constantTerm_const [CompleteSpace V] (c : V) :
    Γ.constantTerm N (fun _ ↦ c) = fun _ ↦ c := by
  borelize ↥N
  exact funext fun _ ↦ by rw [constantTerm_eq_average Γ N haar, average_const]

variable {Γ N} in
/-- **The oscillation along `N` bounds the distance to the constant term.** If the values of `f` on
the coset `N g` are within `c` of `v`, so is the constant term at `g`. -/
theorem norm_constantTerm_sub_le [CompleteSpace V] {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) {g : 𝒢} {v : V} {c : ℝ}
    (h : ∀ n ∈ N, ‖f (n * g) - v‖ ≤ c) : ‖Γ.constantTerm N f g - v‖ ≤ c := by
  have hsub := congrFun (constantTerm_sub Γ N hf hinv (continuous_const (y := v))
    fun _ _ _ ↦ rfl) g
  rw [Pi.sub_apply, constantTerm_const] at hsub
  rw [← hsub]
  exact norm_constantTerm_le h

variable {Γ N} in
/-- A left `N`-invariant function is its own constant term along `N`. -/
theorem constantTerm_eq_self [CompleteSpace V] {f : 𝒢 → V} (hf : ∀ n ∈ N, ∀ x, f (n * x) = f x) :
    Γ.constantTerm N f = f := by
  ext g
  have h : Γ.constantTerm N f g = Γ.constantTerm N (fun _ ↦ f g) g := by
    simp only [constantTerm]
    exact congrArg _ (funext fun n ↦ hf n n.property g)
  rw [h, constantTerm_const]

/-- The constant term of a continuous left `Γ ∩ N`-invariant function is continuous. -/
theorem continuous_constantTerm {f : 𝒢 → V} (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) : Continuous (Γ.constantTerm N f) := by
  borelize ↥N
  obtain ⟨C, hC, hΛC⟩ := (QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ
    (Γ := Γ.subgroupOf N)).mp inferInstance
  simp only [funext (constantTerm_eq_average Γ N haar f), average_eq]
  exact ((Γ.subgroupOf N).continuous_integral_cutoffMeasure_of_isCompact hC hΛC
    (f := fun g n ↦ f (n * g)) (by fun_prop) fun g _ hγ ↦ apply_coe_mul_mul hinv g hγ).const_smul _

end Discrete

/-- The constant term along the trivial subgroup is the identity. -/
@[simp]
theorem constantTerm_bot [CompleteSpace V] (f : 𝒢 → V) : Γ.constantTerm ⊥ f = f :=
  constantTerm_eq_self fun n hn x ↦ by rw [mem_bot.mp hn, one_mul]

end Subgroup

/-- **Moderate growth of constant terms.** Let `H` be a nonnegative height such that left
multiplication by a compact subset of `N` raises `H` by at most a polynomial factor. If a Borel
measurable left `Γ ∩ N`-invariant function has moderate growth for `H`, so does its constant term
along `N`. -/
theorem TauCeti.HasModerateGrowth.constantTerm {𝒢 V : Type*} [Group 𝒢] [TopologicalSpace 𝒢]
    [IsTopologicalGroup 𝒢] [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ N : Subgroup 𝒢}
    [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
    [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)] {H : 𝒢 → ℝ}
    (hH : ∀ x, 0 ≤ H x)
    (hmul : ∀ C ⊆ (N : Set 𝒢), IsCompact C →
      ∃ c m : ℝ, 0 ≤ m ∧ ∀ k ∈ C, ∀ x, H (k * x) ≤ c * H x ^ m)
    {f : 𝒢 → V} (hg : HasModerateGrowth H f) (hf : Measurable[borel 𝒢, borel V] f)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) : HasModerateGrowth H (Γ.constantTerm N f) := by
  borelize ↥N
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  obtain ⟨c, m, hm, hc⟩ := hmul _ (Subtype.coe_image_subset _ C) (hC.image continuous_subtypeVal)
  -- pull `f` back along the multiplication map `C × 𝒢 → 𝒢`
  obtain ⟨r, hr, A, hA, h⟩ := hasModerateGrowth_iff.mp <| hg.comp (F := fun p ↦ H p.2)
    (φ := fun p : ((↑) '' C : Set 𝒢) × 𝒢 ↦ p.1 * p.2)
    (hasModerateGrowth_iff.mpr ⟨m, hm, max c 0, le_max_right _ _, fun p ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg (hH _)]
      exact (hc _ p.1.property _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hH _) m))⟩)
    fun p ↦ hH p.2
  refine hasModerateGrowth_iff.mpr ⟨r, hr, A, hA, fun g ↦ ?_⟩
  rw [hρ hf hinv]
  refine (norm_integral_le_of_norm_le_const (C := A * H g ^ r) ?_).trans_eq (by simp)
  filter_upwards [hρC] with n hn using h (⟨n, mem_image_of_mem _ hn⟩, g)

/-- **The constant term does not raise the growth exponent, with a uniform constant.** For a height
`H` and a real exponent `r`, also a negative one, there is a constant `C` such that
`‖f‖ ≤ A * H ^ r` implies `‖f_N‖ ≤ C * A * H ^ r`, for all left `Γ ∩ N`-invariant functions `f`. -/
theorem TauCeti.GroupHeight.exists_forall_norm_constantTerm_le.{w} {𝒢 : Type*} [Group 𝒢]
    [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] (H : TauCeti.GroupHeight 𝒢) (Γ N : Subgroup 𝒢)
    [LocallyCompactSpace N] [CompactSpace (N ⧸ Γ.subgroupOf N)] (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : 𝒢 → V},
      (∀ γ ∈ Γ ⊓ N, ∀ x, f (γ * x) = f x) → ∀ {A : ℝ}, (∀ x, ‖f x‖ ≤ A * H x ^ r) →
        ∀ x, ‖Γ.constantTerm N f x‖ ≤ C * A * H x ^ r := by
  obtain ⟨S, -, hS, hfS⟩ := Γ.exists_isCompact_forall_exists_apply_mul_eq N
  obtain ⟨C, hC, hmul⟩ := H.exists_forall_mem_mul_rpow_le hS r
  refine ⟨C, hC, fun {V _ _ f} hinv A hA x ↦ Subgroup.norm_constantTerm_le fun n hn ↦ ?_⟩
  have hA₀ : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 1))
    (Real.rpow_pos_of_pos (H.pos 1) r)
  obtain ⟨k, hk, hnk⟩ := hfS hinv n hn x
  calc ‖f (n * x)‖ ≤ A * H (k * x) ^ r := hnk ▸ hA _
    _ ≤ A * (C * H x ^ r) := mul_le_mul_of_nonneg_left (hmul k hk x) hA₀
    _ = C * A * H x ^ r := by ring
