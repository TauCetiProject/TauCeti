/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Lattice
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.Convex.Extreme
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Choquet's theorem for compact metrizable sets

Let `K` be a compact metrizable subset of a real topological vector space whose continuous linear
functionals separate points, for instance of a Hausdorff locally convex space. Then the extreme
points of `K` form a `G_δ` subset of `K`, and every point `x` of `K` is the barycenter of a Borel
probability measure on `K` carried by the extreme points: `∫ φ dμ = φ x` for every continuous
linear functional `φ`.

Convexity of `K` is not assumed. As in Mathlib, an extreme point of a set `K` is a point of `K`
that lies in no open segment between two distinct points of `K`; for a set that is not convex it
may be a proper convex combination of three or more points of `K`.

## Main results

* `IsCompact.isGδ_extremePoints`: the extreme points of `K` form a `G_δ` subset of `K`.
* `IsCompact.exists_continuousMap_lt_of_openSegment`: some continuous function on `K` is strictly
  convex along every segment with ends in `K`.
* `IsCompact.exists_probabilityMeasure_barycenter_extremePoints`: **Choquet's theorem**.

## References

* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge University Press, 2011, Theorem 10.7,
  p. 168.
* B. Braams, `lean-CKMA`, <https://github.com/bjbraams/lean-CKMA>,
  `CKMA/Analysis/Convex/Duality/Choquet.lean`: the strictly convex series and the use of the
  Hahn–Banach and Riesz–Markov–Kakutani theorems follow that file. The concave envelope used
  there is replaced by the infimum of the values at `x` of the affine majorants.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped CompactlySupported

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {K : Set V}

/-- The extreme points of a compact metrizable set `K` form a `G_δ` subset of `K`, if the continuous
linear functionals separate the points of the ambient space. -/
theorem IsCompact.isGδ_extremePoints [SeparatingDual ℝ V] [MetrizableSpace K]
    (hK : IsCompact K) : IsGδ {y : K | y.val ∈ K.extremePoints ℝ} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let := metrizableSpaceMetric K
  -- The triples of two distinct points of `K` and an interior parameter form a countable union
  -- of closed sets `F n`.
  set U : Set ((K × K) × unitInterval) :=
    {p | p.1.1 ≠ p.1.2 ∧ 0 < p.2.val ∧ p.2.val < 1}
  obtain ⟨F, hF, -, hFU, -⟩ := IsOpen.exists_iUnion_isClosed (U := U)
    ((isOpen_ne_fun (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)).inter
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage (continuous_subtypeVal.comp continuous_snd)))
  -- The relation "`y` is the point of the segment from `a` to `b` with parameter `t`" is closed.
  let R : Set (((K × K) × unitInterval) × K) :=
    {p | (1 - p.1.2.val) • p.1.1.1.val + p.1.2.val • p.1.1.2.val = p.2.val}
  have hR : IsClosed R := by
    have hR' : R = ⋂ φ : StrongDual ℝ V,
        {p | (1 - p.1.2.val) * φ p.1.1.1 + p.1.2.val * φ p.1.1.2 = φ p.2} := by
      ext p
      rw [mem_ofPred_eq, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
      simp
    rw [hR']
    exact isClosed_iInter fun φ ↦ isClosed_eq (by fun_prop) (by fun_prop)
  have hS (n : ℕ) : IsClosed (Prod.snd '' (Prod.fst ⁻¹' F n ∩ R)) :=
    isClosedMap_snd_of_compactSpace _ (((hF n).preimage continuous_fst).inter hR)
  -- A point is not extreme exactly when it is the point `y` of a triple `(a, b, t)` in `U`.
  have hnot : {y : K | y.val ∉ K.extremePoints ℝ} = Prod.snd '' (Prod.fst ⁻¹' U ∩ R) := by
    ext y
    rw [mem_ofPred_eq, TauCeti.notMem_extremePoints_iff y.property]
    simp only [openSegment_eq_image]
    constructor
    · rintro ⟨a, ha, b, hb, hab, t, ht, hy⟩
      exact ⟨⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨t, ht.1.le, ht.2.le⟩⟩, y⟩,
        ⟨⟨fun h ↦ hab congr(($h).val), ht⟩, hy⟩, rfl⟩
    · rintro ⟨⟨⟨⟨a, b⟩, t⟩, z⟩, ⟨⟨hab, ht⟩, hz⟩, rfl⟩
      exact ⟨a, a.property, b, b.property, Subtype.coe_ne_coe.2 hab, t, ht, hz⟩
  rw [show {y : K | y.val ∈ K.extremePoints ℝ} = {y : K | y.val ∉ K.extremePoints ℝ}ᶜ by
    rw [compl_ofPred]; simp only [not_not], hnot, ← hFU]
  simp only [preimage_iUnion, iUnion_inter, image_iUnion, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n ↦ (hS n).isOpen_compl

/-- On a compact metrizable set `K` in a space whose continuous linear functionals separate points
there is a continuous function `h` that is strictly convex along segments: `h y < s * h a + t * h b`
whenever `y = s • a + t • b` with `a ≠ b` in `K`, `y ∈ K`, `0 < s`, `0 < t` and `s + t = 1`. -/
theorem IsCompact.exists_continuousMap_lt_of_openSegment [SeparatingDual ℝ V] [MetrizableSpace K]
    (hK : IsCompact K) : ∃ h : C(K, ℝ), ∀ a b y : K, a ≠ b → ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 →
      s • a.val + t • b.val = y.val → h y < s * h a + t * h b := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let := metrizableSpaceMetric K
  -- Countably many functionals separate the points of `K`.
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable
    (fun φ : StrongDual ℝ V ↦ {p : K × K | φ p.1 ≠ φ p.2})
    fun φ ↦ isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hsep (a b : K) (hab : a ≠ b) : ∃ φ : T, φ.val a ≠ φ.val b := by
    have hmem := hTU.ge (mem_iUnion.2
      (SeparatingDual.exists_separating_of_ne (R := ℝ) (Subtype.coe_ne_coe.2 hab)) :
        (a, b) ∈ ⋃ φ : StrongDual ℝ V, {p : K × K | φ p.1 ≠ φ p.2})
    simpa using hmem
  let := hT.toEncodable
  -- The function `h` is the sum of their squares, with weights `w φ` that make the series converge
  -- uniformly on `K`.
  let g (φ : T) : C(K, ℝ) := ⟨fun y ↦ φ.val y, by fun_prop⟩
  let w (φ : T) : ℝ := (1 / 2) ^ Encodable.encode φ / (‖g φ‖ + 1) ^ 2
  have hw (φ : T) : 0 < w φ := by positivity
  let f (φ : T) (y : K) : ℝ := w φ * φ.val y ^ 2
  have hf (φ : T) (y : K) : ‖f φ y‖ ≤ (1 / 2) ^ Encodable.encode φ := by
    rw [Real.norm_of_nonneg (mul_nonneg (hw φ).le (sq_nonneg _)), div_mul_eq_mul_div,
      mul_div_assoc, ← div_pow]
    refine mul_le_of_le_one_right (by positivity) ((sq_le_one_iff_abs_le_one _).2 ?_)
    rw [abs_div, abs_of_pos (a := _ + 1) (by positivity)]
    exact div_le_one_of_le₀ (((g φ).norm_coe_le_norm y).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)
  have hsum (y : K) : Summable fun φ ↦ f φ y :=
    .of_norm_bounded summable_geometric_two_encode (hf · y)
  refine ⟨⟨fun y ↦ ∑' φ, f φ y,
    continuous_tsum (fun φ ↦ by fun_prop) summable_geometric_two_encode hf⟩, ?_⟩
  intro a b y hab s t hs ht hst hy
  obtain ⟨φ₀, hφ₀⟩ := hsep a b hab
  have key (φ : T) : s * f φ a + t * f φ b - f φ y =
      w φ * (s * t * (φ.val a - φ.val b) ^ 2) := by
    simp only [f, ← hy, map_add, map_smul, smul_eq_mul]
    obtain rfl := eq_sub_of_add_eq hst
    ring
  simp only [ContinuousMap.coe_mk, ← tsum_mul_left]
  rw [← ((hsum a).mul_left s).tsum_add ((hsum b).mul_left t)]
  refine Summable.tsum_lt_tsum (i := φ₀) (fun φ ↦ sub_nonneg.1 ?_) (sub_pos.1 ?_) (hsum y)
    (((hsum a).mul_left s).add ((hsum b).mul_left t))
  · rw [key]
    have := hw φ
    positivity
  · have := sub_ne_zero.2 hφ₀
    have := hw φ₀
    rw [key]
    positivity

/-- For a point `x` of a compact set `K` and a continuous function `h` on `K`, some positive linear
functional `L` on `C(K, ℝ)` is evaluation at `x` on the restrictions of continuous affine functions
`φ + c`, and `L h` is approximated by the values at `x` of such functions lying above `h`. -/
private theorem exists_positiveLinearMap_affine [CompactSpace K] (x : K) (h : C(K, ℝ)) :
    ∃ L : C(K, ℝ) →ₚ[ℝ] ℝ,
      (∀ f : C(K, ℝ), ∀ φ : StrongDual ℝ V, ∀ c : ℝ, (∀ y, f y = φ y + c) → L f = φ x + c) ∧
      ∀ ε > 0, ∃ φ : StrongDual ℝ V, ∃ c : ℝ, (∀ y : K, h y ≤ φ y + c) ∧ φ x + c < L h + ε := by
  let A : Submodule ℝ C(K, ℝ) :=
    { carrier := {f | ∃ φ : StrongDual ℝ V, ∃ c : ℝ, ∀ y, f y = φ y + c}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro f g ⟨φ, c, hf⟩ ⟨ψ, d, hg⟩
        exact ⟨φ + ψ, c + d, fun y ↦ by simp [hf, hg, add_add_add_comm]⟩
      smul_mem' := by
        rintro r f ⟨φ, c, hf⟩
        exact ⟨r • φ, r * c, fun y ↦ by simp [hf, mul_add]⟩ }
  let ℓ : A →ₚ[ℝ] ℝ :=
    { (ContinuousMap.evalCLM ℝ x).toLinearMap ∘ₗ A.subtype with
      monotone' := fun _ _ hfg ↦ ContinuousMap.le_def.1 (Subtype.coe_le_coe.2 hfg) x }
  have hℓ (f : A) : ℓ f = f.val x := rfl
  have hA (f : C(K, ℝ)) : ∃ a : A, f ≤ a :=
    ⟨⟨.const K ‖f‖, 0, ‖f‖, by simp⟩,
      ContinuousMap.le_def.2 fun y ↦ (le_abs_self _).trans (f.norm_coe_le_norm y)⟩
  have : PosSMulMono ℝ C(K, ℝ) := ⟨fun _ hr _ _ hfg ↦ ContinuousMap.le_def.2 fun y ↦
    smul_le_smul_of_nonneg_left (ContinuousMap.le_def.1 hfg y) hr⟩
  obtain ⟨L, hLA, hLh⟩ := TauCeti.exists_positiveLinearMap_extension_apply_eq_sInf hA ℓ h
  refine ⟨L, fun f φ c hf ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [← hf x, ← hℓ ⟨f, φ, c, hf⟩, ← hLA]
  · obtain ⟨a₀, ha₀⟩ := hA h
    obtain ⟨_, ⟨⟨f, φ, c, hf⟩, hhf, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos
      (s := ℓ '' {a : A | h ≤ a}) ⟨_, a₀, ha₀, rfl⟩ hε
    refine ⟨φ, c, fun y ↦ (hhf y).trans_eq (hf y), ?_⟩
    rwa [hLh, ← hf x]

/-- Let `h` be continuous on the compact set `K` and strictly convex along segments, and let `μ` be
a finite measure on `K` such that `h` has continuous affine majorants `φ + c` with
`∫ (φ + c - h) dμ` arbitrarily small. Then `μ` is carried by the extreme points of `K`. -/
private theorem measure_notMem_extremePoints_eq_zero [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ] {h : C(K, ℝ)}
    (hconv : ∀ a b y : K, a ≠ b → ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 →
      s • a.val + t • b.val = y.val → h y < s * h a + t * h b)
    (happ : ∀ ε > 0, ∃ φ : StrongDual ℝ V, ∃ c : ℝ, (∀ y : K, h y ≤ φ y + c) ∧
      ∫ y : K, (φ y + c - h y) ∂μ < ε) :
    μ {y : K | y.val ∉ K.extremePoints ℝ} = 0 := by
  -- `S n` is the set where all continuous affine majorants of `h` exceed `h` by `1 / (n + 1)`.
  let S (n : ℕ) : Set K := {y | ∀ φ : StrongDual ℝ V, ∀ c : ℝ, (∀ z : K, h z ≤ φ z + c) →
    1 / ((n : ℝ) + 1) ≤ φ y + c - h y}
  refine measure_mono_null (t := ⋃ n, S n) (fun y hy ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
  · obtain ⟨a, ha, b, hb, hab, s, t, hs, ht, hst, hy⟩ :=
      (TauCeti.notMem_extremePoints_iff y.property).1 hy
    have hlt := hconv ⟨a, ha⟩ ⟨b, hb⟩ y (fun h ↦ hab congr(($h).val)) s t hs ht hst hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    refine mem_iUnion.2 ⟨n, fun φ c hφ ↦ hn.le.trans (sub_le_sub_right ?_ _)⟩
    calc s * h ⟨a, ha⟩ + t * h ⟨b, hb⟩ ≤ s * (φ a + c) + t * (φ b + c) := by
          gcongr
          exacts [hφ ⟨a, ha⟩, hφ ⟨b, hb⟩]
      _ = φ y + c := by
          rw [← hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          linear_combination c * hst
  · have hn : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    rw [← measureReal_eq_zero_iff]
    refine (nonpos_of_mul_nonpos_right (le_of_forall_pos_le_add fun ε hε ↦ ?_) hn).antisymm
      measureReal_nonneg
    obtain ⟨φ, c, hφ, hint⟩ := happ ε hε
    have hcont : Continuous fun y : K ↦ φ y + c - h y := by fun_prop
    calc 1 / ((n : ℝ) + 1) * μ.real (S n)
        ≤ 1 / ((n : ℝ) + 1) * μ.real {y : K | 1 / ((n : ℝ) + 1) ≤ φ y + c - h y} :=
          mul_le_mul_of_nonneg_left (measureReal_mono fun y hy ↦ hy φ c hφ) hn.le
      _ ≤ ∫ y : K, (φ y + c - h y) ∂μ :=
          mul_meas_ge_le_integral_of_nonneg (.of_forall fun y ↦ sub_nonneg.2 (hφ y))
            (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)) _
      _ ≤ 0 + ε := by rw [zero_add]; exact hint.le

/-- **Choquet's theorem.** Let `K` be a compact metrizable set in a space whose continuous linear
functionals separate points, for instance a Hausdorff locally convex space. Then the extreme points
of `K` form a Borel subset of `K`, and every `x ∈ K` is the barycenter of a probability measure on
`K` that gives measure zero to the points that are not extreme. -/
theorem IsCompact.exists_probabilityMeasure_barycenter_extremePoints [SeparatingDual ℝ V]
    [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K] (hK : IsCompact K) (x : K) :
    MeasurableSet {y : K | y.val ∈ K.extremePoints ℝ} ∧
      ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ {y : K | y.val ∉ K.extremePoints ℝ} = 0 ∧
        ∀ φ : StrongDual ℝ V, ∫ y, φ y.val ∂μ = φ x.val := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine ⟨hK.isGδ_extremePoints.measurableSet, ?_⟩
  obtain ⟨h, hconv⟩ := hK.exists_continuousMap_lt_of_openSegment
  obtain ⟨L, hL, happ⟩ := exists_positiveLinearMap_affine x h
  obtain ⟨μ, hreg, hμ'⟩ := LinearMap.exists_regular_integral_eq L.toLinearMap
    fun f hf ↦ map_nonneg L hf
  -- `μ` is regular, hence finite on the compact space `K`.
  have : IsFiniteMeasure μ := by
    have := hreg
    infer_instance
  have hμ (f : C(K, ℝ)) : ∫ y, f y ∂μ = L f := by
    rw [hμ', PositiveLinearMap.coe_toLinearMap]
  have haff (φ : StrongDual ℝ V) (c : ℝ) : ∫ y : K, (φ y + c) ∂μ = φ x + c :=
    (hμ ⟨fun y ↦ φ y + c, by fun_prop⟩).trans (hL _ φ c fun _ ↦ rfl)
  refine ⟨μ, isProbabilityMeasure_iff_real.2 (by simpa using haff 0 1),
    measure_notMem_extremePoints_eq_zero hconv fun ε hε ↦ ?_, fun φ ↦ by simpa using haff φ 0⟩
  obtain ⟨φ, c, hφ, hlt⟩ := happ ε hε
  refine ⟨φ, c, hφ, ?_⟩
  have hint {f : K → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  rw [integral_sub (hint (by fun_prop)) (hint (by fun_prop)), haff, hμ]
  linarith
