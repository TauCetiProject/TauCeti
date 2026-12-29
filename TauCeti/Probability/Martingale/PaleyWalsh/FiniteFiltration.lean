/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.MeasureTheory.Measure.DyadicLevel
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Martingale.Transform.Basic
public import TauCeti.Probability.Martingale.Difference.Finite
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.DyadicLevel
import TauCeti.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.HasLaw

/-!
# Finite fair-bit filtrations

Finite independent fair bits suffice to construct a stopped Paley–Walsh martingale.
No infinite fair-bit sequence is required on the original probability space. Its prefix
sigma-algebras through the horizon are dyadic levels. In particular these results apply on
the finite uniform Boolean cube, where finite-dimensional interpolation of martingale
transforms can be used. Conditional averaging uses
`TauCeti.condExp_comap_bitPrefix_succ_ae_eq` for each of the finitely many splits.

Bits are independent and fair exactly when every word is the value of the initial bits on a set
of the expected mass, for the bits before a horizon
(`TauCeti.iIndepFun_fin_and_measure_preimage_singleton_iff`) and for a whole sequence
(`TauCeti.iIndepFun_and_measure_preimage_singleton_iff`). The law of a Paley–Walsh path is the
image of the uniform law on the sign cube (`TauCeti.map_paleyWalshProcess_eq_map_uniformOn`).

`TauCeti.BinaryFiltrationThrough` describes an integer-indexed filtration that reveals
finitely many independent fair bits, one per positive time, and then stays flat, with
levels agreeing with the bit-prefix sigma-algebras up to null sets. Equivalently
(`TauCeti.binaryFiltrationThrough_iff`), at most `b.toNat` bits have uniform joint law and,
up to null sets, generate each level `j` from the bits with index less than `j`. Paley–Walsh
filtrations and stopped binary filtrations are examples, and the notion passes to earlier
horizons. Each level through the horizon is a dyadic level
(`TauCeti.BinaryFiltrationThrough.dyadicLevel`), so adapted processes lie in every `Lᵖ` there.
The levels up to time zero are trivial up to null sets: conditioning on them is integration
(`TauCeti.BinaryFiltrationThrough.condExp_ae_eq_integral`), functions measurable for them are
almost everywhere constant (`TauCeti.BinaryFiltrationThrough.ae_eq_integral_of_stronglyMeasurable`),
and a martingale on a cover does not move up to time zero
(`TauCeti.BinaryFiltrationThrough.ae_eq_of_nonpos`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.1, 3.5, 3.6 and 4.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}

/-- The coordinates before the horizon of a uniform Boolean word are independent. -/
theorem iIndepFun_finiteWordBits (n : ℕ) :
    iIndepFun (fun i : Fin n ↦ finiteWordBits n i)
      (uniformOn (univ : Set (Fin n → Bool))) := by
  have hrval (i : Fin n) : finiteWordBits n i = Function.eval i :=
    funext fun ω ↦ finiteWordBits_apply i.isLt ω
  simp_rw [hrval, Probability.uniformOn_univ_pi]
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Each coordinate before the horizon of a uniform Boolean word is fair. -/
theorem uniformOn_finiteWordBits_preimage_singleton {n k : ℕ} (hk : k < n) (b : Bool) :
    uniformOn (univ : Set (Fin n → Bool)) (finiteWordBits n k ⁻¹' {b}) = 2⁻¹ := by
  have hrval : finiteWordBits n k = Function.eval (⟨k, hk⟩ : Fin n) :=
    funext fun ω ↦ finiteWordBits_apply hk ω
  rw [hrval, Probability.uniformOn_univ_pi,
    (measurePreserving_eval (fun _ : Fin n ↦ uniformOn (univ : Set Bool))
      ⟨k, hk⟩).measure_preimage (measurableSet_singleton b).nullMeasurableSet, uniformOn_univ]
  simp

/-- The first `N` bits are independent and fair exactly when each word of length `N` is their
value on a set of mass `2⁻¹ ^ N`. Later bits are unrestricted. -/
theorem iIndepFun_fin_and_measure_preimage_singleton_iff {N : ℕ}
    (hr : ∀ i : Fin N, Measurable (r i)) :
    (iIndepFun (fun i : Fin N ↦ r i) μ ∧ ∀ i < N, ∀ b, μ (r i ⁻¹' {b}) = 2⁻¹) ↔
      ∀ e : Fin N → Bool, μ (bitPrefix r N ⁻¹' {e}) = 2⁻¹ ^ N := by
  refine ⟨fun h ↦ measure_bitPrefix_preimage_singleton h.1 h.2 le_rfl, fun h ↦ ?_⟩
  -- The uniform law of the prefix is the product of fair marginals.
  have hlaw : HasLaw (bitPrefix r N)
      (Measure.pi fun _ : Fin N ↦ uniformOn (univ : Set Bool)) μ := by
    refine ⟨(measurable_bitPrefix hr).aemeasurable, ?_⟩
    rw [← Probability.uniformOn_univ_pi]
    refine Measure.ext_of_singleton fun e ↦ ?_
    rw [Measure.map_apply (measurable_bitPrefix hr) (measurableSet_singleton e), h, uniformOn_univ]
    simp [ENNReal.inv_pow]
  obtain ⟨hind, hmarg⟩ := Probability.hasLaw_pi_iff.mp hlaw
  simp only [bitPrefix_apply] at hind hmarg
  refine ⟨hind, fun i hi b ↦ ?_⟩
  rw [← Measure.map_apply (hr ⟨i, hi⟩) (measurableSet_singleton b), (hmarg ⟨i, hi⟩).map_eq,
    uniformOn_univ]
  simp

/-- A sequence of bits is independent and fair exactly when, for every `n`, each word of length
`n` is the value of the first `n` bits on a set of mass `2⁻¹ ^ n`. -/
theorem iIndepFun_and_measure_preimage_singleton_iff (hr : ∀ i, Measurable (r i)) :
    (iIndepFun r μ ∧ ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) ↔
      ∀ n (e : Fin n → Bool), μ (bitPrefix r n ⁻¹' {e}) = 2⁻¹ ^ n := by
  refine ⟨fun h n ↦ measure_bitPrefix_preimage_singleton (h.1.precomp Fin.val_injective)
    (fun i _ ↦ h.2 i) le_rfl, fun h ↦ ?_⟩
  have hfin (n : ℕ) :=
    (iIndepFun_fin_and_measure_preimage_singleton_iff fun i ↦ hr i).2 (h n)
  refine ⟨iIndepFun_iff_finset.2 fun s ↦ ?_, fun i ↦ (hfin (i + 1)).2 i i.lt_succ_self⟩
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact (hfin n).1.precomp (g := fun i : s ↦ ⟨i, Finset.mem_range.1 (hn i.property)⟩)
    fun i j hij ↦ Subtype.ext (Fin.mk.inj_iff.1 hij)

/-- **The law of a Paley–Walsh path.** For independent fair bits, the path of a Paley–Walsh process
through time `N` is distributed as the path driven by the letters of a uniformly random word of
length `N`: its law is the image of the uniform law on the sign cube under the map that sends a
word to the path it drives. -/
theorem map_paleyWalshProcess_eq_map_uniformOn {E : Type*} [AddCommMonoid E] [Neg E]
    [MeasurableSpace E] (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) (x : E) (v : (n : ℕ) → (Fin n → Bool) → E) (N : ℕ) :
    μ.map (fun ω (j : Fin (N + 1)) ↦ paleyWalshProcess r x v j ω) =
      (uniformOn (univ : Set (Fin N → Bool))).map
        fun e (j : Fin (N + 1)) ↦ paleyWalshProcess (finiteWordBits N) x v j e := by
  have hpath : (fun ω (j : Fin (N + 1)) ↦ paleyWalshProcess r x v j ω) =
      (fun e (j : Fin (N + 1)) ↦ paleyWalshProcess (finiteWordBits N) x v j e) ∘
        bitPrefix r N := by
    funext ω j
    have hprefix : bitPrefix (finiteWordBits N) (j : ℤ).toNat (bitPrefix r N ω) =
        bitPrefix r (j : ℤ).toNat ω := by
      ext i
      have hi : (i : ℕ) < N := by omega
      simp [finiteWordBits_apply hi]
    simp only [Function.comp_apply, paleyWalshProcess_eq_comp_bitPrefix, hprefix]
  rw [hpath, ← Measure.map_map .of_discrete (measurable_bitPrefix fun i ↦ hr i),
    map_bitPrefix_eq_uniformOn hr hind hfair]

/-- A uniformly distributed bit prefix generates a dyadic level, with its prefix fibers
as the equal-mass cells. -/
theorem dyadicLevel_comap_bitPrefix (j : ℕ)
    (hmass : ∀ e : Fin j → Bool, μ (bitPrefix r j ⁻¹' {e}) = 2⁻¹ ^ j) :
    DyadicLevel μ (MeasurableSpace.comap (bitPrefix r j) inferInstance) :=
  dyadicLevel_comap (by simp) hmass

/-- Stopping a Paley–Walsh path at the last of finitely many independent fair bits gives
a martingale for the prefix filtration sampled at natural times. Later bits need only be
measurable. -/
theorem martingale_paleyWalshProcess_min {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure μ]
    (hr : ∀ i, Measurable (r i)) {N : ℕ}
    (hind : iIndepFun (fun i : Fin N ↦ r i) μ)
    (hfair : ∀ i < N, ∀ b, μ (r i ⁻¹' {b}) = 2⁻¹)
    (x : E) (v : (k : ℕ) → (Fin k → Bool) → E) :
    Martingale (fun j : ℕ ↦ paleyWalshProcess r x v ((min j N : ℕ) : ℤ))
      ((binaryFiltration hr).comp (τ := fun j : ℕ ↦ (j : ℤ)) Nat.mono_cast) μ := by
  have hadp : StronglyAdapted
      ((binaryFiltration hr).comp (τ := fun j : ℕ ↦ (j : ℤ)) Nat.mono_cast)
      (fun j : ℕ ↦ paleyWalshProcess r x v ((min j N : ℕ) : ℤ)) := by
    intro j
    exact (stronglyAdapted_paleyWalshProcess hr x v ((min j N : ℕ) : ℤ)).mono
      (by
        rw [Filtration.comp_apply]
        exact (binaryFiltration hr).mono (Int.ofNat_le.mpr (min_le_left j N)))
  apply martingale_nat hadp (fun j ↦ integrable_paleyWalshProcess hr x v _)
  intro j
  by_cases hj : j < N
  · have hj' : j + 1 ≤ N := by omega
    have h := condExp_comap_bitPrefix_succ_ae_eq j
      (measurable_bitPrefix (fun i ↦ hr i)) (hr j)
      (indepFun_bitPrefix (fun i ↦ hr i) hind ⟨j, hj⟩) (hfair j hj)
      (paleyWalshCube x v (j + 1))
    have heq : paleyWalshCube x v (j + 1) ∘ bitPrefix r (j + 1) =
        paleyWalshProcess r x v (j + 1) := by
      simpa only [Int.toNat_natCast, Int.toNat_natCast_add_one] using
        (paleyWalshProcess_eq_comp_bitPrefix r x v (j + 1)).symm
    rw [heq] at h
    simp only [Nat.min_eq_left hj.le, Nat.min_eq_left hj', Filtration.comp_apply,
      binaryFiltration_apply, Int.toNat_natCast]
    refine (h.trans (.of_forall fun ω ↦ ?_)).symm
    simp only [paleyWalshCube_succ, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
    rw [paleyWalshProcess_eq_comp_bitPrefix]
    simp only [Int.toNat_natCast, Function.comp_apply]
    module
  · have hNj : N ≤ j := by omega
    simp only [Nat.min_eq_right hNj, Nat.min_eq_right (hNj.trans (Nat.le_succ j))]
    have hadpj := hadp j
    simp only [Nat.min_eq_right hNj] at hadpj
    exact .of_forall fun ω ↦ (congrFun (condExp_of_stronglyMeasurable (μ := μ)
      (((binaryFiltration hr).comp Nat.mono_cast).le j) hadpj
      (integrable_paleyWalshProcess hr x v _)) ω).symm

/-- Paley–Walsh increments on the uniform finite Boolean cube form an Lᵖ difference
sequence for its binary filtration, at every extended exponent. -/
theorem lpDifferences_paleyWalshIncrement_finiteWordBits {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ)
    (v : (k : ℕ) → (Fin k → Bool) → E) (p : ℝ≥0∞) :
    LpDifferences (uniformOn Set.univ)
      ((binaryFiltration (fun _ ↦ Measurable.of_discrete :
        ∀ k, Measurable (finiteWordBits n k))).comp Nat.mono_cast)
      p (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i) := by
  let r := finiteWordBits n
  let hr : ∀ k, Measurable (r k) := fun _ ↦ .of_discrete
  let f (j : ℕ) := paleyWalshProcess r (0 : E) v ((min j n : ℕ) : ℤ)
  have hf := martingale_paleyWalshProcess_min hr (iIndepFun_finiteWordBits n)
    (fun _ hk ↦ uniformOn_finiteWordBits_preimage_singleton hk) (0 : E) v
  rw [lpDifferences_iff]
  intro i
  refine ⟨?_, .of_discrete, fun A hA _ ↦ ⟨IntegrableOn.of_finite A.toFinite, ?_⟩⟩
  · rw [Filtration.comp_apply, binaryFiltration_apply]
    exact (stronglyMeasurable_paleyWalshIncrement r v i).aestronglyMeasurable
  · have hinc : paleyWalshIncrement r v i = f (i + 1) - f i := by
      ext ω
      simp [f, paleyWalshProcess_natCast_add_one]
    rw [hinc]
    simp only [Pi.sub_apply]
    rw [integral_sub (hf.integrable (i + 1)).integrableOn (hf.integrable i).integrableOn,
      ← hf.setIntegral_eq (Nat.le_succ i) hA, sub_self]

omit [MeasurableSpace Ω] in
/-- A deterministic scalar transform of a stopped zero-start Paley–Walsh path at its
horizon multiplies each path coefficient by the corresponding scalar. -/
theorem scalarTransform_paleyWalshProcess_min {𝕜 E : Type*} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (r : ℕ → Ω → Bool)
    (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜) (n : ℕ) :
    scalarTransform (fun j _ ↦ c (j - 1))
      (fun j : ℕ ↦ paleyWalshProcess r (0 : E) v ((min j n : ℕ) : ℤ)) n =
      paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n := by
  funext ω
  simp only [scalarTransform_apply, zero_min, Nat.cast_zero]
  rw [paleyWalshProcess_of_nonpos (r := r) (x := (0 : E))
    (v := v) (j := 0) le_rfl, smul_zero, zero_add]
  conv_rhs => rw [paleyWalshProcess_apply, Int.toNat_natCast, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [Nat.min_eq_left (by omega : k + 1 ≤ n), Nat.min_eq_left hkn.le,
    Nat.cast_add_one]
  simp [paleyWalshIncrement_apply, smul_ite]

end TauCeti

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- A filtration reveals finitely many independent fair bits, one per positive time, and
stays flat after the last split, through time `b`. Its levels agree with the corresponding
prefix sigma-algebras up to null sets. Bits after the last split need only be measurable,
with no independence or fairness requirement. The number of splits is at most `b.toNat`,
so negative horizons have no splits. `TauCeti.binaryFiltrationThrough_iff` restates this
with finitely many bits of uniform joint law. -/
def BinaryFiltrationThrough (μ : Measure Ω) (F : Filtration ℤ m) (b : ℤ) : Prop :=
  ∃ (N : ℕ) (r : ℕ → Ω → Bool), N ≤ b.toNat ∧ (∀ i, Measurable (r i)) ∧
    iIndepFun (fun i : Fin N ↦ r i) μ ∧
    (∀ i < N, ∀ e, μ (r i ⁻¹' {e}) = 2⁻¹) ∧
    ∀ j ≤ b,
      (∀ s, MeasurableSet[F j] s → ∃ A, MeasurableSet[MeasurableSpace.comap
        (bitPrefix r (min j.toNat N)) inferInstance] A ∧ s =ᵐ[μ] A) ∧
      (∀ s, MeasurableSet[MeasurableSpace.comap
        (bitPrefix r (min j.toNat N)) inferInstance] s →
        ∃ A, MeasurableSet[F j] A ∧ s =ᵐ[μ] A)

/-- A finite binary filtration is given equivalently by at most `b.toNat` measurable bits
with uniform joint law, such that up to null sets each level `F j` through `b` is generated
by the bits with index less than `j`. -/
theorem binaryFiltrationThrough_iff {F : Filtration ℤ m} {b : ℤ} :
    BinaryFiltrationThrough μ F b ↔
      ∃ (N : ℕ) (r : Fin N → Ω → Bool), N ≤ b.toNat ∧ (∀ i, Measurable (r i)) ∧
        (∀ e : Fin N → Bool, μ {ω | ∀ i, r i ω = e i} = 1 / (2 : ℝ≥0∞) ^ N) ∧
        ∀ j ≤ b, ∀ s : Set Ω, (∃ A, MeasurableSet[F j] A ∧ A =ᵐ[μ] s) ↔
          ∃ A, MeasurableSet[⨆ i : Fin N, ⨆ (_ : (i.val : ℤ) < j),
            MeasurableSpace.comap (r i) (⊤ : MeasurableSpace Bool)] A ∧ A =ᵐ[μ] s := by
  constructor
  · rintro ⟨N, r, hN, hr, hind, hfair, hlevel⟩
    refine ⟨N, fun i ↦ r i, hN, fun i ↦ hr i, fun e ↦ ?_, fun j hj s ↦ ?_⟩
    · rw [← bitPrefix_preimage_singleton, measure_bitPrefix_preimage_singleton hind hfair le_rfl,
        one_div, ENNReal.inv_pow]
    · rw [iSup_comap_of_lt_eq_comap_bitPrefix]
      exact forall_exists_eventuallyEq_iff.1 (hlevel j hj) s
  · rintro ⟨N, r, hN, hr, hunif, hlevel⟩
    -- Extend the bits by false ones, so that their prefixes are available.
    obtain ⟨r', hr'r, hr'⟩ : ∃ r' : ℕ → Ω → Bool, (∀ i : Fin N, r' i = r i) ∧
        ∀ i, Measurable (r' i) :=
      ⟨fun i ω ↦ finiteWordBits N i fun k ↦ r k ω,
        fun i ↦ funext fun ω ↦ finiteWordBits_apply i.isLt _,
        fun i ↦ Measurable.of_discrete.comp (Measurable.of_eval hr)⟩
    obtain rfl : r = fun i : Fin N ↦ r' i := funext fun i ↦ (hr'r i).symm
    obtain ⟨hind, hfair⟩ :=
      (iIndepFun_fin_and_measure_preimage_singleton_iff fun i ↦ hr' i).2 fun e ↦ by
        rw [bitPrefix_preimage_singleton, hunif, one_div, ENNReal.inv_pow]
    refine ⟨N, r', hN, hr', hind, hfair, fun j hj ↦ ?_⟩
    have h := hlevel j hj
    rw [iSup_comap_of_lt_eq_comap_bitPrefix] at h
    exact forall_exists_eventuallyEq_iff.2 h

namespace BinaryFiltrationThrough

variable {F : Filtration ℤ m} {b : ℤ}

/-- Elimination for finite binary filtrations: they provide at most `b.toNat` independent
fair bits whose prefixes generate each level through `b` up to null sets. -/
theorem exists_independent_bits (hF : BinaryFiltrationThrough μ F b) :
    ∃ (N : ℕ) (r : ℕ → Ω → Bool), N ≤ b.toNat ∧ (∀ i, Measurable (r i)) ∧
      iIndepFun (fun i : Fin N ↦ r i) μ ∧
      (∀ i < N, ∀ e, μ (r i ⁻¹' {e}) = 2⁻¹) ∧
      ∀ j ≤ b,
        (∀ s, MeasurableSet[F j] s → ∃ A, MeasurableSet[MeasurableSpace.comap
          (bitPrefix r (min j.toNat N)) inferInstance] A ∧ s =ᵐ[μ] A) ∧
        (∀ s, MeasurableSet[MeasurableSpace.comap
          (bitPrefix r (min j.toNat N)) inferInstance] s →
          ∃ A, MeasurableSet[F j] A ∧ s =ᵐ[μ] A) :=
  hF

/-- A finite binary filtration through `b` is one through every earlier horizon. -/
theorem mono (hF : BinaryFiltrationThrough μ F b) {c : ℤ} (hc : c ≤ b) :
    BinaryFiltrationThrough μ F c := by
  obtain ⟨N, r, -, hr, hind, hfair, hlevel⟩ := hF
  refine ⟨min N c.toNat, r, min_le_right _ _, hr, ?_, fun i hi ↦ hfair i (by omega),
    fun j hj ↦ ?_⟩
  · simpa only [Fin.val_castLE] using
      hind.precomp (Fin.castLE_injective (min_le_left N c.toNat))
  · have hmin : min j.toNat (min N c.toNat) = min j.toNat N := by omega
    rw [hmin]
    exact hlevel j (hj.trans hc)

/-- Finite independence in a binary filtration includes normalization of the measure,
also when there are no splits. -/
theorem isProbabilityMeasure (hF : BinaryFiltrationThrough μ F b) : IsProbabilityMeasure μ := by
  obtain ⟨_, _, _, _, hind, _, _⟩ := hF
  exact hind.isProbabilityMeasure

/-- Every level of a finite binary filtration through its horizon is a dyadic level, also after
the last split. -/
theorem dyadicLevel (hF : BinaryFiltrationThrough μ F b) {j : ℤ} (hj : j ≤ b) :
    DyadicLevel μ (F j) := by
  obtain ⟨N, r, -, -, hind, hfair, hlevel⟩ := hF.exists_independent_bits
  exact dyadicLevel_of_exists_ae_eq_bitPrefix hind hfair (min_le_right _ _) (hlevel j hj).1
    (hlevel j hj).2

/-- A process adapted to a finite binary filtration lies in every `Lᵖ`, including `L∞`, at every
time through the horizon, since those levels are dyadic levels. -/
theorem memLp_of_stronglyAdapted {E : Type*} [NormedAddCommGroup E]
    (hF : BinaryFiltrationThrough μ F b) {g : ℤ → Ω → E} (hg : StronglyAdapted F g) {j : ℤ}
    (hj : j ≤ b) (p : ℝ≥0∞) : MemLp (g j) p μ :=
  (hF.dyadicLevel hj).memLp (F.le j) (hg j).aestronglyMeasurable p

section TrivialLevels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Conditioning on a level of a finite binary filtration up to time zero and through the horizon
is integration, since such a level is trivial up to null sets. -/
theorem condExp_ae_eq_integral (hF : BinaryFiltrationThrough μ F b) {j : ℤ} (hj : j ≤ 0)
    (hjb : j ≤ b) (g : Ω → E) : μ[g | F j] =ᵐ[μ] fun _ ↦ ∫ ω, g ω ∂μ := by
  have := hF.isProbabilityMeasure
  obtain ⟨N, r, -, hr, -, -, hlevel⟩ := hF.exists_independent_bits
  have h := MeasureTheory.condExp_ae_eq_condExp_of_forall_exists_ae_eq (F.le j)
    (measurable_bitPrefix fun i ↦ hr i).comap_le (hlevel j hjb).1 (hlevel j hjb).2 (f := g)
  rw [show min j.toNat N = 0 by omega] at h
  -- With no bits, the prefix map has a single possible value.
  have hbot : MeasurableSpace.comap (bitPrefix r 0) inferInstance = ⊥ := by
    rw [show bitPrefix r 0 = fun _ ↦ default from funext fun _ ↦ Subsingleton.elim _ _]
    exact MeasurableSpace.comap_const _
  rwa [hbot, condExp_bot] at h

/-- A function measurable for a level of a finite binary filtration up to time zero and through
the horizon is almost everywhere equal to its integral, since such a level is trivial up to null
sets. -/
theorem ae_eq_integral_of_stronglyMeasurable (hF : BinaryFiltrationThrough μ F b) {j : ℤ}
    (hj : j ≤ 0) (hjb : j ≤ b) {g : Ω → E} (hg : StronglyMeasurable[F j] g) :
    g =ᵐ[μ] fun _ ↦ ∫ ω, g ω ∂μ := by
  have := hF.isProbabilityMeasure
  have hint : Integrable g μ :=
    ((hF.dyadicLevel hjb).memLp (F.le j) hg.aestronglyMeasurable 1).integrable le_rfl
  calc g = μ[g | F j] := (condExp_of_stronglyMeasurable (F.le j) hg hint).symm
    _ =ᵐ[μ] _ := hF.condExp_ae_eq_integral hj hjb g

/-- A martingale on a cover for a finite binary filtration through a nonnegative horizon is
almost everywhere constant up to time zero, since the levels up to time zero are trivial up to
null sets. -/
theorem ae_eq_of_nonpos (hF : BinaryFiltrationThrough μ F b) (hb : 0 ≤ b) {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f F μ) {j : ℤ} (hj : j ≤ 0) : f j =ᵐ[μ] f 0 := by
  have := hF.isProbabilityMeasure
  have h0 := (hf.sigmaIntegrable le_rfl).integrable_of_dyadicLevel (hF.dyadicLevel hb)
  exact ((hf.isRelativeCondExp hj).ae_eq_condExp h0).trans <|
    (hF.condExp_ae_eq_integral hj (hj.trans hb) (f 0)).trans
      (hF.ae_eq_integral_of_stronglyMeasurable le_rfl hb (hf.stronglyAdapted 0)).symm

end TrivialLevels

end BinaryFiltrationThrough

/-- Stopping a finite independent fair-bit filtration at its last split gives a finite
binary filtration through every horizon. No independence or fairness is required of the
later bits. -/
theorem binaryFiltrationThrough_comp_min {r : ℕ → Ω → Bool}
    (hr : ∀ i, Measurable (r i)) {N : ℕ} {b : ℤ}
    (hind : iIndepFun (fun i : Fin N ↦ r i) μ)
    (hfair : ∀ i < N, ∀ e, μ (r i ⁻¹' {e}) = 2⁻¹) :
    BinaryFiltrationThrough μ
      ((binaryFiltration hr).comp (τ := fun j : ℤ ↦ min j N)
        (monotone_id.min monotone_const))
      b := by
  refine BinaryFiltrationThrough.mono ⟨N, r, by omega, hr, hind, hfair, fun j _ ↦ ?_⟩
    (le_max_left b N)
  have hmin : (min j (N : ℤ)).toNat = min j.toNat N := by omega
  have hspace : ((binaryFiltration hr).comp (τ := fun j : ℤ ↦ min j N)
      (monotone_id.min monotone_const)) j =
      MeasurableSpace.comap (bitPrefix r (min j.toNat N)) inferInstance := by
    rw [Filtration.comp_apply, binaryFiltration_apply, hmin]
  rw [hspace]
  exact ⟨fun s hs ↦ ⟨s, hs, .rfl⟩, fun s hs ↦ ⟨s, hs, .rfl⟩⟩

/-- A Paley–Walsh filtration is a finite binary filtration through every horizon. -/
theorem IsPaleyWalshFiltration.binaryFiltrationThrough {F : Filtration ℤ m}
    {r : ℕ → Ω → Bool} (hF : IsPaleyWalshFiltration μ F r) (b : ℤ) :
    BinaryFiltrationThrough μ F b := by
  refine ⟨b.toNat, r, le_rfl, hF.measurable, hF.iIndepFun.precomp Fin.val_injective,
    fun i _ ↦ hF.measure_preimage_singleton i, fun j hj ↦ ?_⟩
  rw [min_eq_left (Int.toNat_le_toNat hj)]
  exact ⟨hF.exists_ae_eq_comap j, hF.exists_ae_eq_of_comap j⟩

end TauCeti
