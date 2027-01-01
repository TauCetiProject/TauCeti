/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Slice.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Distribution.Mass.Measurable
import TauCeti.Analysis.Normed.Module.Alternating.SecondCountable
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Ordered iterated slicing of currents

A current `T` of degree `k + r` on an open set `Ω` can be sliced successively by functions
`u₀, …, u_{r - 1} : E → ℝ` at levels `y₀, …, y_{r - 1}`. The **iterated slice** is the `k`-current
given recursively by

`⟨T, (u₀, …, u_{r - 1}), y⟩ = ⟨⟨T, u₀, y₀⟩, (u₁, …, u_{r - 1}), (y₁, …, y_{r - 1})⟩`

and `⟨T, (), ()⟩ = T`, so the functions are used in the order in which they are listed. The
comparison with slicing by the map `(u₀, …, u_{r - 1}) : E → ℝʳ` is not treated here.

An iterated slice of a normal current is only well behaved for almost every `y`: a slice `⟨T, u, t⟩`
has finite mass for almost every `t`, but not for every `t`, and slicing is meaningful only for
currents of locally finite mass. Passing from almost every level of each single slicing to almost
every `y ∈ ℝʳ` uses that the slices depend measurably on their levels.

## Main declarations

* `Distribution.iteratedSlice`: the iterated slice `⟨T, u, y⟩`, for `u : Fin r → E → ℝ` and
  `y : Fin r → ℝ`.
* `Distribution.iteratedSlice_succ`, `Distribution.iteratedSlice_succ_last`: splitting off the first
  or the last slicing.
* `Distribution.iteratedSlice_comp_extDerivCLM`: the boundary law `∂⟨T, u, y⟩ = (-1)ʳ ⟨∂T, u, y⟩`.
* `Distribution.measurable_iteratedSlice_apply`, `Distribution.measurable_mass_iteratedSlice`: an
  iterated slice, and its mass, depend measurably on the levels.
* `Distribution.ae_iteratedSlice_of_ae_slice`: a property of currents that passes to almost every
  slice, and is null-measurable in families, passes to almost every iterated slice.
* `Distribution.ae_isNormal_iteratedSlice_of_lipschitzOnWith`: almost every iterated slice of a
  normal current by Lipschitz functions is normal.
* `Distribution.ae_dsupport_iteratedSlice_subset_of_lipschitzOnWith`: almost every one is supported
  in `spt T ∩ {u = y}`.
* `Distribution.lintegral_mass_iteratedSlice_le_mul_mass_of_lipschitzOnWith`: the slicing inequality
  `∫ M(⟨T, u, y⟩) dy ≤ (k + 1) ⋯ (k + r) L₀ ⋯ L_{r - 1} M(T)`.

## References

* H. Federer, *Geometric Measure Theory*, §4.2.1 (slicing normal currents by a Lipschitz
  function).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter TestFunction
open scoped ENNReal NNReal Distributions

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {k r n : ℕ}

/-! ### Definition and algebraic rules -/

/-- The **iterated slice** `⟨T, (u₀, …, u_{r - 1}), (y₀, …, y_{r - 1})⟩` of a current `T` of degree
`n = k + r`, a `k`-current. It is `T` for `r = 0`, and otherwise the iterated slice of
`⟨T, u₀, y₀⟩` by the remaining functions. The degree of `T` is a variable `n` with a proof of
`k + r = n`, so that the same functions can slice `T` and its boundary. -/
def iteratedSlice : ∀ {r n : ℕ}, k + r = n → (𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ) →
    (Fin r → E → ℝ) → (Fin r → ℝ) → (𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
  | 0, _, rfl, T, _, _ => T
  | _ + 1, _, rfl, T, u, y =>
    iteratedSlice rfl (slice T (u 0) (y 0)) (Fin.tail u) (Fin.tail y)

/-- Slicing by no function gives back the current. -/
@[simp]
theorem iteratedSlice_finZero (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) (u : Fin 0 → E → ℝ)
    (y : Fin 0 → ℝ) : iteratedSlice (add_zero k) T u y = T :=
  (rfl)

/-- The iterated slice is obtained by slicing first by the first function. -/
theorem iteratedSlice_succ (h : k + r = n) (T : 𝓓(Ω, E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] ℝ)
    (u : Fin (r + 1) → E → ℝ) (y : Fin (r + 1) → ℝ) :
    iteratedSlice (congrArg Nat.succ h) T u y =
      iteratedSlice h (slice T (u 0) (y 0)) (Fin.tail u) (Fin.tail y) := by
  subst h
  rfl

/-- The iterated slice by one function is the slice. -/
@[simp]
theorem iteratedSlice_finOne (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ) (u : Fin 1 → E → ℝ)
    (y : Fin 1 → ℝ) : iteratedSlice rfl T u y = slice T (u 0) (y 0) :=
  (iteratedSlice_succ (add_zero k) T u y).trans (iteratedSlice_finZero _ _ _)

/-- The iterated slice is obtained by slicing last by the last function. -/
theorem iteratedSlice_succ_last (h : k + (r + 1) = n) (h' : k + 1 + r = n)
    (T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ) (u : Fin (r + 1) → E → ℝ) (y : Fin (r + 1) → ℝ) :
    iteratedSlice h T u y =
      slice (iteratedSlice h' T (Fin.init u) (Fin.init y)) (u (Fin.last r)) (y (Fin.last r)) := by
  induction r generalizing n with
  | zero =>
    subst h
    exact iteratedSlice_finOne T u y
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨k + (r + 1), h.symm⟩
    rw [iteratedSlice_succ (by lia), iteratedSlice_succ (by lia), ih (by lia) (by lia),
      Fin.tail_init_eq_init_tail, Fin.tail_init_eq_init_tail]
    simp [Fin.init, Fin.tail]

/-- Iterated slices of the zero current are zero. -/
@[simp]
theorem iteratedSlice_zero (h : k + r = n) (u : Fin r → E → ℝ) (y : Fin r → ℝ) :
    iteratedSlice h (0 : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ) u y = 0 := by
  subst h
  induction r with
  | zero => exact iteratedSlice_finZero _ _ _
  | succ r ih => rw [iteratedSlice_succ rfl, slice_zero, ih]

/-- Iterated slicing commutes with real multiples. -/
@[simp]
theorem iteratedSlice_smul (h : k + r = n) (a : ℝ) (T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ)
    (u : Fin r → E → ℝ) (y : Fin r → ℝ) :
    iteratedSlice h (a • T) u y = a • iteratedSlice h T u y := by
  subst h
  induction r with
  | zero => rfl
  | succ r ih => rw [iteratedSlice_succ rfl, iteratedSlice_succ rfl, slice_smul, ih]

/-- Iterated slicing commutes with negation. -/
@[simp]
theorem iteratedSlice_neg (h : k + r = n) (T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ)
    (u : Fin r → E → ℝ) (y : Fin r → ℝ) :
    iteratedSlice h (-T) u y = -iteratedSlice h T u y := by
  rw [← neg_one_smul ℝ T, iteratedSlice_smul]
  ext φ
  simp

/-- **The boundary of an iterated slice.** `∂⟨T, u, y⟩ = (-1)ʳ ⟨∂T, u, y⟩` for slicing by `r`
functions. -/
theorem iteratedSlice_comp_extDerivCLM (h : k + 1 + r = n + 1) (h' : k + r = n)
    (T : 𝓓(Ω, E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] ℝ) (u : Fin r → E → ℝ) (y : Fin r → ℝ) :
    iteratedSlice h T u y ∘L extDerivCLM =
      (-1 : ℝ) ^ r • iteratedSlice h' (T ∘L extDerivCLM) u y := by
  induction r generalizing n with
  | zero =>
    subst h'
    rw [pow_zero, one_smul, iteratedSlice_finZero]
    exact congrArg (· ∘L extDerivCLM) (iteratedSlice_finZero T u y)
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨k + r, h'.symm⟩
    rw [iteratedSlice_succ (by lia), iteratedSlice_succ (by lia), ih (by lia) (by lia),
      slice_comp_extDerivCLM, iteratedSlice_neg, pow_succ]
    ext φ
    simp

/-! ### Measurability in the levels -/

section Measurable

variable [SecondCountableTopology F] {α : Type*} [MeasurableSpace α]

/-- **Iterated slices are measurable in the levels.** If `a ↦ T a φ` is measurable for every test
form `φ`, then `⟨T a, u, y⟩ φ` is measurable in `(a, y)`. -/
theorem measurable_iteratedSlice_apply (h : k + r = n)
    {T : α → 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ} (hT : ∀ φ, Measurable fun a => T a φ)
    (u : Fin r → E → ℝ) (φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    Measurable fun p : α × (Fin r → ℝ) => iteratedSlice h (T p.1) u p.2 φ := by
  subst h
  induction r generalizing α with
  | zero => exact (hT φ).comp measurable_fst
  | succ r ih =>
    simp_rw [iteratedSlice_succ rfl]
    have h := ih (u := Fin.tail u) (T := fun p : α × ℝ => slice (T p.1) (u 0) p.2)
      (hT := fun ψ => measurable_slice_apply hT (u 0) ψ)
    exact h.comp (f := fun p : α × (Fin (r + 1) → ℝ) => ((p.1, p.2 0), Fin.tail p.2)) (by
      unfold Fin.tail
      fun_prop)

/-- The mass of an iterated slice is a measurable function of the levels. -/
theorem measurable_mass_iteratedSlice (h : k + r = n) (T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ)
    (u : Fin r → E → ℝ) : Measurable fun y => mass (iteratedSlice h T u y) := by
  by_cases hE : FiniteDimensional ℝ E
  · exact measurable_mass fun φ => (measurable_iteratedSlice_apply h (T := fun _ : Unit => T)
      (fun _ => measurable_const) u φ).comp (measurable_prodMk_left (x := ()))
  · simp [mass_eq_zero_of_not_finiteDimensional hE]

/-- **Properties of almost every iterated slice.** Let `P` be a property of currents that holds on a
null-measurable set of parameters for every weakly measurable family of `k`-currents, and that
passes from a current to almost every slice by each function `uᵢ`. If `P` holds for `T`, then it
holds for the iterated slice `⟨T, u, y⟩` for almost every `y ∈ ℝʳ`. -/
theorem ae_iteratedSlice_of_ae_slice {P : ∀ {m : ℕ}, (𝓓(Ω, E [⋀^Fin m]→L[ℝ] F) →L[ℝ] ℝ) → Prop}
    (hP : ∀ (s : ℕ) (S : ℝ × (Fin s → ℝ) → 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ),
      (∀ φ, Measurable fun p => S p φ) → NullMeasurableSet {p | P (S p)})
    (h : k + r = n) {T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ} (hT : P T) {u : Fin r → E → ℝ}
    (hu : ∀ (i : Fin r) {m : ℕ} (S : 𝓓(Ω, E [⋀^Fin (m + 1)]→L[ℝ] F) →L[ℝ] ℝ), P S →
      ∀ᵐ t, P (slice S (u i) t)) :
    ∀ᵐ y, P (iteratedSlice h T u y) := by
  subst h
  induction r with
  | zero => exact .of_forall fun y => by rwa [iteratedSlice_finZero]
  | succ r ih =>
    have hS := hP r (fun p => iteratedSlice rfl (slice T (u 0) p.1) (Fin.tail u) p.2)
      fun φ => measurable_iteratedSlice_apply rfl (measurable_slice_apply_level T (u 0)) _ φ
    have hprod : ∀ᵐ p : ℝ × (Fin r → ℝ),
        P (iteratedSlice rfl (slice T (u 0) p.1) (Fin.tail u) p.2) := by
      refine (Measure.ae_prod_iff_ae_ae₀ hS).2 ?_
      filter_upwards [hu 0 T hT] with t ht using ih (fun i => hu i.succ) ht
    filter_upwards [(volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).quasiMeasurePreserving.ae
      hprod] with y hy
    rw [iteratedSlice_succ rfl]
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.removeNth_zero] using hy

end Measurable

/-- **An iterated slice is supported in the support of the current**, for all levels and without
hypotheses on `T` or `u`. -/
theorem dsupport_iteratedSlice_subset_dsupport (h : k + r = n)
    (T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ) (u : Fin r → E → ℝ) (y : Fin r → ℝ) :
    dsupport (iteratedSlice h T u y) ⊆ dsupport T := by
  subst h
  induction r with
  | zero => rw [iteratedSlice_finZero]
  | succ r ih =>
    rw [iteratedSlice_succ rfl]
    exact (ih _ _ _).trans (dsupport_slice_subset_dsupport T (u 0) (y 0))

/-! ### Slicing normal currents by Lipschitz functions -/

/-- All the successive slices `⟨T, (u₀, …, uᵢ), (y₀, …, yᵢ)⟩` for `i < r` are normal. -/
private def AllSlicesNormal : ∀ {r : ℕ}, (𝓓(Ω, E [⋀^Fin (k + r)]→L[ℝ] F) →L[ℝ] ℝ) →
    (Fin r → E → ℝ) → (Fin r → ℝ) → Prop
  | 0, _, _, _ => True
  | _ + 1, T, u, y =>
    IsNormal (slice T (u 0) (y 0)) ∧ AllSlicesNormal (slice T (u 0) (y 0)) (Fin.tail u) (Fin.tail y)

private theorem measurableSet_allSlicesNormal [SecondCountableTopology F] {α : Type*}
    [MeasurableSpace α] {T : α → 𝓓(Ω, E [⋀^Fin (k + r)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : ∀ φ, Measurable fun a => T a φ) (u : Fin r → E → ℝ) :
    MeasurableSet {p : α × (Fin r → ℝ) | AllSlicesNormal (T p.1) u p.2} := by
  induction r generalizing α with
  | zero => simp [AllSlicesNormal]
  | succ r ih =>
    have hS (ψ) : Measurable fun p : α × ℝ => slice (T p.1) (u 0) p.2 ψ :=
      measurable_slice_apply hT (u 0) ψ
    have hg : Measurable fun p : α × (Fin (r + 1) → ℝ) => ((p.1, p.2 0), Fin.tail p.2) := by
      unfold Fin.tail
      fun_prop
    exact hg ((measurable_fst (measurableSet_isNormal hS)).inter (ih hS (Fin.tail u)))

/-- For Lipschitz functions, almost every `y` makes all the successive slices normal. -/
private theorem ae_allSlicesNormal [SecondCountableTopology F]
    {T : 𝓓(Ω, E [⋀^Fin (k + r)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T) {u : Fin r → E → ℝ}
    {L : Fin r → ℝ≥0} (hu : ∀ i, LipschitzOnWith (L i) (u i) Ω) :
    ∀ᵐ y, AllSlicesNormal T u y := by
  induction r with
  | zero => simp [AllSlicesNormal]
  | succ r ih =>
    have hS (ψ) : Measurable fun t => slice T (u 0) t ψ :=
      (measurable_slice_apply (T := fun _ : Unit => T) (fun _ => measurable_const) (u 0) ψ).comp
        (measurable_prodMk_left (x := ()))
    have h : ∀ᵐ p : ℝ × (Fin r → ℝ), IsNormal (slice T (u 0) p.1) ∧
        AllSlicesNormal (slice T (u 0) p.1) (Fin.tail u) p.2 := by
      refine (Measure.ae_prod_iff_ae_ae ((measurable_fst (measurableSet_isNormal hS)).inter
        (measurableSet_allSlicesNormal hS (Fin.tail u)))).2 ?_
      filter_upwards [ae_isNormal_slice_of_lipschitzOnWith hT (hu 0)] with t ht
      filter_upwards [ih ht fun i => hu i.succ] with z hz using ⟨ht, hz⟩
    exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).quasiMeasurePreserving.ae h

private theorem AllSlicesNormal.dsupport_subset {T : 𝓓(Ω, E [⋀^Fin (k + r)]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsNormal T) {u : Fin r → E → ℝ} (hu : ∀ i, Continuous (u i)) {y : Fin r → ℝ}
    (h : AllSlicesNormal T u y) :
    dsupport (iteratedSlice rfl T u y) ⊆ dsupport T ∩ {x | ∀ i, u i x = y i} := by
  induction r with
  | zero => exact fun x hx => ⟨hx, finZeroElim⟩
  | succ r ih =>
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := ih h.1 (fun i => hu i.succ) h.2 hx
    obtain ⟨hx₃, hx₄⟩ := dsupport_slice_subset hT.isLocallyNormal (hu 0) (y 0) hx₁
    exact ⟨hx₃, Fin.cases hx₄ hx₂⟩

/-- **Iterated slices of normal currents are normal.** If `T` is a normal current and the functions
`uᵢ` are Lipschitz on `Ω`, then `⟨T, u, y⟩` is a normal current for almost every `y ∈ ℝʳ`. -/
theorem ae_isNormal_iteratedSlice_of_lipschitzOnWith [SecondCountableTopology F] (h : k + r = n)
    {T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T) {u : Fin r → E → ℝ}
    {L : Fin r → ℝ≥0} (hu : ∀ i, LipschitzOnWith (L i) (u i) Ω) :
    ∀ᵐ y, IsNormal (iteratedSlice h T u y) := by
  exact ae_iteratedSlice_of_ae_slice (P := fun {_} S => IsNormal S)
    (fun _ _ hS => (measurableSet_isNormal hS).nullMeasurableSet) h hT
    fun i _ _ hS => ae_isNormal_slice_of_lipschitzOnWith hS (hu i)

/-- **Support of an iterated slice.** If `T` is a normal current and the functions `uᵢ` are
continuous, and Lipschitz on `Ω`, then for almost every `y ∈ ℝʳ` the slice `⟨T, u, y⟩` is supported
in the part of the support of `T` where `u₀ = y₀, …, u_{r - 1} = y_{r - 1}`. -/
theorem ae_dsupport_iteratedSlice_subset_of_lipschitzOnWith [SecondCountableTopology F]
    (h : k + r = n)
    {T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T) {u : Fin r → E → ℝ}
    (huc : ∀ i, Continuous (u i)) {L : Fin r → ℝ≥0} (hu : ∀ i, LipschitzOnWith (L i) (u i) Ω) :
    ∀ᵐ y, dsupport (iteratedSlice h T u y) ⊆ dsupport T ∩ {x | ∀ i, u i x = y i} := by
  subst h
  filter_upwards [ae_allSlicesNormal hT hu] with y hy using hy.dsupport_subset hT huc

/-- **The slicing inequality for iterated slices.** If `T` is a normal current of degree `k + r` and
`uᵢ` is `Lᵢ`-Lipschitz on `Ω`, then
`∫ M(⟨T, u, y⟩) dy ≤ (k + 1) ⋯ (k + r) L₀ ⋯ L_{r - 1} M(T)`. -/
theorem lintegral_mass_iteratedSlice_le_mul_mass_of_lipschitzOnWith (h : k + r = n)
    {T : 𝓓(Ω, E [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ}
    (hT : IsNormal T) {u : Fin r → E → ℝ} {L : Fin r → ℝ≥0}
    (hu : ∀ i, LipschitzOnWith (L i) (u i) Ω) :
    ∫⁻ y, mass (iteratedSlice h T u y) ≤ (k + 1).ascFactorial r * (∏ i, (L i : ℝ≥0∞)) * mass T := by
  subst h
  induction r with
  | zero => simp [volume_pi]
  | succ r ih =>
    set C : ℝ≥0∞ := (k + 1).ascFactorial r * ∏ i : Fin r, (L i.succ : ℝ≥0∞)
    have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.coe_ne_top)
    calc ∫⁻ y, mass (iteratedSlice rfl T u y)
        = ∫⁻ p : ℝ × (Fin r → ℝ), mass (iteratedSlice rfl (slice T (u 0) p.1) (Fin.tail u) p.2) :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _) fun p =>
              mass (iteratedSlice rfl (slice T (u 0) p.1) (Fin.tail u) p.2)
      _ ≤ ∫⁻ t, ∫⁻ z, mass (iteratedSlice rfl (slice T (u 0) t) (Fin.tail u) z) :=
          lintegral_prod_le _
      _ ≤ ∫⁻ t, C * mass (slice T (u 0) t) := lintegral_mono_ae <| by
          filter_upwards [ae_isNormal_slice_of_lipschitzOnWith hT (hu 0)] with t ht
          exact ih (hT := ht) (hu := fun i => hu i.succ)
      _ ≤ C * (((k + r : ℕ) + 1) * L 0 * mass T) := by
          rw [lintegral_const_mul' _ _ hC]
          gcongr
          exact lintegral_mass_slice_le_mul_mass_of_lipschitzOnWith hT.isLocallyNormal (hu 0)
      _ = _ := by
          rw [Nat.ascFactorial_succ, Fin.prod_univ_succ]
          push_cast
          ring

end Distribution
