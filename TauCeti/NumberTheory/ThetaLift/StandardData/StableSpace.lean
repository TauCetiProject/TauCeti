/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.NumberTheory.ThetaLift.StandardData.GaussSum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.Topology.Algebra.Module.Nakayama
import TauCeti.Topology.Instances.Matrix.LocallyConstant
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Stable spaces containing a standard column datum

Let `O` be a compact subring of a Hausdorff commutative topological ring `A`, such as the integers
of a finite product of nonarchimedean local fields, let `ϖ` be a unit of `A` whose powers tend to
`0`, and let `χ` be a character of `O`. A function `Ψ` on `(b ⊕ a) × b` matrices has a matched
function `Φ` over `O` (`Subring.AreMatrixPartners`) when both are supported on blocks of
`GL_{b ⊕ a}(O)` and `Φ (rows of k⁻¹) = χ (det k) Ψ (columns of k)`. The standard column datum `Ψ_s`
of an integral matrix `s` is `χ⁻¹ (det (s y))` at integral `y` and `0` elsewhere
(`Subring.standardColDatum`).

Let `P` be a space of functions that is stable under translation by `GL_{b ⊕ a}(A)`. If `P`
contains a locally constant function that agrees with `Ψ_s` wherever it does not vanish and does
not vanish at the first columns `x` of some `j ∈ GL_{b ⊕ a}(O)`, then `P` contains
every locally constant `Ψ` with a matched function. The proof averages the translates of that
function over `GL_{b ⊕ a}(O)`, with weights `Ψ (k x)`; the average is a positive multiple of `Ψ`.

The Gauss sums of shears of `Subring.exists_mem_span_shear_standardColDatum` give a vanishing
criterion under more hypotheses. Suppose that `ϖ ∈ O`, that `χ` is tame, meaning that `χ⁻¹` is
inflated from a primitive character of the finite ring `O / ϖ O`, that `ψ` is an additive character
of `A` with conductor `O`, and that `P` consists of locally constant functions. Let `s, s', u, k` be
integral with `s u = 0`, `s' u = 1` and `s k = 1`, and let the shears of `Ψ_s` be the functions
`y ↦ Ψ_s (y + u z s y)`, `z` a `b × b` matrix. If `P` contains whatever the shear characters off
`GL_b(O)` kill in the span of the shears of `Ψ_s`, then `P` contains every such `Ψ`.

## Main results

In the setting of the first paragraph:

* `Subring.mem_of_areMatrixPartners_of_standardColDatum`: a translation-stable space that contains
  a locally constant function with the values `0` and `Ψ_s`, not vanishing at `x` as above, contains
  every locally constant function with a matched function.
* `Subring.mem_of_areMatrixPartners_of_shear`: the vanishing criterion, for `ϖ ∈ O`, tame `χ`, `ψ`
  of conductor `O`, integral `s, s', u, k` with `s u = 0`, `s' u = 1`, `s k = 1`, and a
  translation-stable space of locally constant functions that contains what the shear characters
  off `GL_b(O)` kill in the span of the shears of `Ψ_s`.
* `Subring.mem_of_areMatrixPartners_of_compactlySupported`: the form for a space of locally
  constant functions with compact support on `n × b`, stable under `GL_n(A)` acting by `g ⊗ 1`: if
  it contains a function that reads along `σ : b ⊕ a ≃ n` as one with the values `0` and `Ψ_s`, not
  vanishing at `x`, it contains every function that reads as a function with a matched function. For
  example, the space can be the kernel of an equivariant linear map.

## References

Adapted from `New.Exchange.match_mul_stdColDatum_translate`,
`New.Exchange.match_mem_of_stdColDatum` and
`New.Exchange.IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `A` is a finite product of local fields
and `O` its integers, the averaged function is `r · Ψ_s` with `r` integer valued, and the weights
are normalized with `|χ| = 1`. Here `A` is any Hausdorff commutative topological ring, the averaged
function takes the values `0` and `Ψ_s`, no bound on `χ` is used, and the average is over a left
Haar measure, with the orbit of `x` reached by left translation.

`Subring.mem_of_areMatrixPartners_of_compactlySupported` is adapted from the proof of
`New.Exchange.thetaLarge_eq_smul_of_areMatched` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository and commit, where
`match_mem_of_stdColDatum` is applied to the kernel of an equivariant lift; here the space is any
one that is stable under the translations, and the functions are read along `σ`.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup MeasureTheory Filter Topology

namespace Subring

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {O : Subring A}

section Average

/-- Let `T k` be a locally constant family of functions in a space `P`, indexed by a compact
group, and let `w k T k = ρ k Ψ` with real weights `ρ k y` that are nonnegative at a point `z₀`,
positive at `k = 1`, and translates of the weights at `z₀` wherever `Ψ` does not vanish. Then `Ψ`
lies in `P`: the mean of the `w k T k` over the Haar measure is a positive multiple of `Ψ`. -/
private theorem mem_of_forall_mul_eq {G Z : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {P : Submodule ℂ (Z → ℂ)} {Ψ : Z → ℂ}
    {T : G → Z → ℂ} {w : G → ℂ} {ρ : G → Z → ℝ} {z₀ : Z} (hT : IsLocallyConstant T)
    (hw : IsLocallyConstant w) (hT_mem : ∀ k, T k ∈ P)
    (hkey : ∀ k y, w k * T k y = (ρ k y : ℂ) * Ψ y) (hρ : IsLocallyConstant fun k ↦ ρ k z₀)
    (hρ_nonneg : ∀ k, 0 ≤ ρ k z₀) (hρ_one : ρ 1 z₀ ≠ 0)
    (h_orbit : ∀ y, Ψ y ≠ 0 → ∃ m : G, ∀ k, ρ k y = ρ (m * k) z₀) : Ψ ∈ P := by
  borelize G
  let μ : Measure G := Measure.haar
  have h_mem : (fun y ↦ ∫ k, w k * T k y ∂μ) ∈ P :=
    ((hw.comp fun v (_ : Z) ↦ v).mul hT).integral_apply_mem
      (.of_forall fun k ↦ P.smul_mem (w k) (hT_mem k))
  have h_eq : (fun y ↦ ∫ k, w k * T k y ∂μ) = ((∫ k, ρ k z₀ ∂μ : ℝ) : ℂ) • Ψ := by
    funext y
    simp only [hkey, Pi.smul_apply, smul_eq_mul]
    rw [integral_mul_const, integral_complex_ofReal]
    by_cases hy : Ψ y = 0
    · simp [hy]
    obtain ⟨m, hm⟩ := h_orbit y hy
    simp only [hm]
    rw [integral_mul_left_eq_self (fun k ↦ ρ k z₀) m]
  have hpos : 0 < ∫ k, ρ k z₀ ∂μ :=
    hρ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      hρ_nonneg hρ_one
  rw [← P.smul_mem_iff (show ((∫ k, ρ k z₀ ∂μ : ℝ) : ℂ) ≠ 0 by exact_mod_cast hpos.ne'), ← h_eq]
  exact h_mem

variable {b a : Type*} [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The key identity of the average: let `Ψ` be matched, invariant under translation by `u` times
integral matrices, let `p` take at each point the value `0` or the value of the standard column
datum of `s`, and let `d = x s + u⁻¹ (1 - x s)` with `s d = s` and `x` the first columns of `j`.
Then `Ψ (k x) p (d w) = [p (d w) ≠ 0] Ψ (k w)` for every integral invertible `k`. -/
private theorem match_mul_translate_eq {χ : MulChar O ℂ} {Φ : Matrix a (b ⊕ a) A → ℂ}
    {Ψ : Matrix (b ⊕ a) b A → ℂ} (h : O.AreMatrixPartners χ Φ Ψ) {u : Aˣ}
    (hu : ∀ (t : Matrix (b ⊕ a) b O) (y : Matrix (b ⊕ a) b A),
      Ψ ((u : A) • t.map Subtype.val + y) = Ψ y)
    {s : Matrix b (b ⊕ a) O} {x : Matrix (b ⊕ a) b O} {j : GL (b ⊕ a) O}
    (hj : (j : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ = x)
    {p : Matrix (b ⊕ a) b A → ℂ} (hp : ∀ y, p y = 0 ∨ p y = O.standardColDatum χ s y)
    {d : Matrix (b ⊕ a) (b ⊕ a) A}
    (hd : d = x.map Subtype.val * s.map Subtype.val +
      (↑u⁻¹ : A) • (1 - x.map Subtype.val * s.map Subtype.val))
    (hsd : s.map Subtype.val * d = s.map Subtype.val)
    (k : GL (b ⊕ a) O) (w : Matrix (b ⊕ a) b A) :
    Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val * x.map Subtype.val) * p (d * w) =
      (if p (d * w) = 0 then 0 else 1) *
        Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val * w) := by
  set X := x.map Subtype.val with hX
  set S := s.map Subtype.val with hS
  split_ifs with h0
  · rw [h0, mul_zero, zero_mul]
  rw [one_mul]
  have hpz : p (d * w) = O.standardColDatum χ s (d * w) := (hp _).resolve_left h0
  obtain ⟨z₀, hz₀, hdet⟩ := (O.standardColDatum_ne_zero_iff χ s).1 (hpz ▸ h0)
  -- `s` does not see `d`, so `s z₀ = s w`, and `w` is `x s z₀` modulo `u`.
  set g := s * z₀ with hg
  have hSw : S * w = g.map Subtype.val := by
    rw [hg, map_val_mul, hz₀, ← hS, ← Matrix.mul_assoc, hsd]
  have hw : w = (u : A) • (z₀ - x * g).map Subtype.val + (x * g).map Subtype.val := by
    have h₁ : (u : A) • (d * w) = w - (1 - (u : A)) • (X * (S * w)) := by
      rw [hd, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        smul_add, smul_smul, Units.mul_inv]
      module
    rw [← hz₀, hSw] at h₁
    rw [Matrix.map_sub _ (fun _ _ ↦ rfl), smul_sub, h₁, map_val_mul x g, ← hX]
    module
  have hΨw : Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val * w) =
      Ψ (((k : Matrix (b ⊕ a) (b ⊕ a) O) * x * g).map Subtype.val) := by
    have hk : (k : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val * w =
        (u : A) • ((k : Matrix (b ⊕ a) (b ⊕ a) O) * (z₀ - x * g)).map Subtype.val +
          ((k : Matrix (b ⊕ a) (b ⊕ a) O) * x * g).map Subtype.val := by
      rw [hw]
      simp only [Matrix.mul_add, Matrix.mul_smul, map_val_mul, Matrix.mul_assoc]
    rw [hk]
    exact hu _ _
  -- the right translation by `g` of the matched `Ψ` multiplies it by `χ⁻¹ (det g)`
  let U : GL b O := GeneralLinearGroup.mk'' g hdet
  have hcol := h.col_mul_right (k * j) U
  have hkj : ((k * j : GL (b ⊕ a) O) : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ =
      (k : Matrix (b ⊕ a) (b ⊕ a) O) * x := by
    rw [← hj, Units.val_mul, Matrix.toCols₁_mul]
  rw [hkj] at hcol
  rw [GeneralLinearGroup.val_mk'', ← hΨw] at hcol
  rw [hpz, ← hz₀, standardColDatum_map, ← hg, ← map_val_mul, ← hcol, mul_comm (χ _), mul_assoc,
    mul_inv_cancel₀ ((hdet.map χ).ne_zero), mul_one]

/-- The case `s x = 1` of `mem_of_areMatrixPartners_of_standardColDatum`. -/
private theorem mem_of_areMatrixPartners_of_standardColDatum_of_mul_eq_one [T2Space A]
    (hOc : IsCompact (O : Set A)) {ϖ : Aˣ} (hϖ : Tendsto (fun c : ℕ ↦ (ϖ : A) ^ c) atTop (𝓝 0))
    {P : Submodule ℂ (Matrix (b ⊕ a) b A → ℂ)}
    (hP : ∀ g : GL (b ⊕ a) A, ∀ f ∈ P, (fun y ↦ f (g.val * y)) ∈ P)
    {χ : MulChar O ℂ} {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : Matrix (b ⊕ a) b A → ℂ}
    (h : O.AreMatrixPartners χ Φ Ψ) (hΨ : IsLocallyConstant Ψ)
    {s : Matrix b (b ⊕ a) O} {x : Matrix (b ⊕ a) b O} {j : GL (b ⊕ a) O}
    (hj : (j : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ = x) (hsx : s * x = 1)
    {p : Matrix (b ⊕ a) b A → ℂ} (hpP : p ∈ P) (hpc : IsLocallyConstant p)
    (hp : ∀ y, p y = 0 ∨ p y = O.standardColDatum χ s y) (hpx : p (x.map Subtype.val) ≠ 0) :
    Ψ ∈ P := by
  classical
  have : CompactSpace O := isCompact_iff_compactSpace.1 hOc
  -- The integral matrices are compact, and `Ψ` and `p` vanish off them.
  have hK : IsCompact (Set.range fun t : Matrix (b ⊕ a) b O ↦ t.map Subtype.val) :=
    isCompact_range (continuous_id.matrix_map continuous_subtypeVal)
  obtain ⟨c, hc⟩ := (hΨ.eventually_forall_smul_add_eq hK (a := 0) (fun y hy ↦ not_not.1 fun h0 ↦
    hy ((h.col_support y h0).elim fun _ hk ↦ ⟨_, hk⟩)) hK hϖ).exists
  set u : Aˣ := ϖ ^ c with hu_def
  have hu (t : Matrix (b ⊕ a) b O) (y : Matrix (b ⊕ a) b A) :
      Ψ ((u : A) • t.map Subtype.val + y) = Ψ y := by
    simpa [hu_def] using hc _ ⟨t, rfl⟩ y
  set X := x.map Subtype.val with hX
  have hSX : s.map Subtype.val * X = 1 := by
    rw [hX, ← map_val_mul, hsx, Matrix.map_one _ rfl rfl]
  -- `d = x s + u⁻¹ (1 - x s)` fixes `x` and expands the kernel of `s` by `u⁻¹`.
  obtain ⟨d, hd, hdX, hSd⟩ := exists_val_eq_mul_add_smul_one_sub_mul hSX u⁻¹
  -- Average the translates `T k = p (d k⁻¹ ·)` over `k ∈ GL_{b ⊕ a}(O)`, with weights `Ψ (k x)`.
  let φ := Matrix.GeneralLinearGroup.map (n := b ⊕ a) O.subtype
  have hφ (k : GL (b ⊕ a) O) :
      (φ k).val = (k : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val := by
    rw [GeneralLinearGroup.val_map_apply, coe_subtype]
  have hφc : Continuous φ :=
    Continuous.generalLinearGroup_map (f := O.subtype) continuous_subtypeVal
  let T (k : GL (b ⊕ a) O) (y : Matrix (b ⊕ a) b A) : ℂ := p ((d * φ k⁻¹).val * y)
  have hT : IsLocallyConstant T :=
    (hpc.generalLinearGroup_mul hK (a := 0) fun y hy ↦ not_not.1 fun h0 ↦ hy <| by
      obtain ⟨y₀, hy₀, -⟩ := (O.standardColDatum_ne_zero_iff χ s).1
        (((hp y).resolve_left h0).symm ▸ h0)
      exact ⟨y₀, hy₀⟩).comp_continuous (continuous_const.mul (hφc.comp continuous_inv))
  let ρ (k : GL (b ⊕ a) O) (y : Matrix (b ⊕ a) b A) : ℝ := if T k y = 0 then 0 else 1
  have key (k : GL (b ⊕ a) O) (y : Matrix (b ⊕ a) b A) :
      Ψ ((φ k).val * X) * T k y = (ρ k y : ℂ) * Ψ y := by
    have := match_mul_translate_eq h hu hj hp hd hSd k ((φ k⁻¹).val * y)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hφ, ← Units.val_mul (φ k), ← map_mul,
      mul_inv_cancel, map_one, Units.val_one, Matrix.one_mul] at this
    simp only [T, ρ, Units.val_mul, Matrix.mul_assoc] at this ⊢
    rw [this]
    split_ifs <;> simp
  refine mem_of_forall_mul_eq hT ?_ (fun k ↦ hP _ p hpP) key
    ((hT.comp fun f ↦ f X).comp fun v : ℂ ↦ if v = 0 then (0 : ℝ) else 1)
    (fun k ↦ by simp only [ρ]; split_ifs <;> norm_num) (by simp [ρ, T, hdX, hpx]) fun y hy ↦ ?_
  · exact hΨ.comp_continuous ((Units.continuous_val.comp hφc).matrix_mul continuous_const)
  -- the support of `Ψ` is the orbit of `x`
  obtain ⟨l, hl⟩ := h.col_support y hy
  refine ⟨(l * j⁻¹)⁻¹, fun k ↦ ?_⟩
  have hy' : y = (φ (l * j⁻¹)).val * X := by
    rw [← hl, hX, ← hj, hφ, ← map_val_mul, ← Matrix.toCols₁_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  simp only [hy', ρ, T, _root_.mul_inv_rev, inv_inv, map_mul, Units.val_mul, Matrix.mul_assoc]

/-- Let `O` be a compact subring of a Hausdorff commutative topological ring `A`, let `ϖ` be a unit
whose powers tend to `0`, and let `P` be a space of functions on `(b ⊕ a) × b` matrices that is
stable under translation by `GL_{b ⊕ a}(A)`. Suppose that `P` contains a locally constant function
`p` that takes at every point either the value `0` or the value of the standard column datum of
`s`, and that does not vanish at the first columns `x` of some `j ∈ GL_{b ⊕ a}(O)`. Then `P`
contains every locally constant `Ψ` that has a matched function over `O`. -/
theorem mem_of_areMatrixPartners_of_standardColDatum [T2Space A]
    (hOc : IsCompact (O : Set A)) {ϖ : Aˣ} (hϖ : Tendsto (fun c : ℕ ↦ (ϖ : A) ^ c) atTop (𝓝 0))
    {P : Submodule ℂ (Matrix (b ⊕ a) b A → ℂ)}
    (hP : ∀ g : GL (b ⊕ a) A, ∀ f ∈ P, (fun y ↦ f (g.val * y)) ∈ P)
    {χ : MulChar O ℂ} {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : Matrix (b ⊕ a) b A → ℂ}
    (h : O.AreMatrixPartners χ Φ Ψ) (hΨ : IsLocallyConstant Ψ)
    {s : Matrix b (b ⊕ a) O} {x : Matrix (b ⊕ a) b O} {j : GL (b ⊕ a) O}
    (hj : (j : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ = x)
    {p : Matrix (b ⊕ a) b A → ℂ} (hpP : p ∈ P) (hpc : IsLocallyConstant p)
    (hp : ∀ y, p y = 0 ∨ p y = O.standardColDatum χ s y) (hpx : p (x.map Subtype.val) ≠ 0) :
    Ψ ∈ P := by
  -- `p` does not vanish at `x`, so `s x` is invertible; replace `s` by `(s x)⁻¹ s`.
  obtain ⟨x₀, hx₀, hdet⟩ :=
    (O.standardColDatum_ne_zero_iff χ s).1 (((hp _).resolve_left hpx) ▸ hpx)
  obtain rfl : x = x₀ := (Matrix.map_injective Subtype.val_injective hx₀).symm
  let U : GL b O := GeneralLinearGroup.mk'' (s * x) hdet
  have hU : (U : Matrix b b O) = s * x := GeneralLinearGroup.val_mk'' _ _
  have hsx : ((U⁻¹ : GL b O) : Matrix b b O) * s * x = 1 := by
    rw [Matrix.mul_assoc, ← hU, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hχU : (χ ((U⁻¹ : GL b O) : Matrix b b O).det)⁻¹ = χ (s * x).det := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, ← det_mul, ← hU, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one,
      map_one]
  refine mem_of_areMatrixPartners_of_standardColDatum_of_mul_eq_one hOc hϖ hP h hΨ hj hsx
    (p := χ (s * x).det • p) (P.smul_mem _ hpP) (hpc.comp fun v ↦ χ (s * x).det • v)
    (fun y ↦ ?_) (mul_ne_zero (hdet.map χ).ne_zero hpx)
  rw [Pi.smul_apply, smul_eq_mul, standardColDatum_mul_fixed, hχU]
  rcases hp y with h0 | h1
  · exact .inl (by rw [h0, mul_zero])
  · exact .inr (by rw [h1])

/-- Let `O` be a compact subring of a Hausdorff commutative topological ring `A`, `ϖ ∈ O` a unit of
`A` whose powers tend to `0`, and `χ` tame: `χ⁻¹` is inflated from a primitive character `η` of the
finite ring `R = O / ϖ O`, and `ψ` has conductor `O`. Let `s`, `s'`, `u`, `k` be integral with
`s u = 0`, `s' u = 1` and `s k = 1`, and let `S z` be the shears `y ↦ Ψ_s (y + u z s y)` of the
standard column datum of `s`. Let `P` be a translation-stable space of locally constant functions
that contains every combination of shears killed by all linear forms `Λ` that multiply the shears by
`ψ (tr (T z))` and kill `Ψ_s` when `T ∈ GL_b(O)`. Then `P` contains every locally constant `Ψ` that
has a matched function over `O`. -/
theorem mem_of_areMatrixPartners_of_shear [T2Space A]
    (hOc : IsCompact (O : Set A)) {ϖ : Aˣ} (hϖO : (ϖ : A) ∈ O)
    (hϖ : Tendsto (fun c : ℕ ↦ (ϖ : A) ^ c) atTop (𝓝 0)) {R : Type*} [CommRing R] [Finite R]
    {π : O →+* R} (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖO⟩})
    {η : MulChar R ℂ} (hη : ∀ c : R, c ≠ 0 → ∃ d : R, IsUnit (1 + d * c) ∧ η (1 + d * c) ≠ 1)
    {χ : MulChar O ℂ} (hχ : ∀ x, η (π x) = (χ x)⁻¹) {ψ : AddChar A ℂ}
    (hψ : ∀ t : A, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) {s s' : Matrix b (b ⊕ a) O}
    {u k : Matrix (b ⊕ a) b O} (hsu : s * u = 0) (hs'u : s' * u = 1) (hsk : s * k = 1)
    {S : Matrix b b A → Matrix (b ⊕ a) b A → ℂ}
    (hS : ∀ z y, S z y = O.standardColDatum χ s
      (y + u.map Subtype.val * (z * (s.map Subtype.val * y))))
    {P : Submodule ℂ (Matrix (b ⊕ a) b A → ℂ)}
    (hP : ∀ g : GL (b ⊕ a) A, ∀ f ∈ P, (fun y ↦ f (g.val * y)) ∈ P)
    (hP_lc : ∀ f ∈ P, IsLocallyConstant f)
    (h_kill : ∀ f ∈ Submodule.span ℂ (Set.range S),
      (∀ (T : Matrix b b A) (Λ : (Matrix (b ⊕ a) b A → ℂ) →ₗ[ℂ] ℂ),
        (∀ z, Λ (S z) = ψ (T * z).trace * Λ (O.standardColDatum χ s)) →
        ((∃ g : GL b O, g.val.map Subtype.val = T) → Λ (O.standardColDatum χ s) = 0) →
        Λ f = 0) → f ∈ P)
    {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : Matrix (b ⊕ a) b A → ℂ}
    (h : O.AreMatrixPartners χ Φ Ψ) (hΨ : IsLocallyConstant Ψ) : Ψ ∈ P := by
  -- `ϖ` lies in the Jacobson radical of `O`, so `O` has finitely many maximal ideals, as `R` does.
  have : CompactSpace O := isCompact_iff_compactSpace.1 hOc
  have hϖJ : (⟨ϖ, hϖO⟩ : O) ∈ Ring.jacobson O :=
    IsTopologicallyNilpotent.mem_jacobson_of_compactSpace <|
      tendsto_subtype_rng.2 (by simpa using hϖ)
  have : TauCeti.IsSemilocalRing R :=
    (TauCeti.isSemilocalRing_iff_finite_maximalSpectrum R).2 inferInstance
  have : Finite (MaximalSpectrum O) := (TauCeti.isSemilocalRing_iff_finite_maximalSpectrum O).1 <|
    .of_surjective_of_ker_le_jacobson π hπ
      (hker.trans_le ((Ideal.span_singleton_le_iff_mem _).2 hϖJ))
  obtain ⟨G, hG, hGΛ, hG_val, hG_one⟩ := exists_mem_span_shear_standardColDatum hϖO hπ hker hη hχ
    hψ hsu hs'u hS
  -- `p = G (-ϖ⁻¹ ·)` lies in `P` and takes the values `0` and `Ψ_{s'}` only.
  let g : GL (b ⊕ a) A := Matrix.GeneralLinearGroup.scalar (b ⊕ a) (-ϖ⁻¹)
  have hg (y : Matrix (b ⊕ a) b A) : g.val * y = -((ϖ⁻¹ : Aˣ) : A) • y := by
    simp [g, Matrix.smul_eq_diagonal_mul, ← Matrix.diagonal_neg]
  have hpP : (fun y ↦ G (g.val * y)) ∈ P := hP g G (h_kill G hG hGΛ)
  have hp (y : Matrix (b ⊕ a) b A) :
      G (g.val * y) = 0 ∨ G (g.val * y) = O.standardColDatum χ s' y := by
    simpa only [hg] using hG_val y
  have hpx : G (g.val * (u - (⟨ϖ, hϖO⟩ : O) • k).map Subtype.val) ≠ 0 := by
    simpa only [hg, hG_one k hsk] using one_ne_zero (α := ℂ)
  -- `x` is the first columns of an integral invertible matrix: `Ψ_{s'}` does not vanish there.
  obtain ⟨j, hj⟩ := O.exists_toCols₁_eq_of_standardColDatum_ne_zero χ s'
    (((hp _).resolve_left hpx) ▸ hpx)
  exact mem_of_areMatrixPartners_of_standardColDatum hOc hϖ hP h hΨ
    (Matrix.map_injective Subtype.val_injective hj) hpP (hP_lc _ hpP) hp hpx

end Average

section CompactSupport

variable [T2Space A] {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype n] [DecidableEq n]

omit [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] in
/-- Read along `σ : b ⊕ a ≃ n`, the action of `(g' ⊗ 1)⁻¹` on `n × b` vectors, for `g'` the
inverse of the reindexed `g`, is left multiplication of `(b ⊕ a) × b` matrices by `g`. -/
private theorem kroneckerHom_inv_smul (σ : b ⊕ a ≃ n) (g : GL (b ⊕ a) A)
    (y : Matrix (b ⊕ a) b A) :
    (kroneckerHom ((GeneralLinearGroup.reindex A σ g)⁻¹, (1 : GL b A)))⁻¹ •
        (fun i : n × b ↦ y (σ.symm i.1) i.2) =
      fun i : n × b ↦ (g.val * y) (σ.symm i.1) i.2 := by
  rw [← map_inv, Prod.inv_mk, inv_inv, inv_one]
  funext i
  simp [Units.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.mul_apply, GeneralLinearGroup.reindex, ← σ.sum_comp,
    Matrix.one_apply]

/-- **Matched functions in a stable space of functions with compact support.** Let `O` be a compact
subring of a Hausdorff commutative topological ring `A`, let `ϖ` be a unit of `A` whose powers tend
to `0`, and let `σ : b ⊕ a ≃ n`. Let `N` be a space of locally constant functions with compact
support on `n × b` over `A` that is stable under translation by `GL_n(A)` acting by `g ⊗ 1`, for
example the kernel of an equivariant linear map. Suppose that `N` contains a function that reads
along `σ` as a function with the values `0` and the standard column datum of an integral matrix `s`,
not vanishing at the first columns `x` of some `j ∈ GL_{b ⊕ a}(O)`. Then `N` contains every function
that reads along `σ` as a function with a matched function over `O`. -/
theorem mem_of_areMatrixPartners_of_compactlySupported (hOc : IsCompact (O : Set A)) {ϖ : Aˣ}
    (hϖ : Tendsto (fun c : ℕ ↦ (ϖ : A) ^ c) atTop (𝓝 0)) (σ : b ⊕ a ≃ n)
    {N : Submodule ℂ (LocallyConstant.compactlySupported ℂ (n × b → A) ℂ)}
    (hN : ∀ k : GL n A, ∀ Ψ ∈ N,
      TauCeti.compactlySupportedRep ℂ (GL (n × b) A) (n × b → A) ℂ (kroneckerHom (k, 1)) Ψ ∈ N)
    {χ : MulChar O ℂ} {s : Matrix b (b ⊕ a) O} {x : Matrix (b ⊕ a) b O} {j : GL (b ⊕ a) O}
    (hj : (j : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ = x)
    {Ψs : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ} (hΨs : Ψs ∈ N)
    (hs : ∀ y : Matrix (b ⊕ a) b A, Ψs.val (fun i ↦ y (σ.symm i.1) i.2) = 0 ∨
      Ψs.val (fun i ↦ y (σ.symm i.1) i.2) = O.standardColDatum χ s y)
    (hsx' : Ψs.val (fun i ↦ x.map Subtype.val (σ.symm i.1) i.2) ≠ 0)
    {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ}
    (hm : O.AreMatrixPartners χ Φ fun y ↦ Ψ.val fun i ↦ y (σ.symm i.1) i.2) : Ψ ∈ N := by
  let re (y : Matrix (b ⊕ a) b A) : n × b → A := fun i ↦ y (σ.symm i.1) i.2
  have hre : Continuous re := by fun_prop
  let R : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ →ₗ[ℂ]
      (Matrix (b ⊕ a) b A → ℂ) :=
    { toFun Ψ y := Ψ.val (re y)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  -- `R` is defined by this formula
  have hR_apply (Ψ' : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ)
      (y : Matrix (b ⊕ a) b A) : R Ψ' y = Ψ'.val (re y) := rfl
  have hR_inj : Function.Injective R := fun Ψ Ψ' h ↦ Subtype.ext <| LocallyConstant.ext fun v ↦ by
    have h' := congrFun h (Matrix.of fun c l ↦ v (σ c, l))
    simpa [hR_apply, re] using h'
  have hR_lc (Ψ' : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ) : IsLocallyConstant (R Ψ') :=
    Ψ'.val.isLocallyConstant.comp_continuous hre
  have hP (g : GL (b ⊕ a) A) (f : Matrix (b ⊕ a) b A → ℂ) (hf : f ∈ N.map R) :
      (fun y ↦ f (g.val * y)) ∈ N.map R := by
    obtain ⟨Ψ', hΨ', rfl⟩ := hf
    refine ⟨_, hN (GeneralLinearGroup.reindex A σ g)⁻¹ Ψ' hΨ', funext fun y ↦ ?_⟩
    rw [hR_apply, hR_apply, TauCeti.compactlySupportedRep_apply_coe, kroneckerHom_inv_smul]
  obtain ⟨Ψ', hΨ', h⟩ := mem_of_areMatrixPartners_of_standardColDatum hOc hϖ hP hm (hR_lc Ψ) hj
    (p := R Ψs) (Submodule.mem_map_of_mem hΨs) (hR_lc Ψs) hs hsx'
  rwa [← hR_inj h]

end CompactSupport

end Subring
