/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.NumberTheory.ThetaLift.StandardData.GaussSum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Stable spaces containing a standard column datum

Let `O` be a compact subring of a Hausdorff topological ring `A`, such as the integers of a finite
product of nonarchimedean local fields, and `χ` a character of `O`. A function `Ψ` on `(b ⊕ a) × b`
matrices has a matched function `Φ` over `O` (`Subring.AreMatrixPartners`) when both are supported
on blocks of `GL_{b ⊕ a}(O)` and `Φ (rows of k⁻¹) = χ (det k) Ψ (columns of k)`. The standard column
datum `Ψ_s` of an integral matrix `s` is `χ⁻¹ (det (s y))` at integral `y` and `0` elsewhere
(`Subring.standardColDatum`).

Let `P` be a space of functions that is stable under translation by `GL_{b ⊕ a}(A)`. If `P`
contains a locally constant function that agrees with `Ψ_s` wherever it does not vanish and does
not vanish at the first columns `x` of some `j ∈ GL_{b ⊕ a}(O)` with `s x = 1`, then `P` contains
every locally constant `Ψ` with a matched function. The proof averages the translates of that
function over `GL_{b ⊕ a}(O)`, with weights `Ψ (k x)`; the average is a positive multiple of `Ψ`.
With the Gauss sums of shears of `Subring.exists_mem_span_shear_standardColDatum`, this gives the
vanishing criterion of Determinants of theta lift chains §3.4: a space that contains whatever the
shear characters off `GL_b(O)` kill in the span of the shears of `Ψ_s` contains every such `Ψ`.

## Main results

* `Subring.exists_pow_smul_add_eq`: a locally constant function supported on integral matrices is
  invariant under translation by `ϖ ^ c` times integral matrices for some `c`.
* `Subring.mem_of_areMatrixPartners_of_standardColDatum`: a translation-stable space that contains
  a function with the values `0` and `Ψ_s` contains every locally constant function with a matched
  function.
* `Subring.mem_of_areMatrixPartners_of_shear`: the same for a space that contains what the shear
  characters off `GL_b(O)` kill.
* `Subring.mem_ker_of_areMatrixPartners`: the form for the kernel of a linear map on locally
  constant functions with compact support on `n × b`, stable under `GL_n(A)` acting by `g ⊗ 1`:
  if the kernel contains such a function with the values `0` and `Ψ_s`, it contains every function
  that reads along `σ : b ⊕ a ≃ n` as a locally constant function with a matched function.

## References

Adapted from `New.Exchange.exists_pow_smul_add_eq`, `New.Exchange.match_mul_stdColDatum_translate`,
`New.Exchange.match_mem_of_stdColDatum` and
`New.Exchange.IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `A` is a finite product of local fields
and `O` its integers, the averaged function is `r · Ψ_s` with `r` integer valued, and the weights
are normalized with `|χ| = 1`. Here `A` is any Hausdorff topological ring, the averaged function
takes the values `0` and `Ψ_s`, no bound on `χ` is used, and the average is over a left Haar
measure, with the orbit of `x` reached by left translation.

`Subring.mem_ker_of_areMatrixPartners` is adapted from the proof of
`New.Exchange.thetaLarge_eq_smul_of_areMatched` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository and commit, where
`match_mem_of_stdColDatum` is applied to the kernel of an equivariant lift; here the kernel is that
of any linear map that is stable under the translations, and the functions are read along `σ`.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup MeasureTheory Filter Topology

namespace Subring

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {O : Subring A}

/-- A locally constant function `Ψ` that vanishes off the integral matrices is invariant under
translation by `ϖ ^ c` times integral matrices for some `c`, when the powers of `ϖ` tend to `0`. -/
theorem exists_pow_smul_add_eq {m b : Type*} {C : Type*} [Zero C]
    (hO : IsCompact (O : Set A)) {ϖ : A} (hϖ : Tendsto (fun c : ℕ ↦ ϖ ^ c) atTop (𝓝 0))
    {Ψ : Matrix m b A → C} (hΨ : IsLocallyConstant Ψ)
    (hΨO : ∀ y, Ψ y ≠ 0 → ∃ y₀ : Matrix m b O, y₀.map Subtype.val = y) :
    ∃ c : ℕ, ∀ (t : Matrix m b O) (y : Matrix m b A), Ψ (ϖ ^ c • t.map Subtype.val + y) = Ψ y := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 hO
  have hK : IsCompact (Set.range fun t : Matrix m b O ↦ t.map Subtype.val) :=
    isCompact_range (continuous_id.matrix_map continuous_subtypeVal)
  -- The translations that fix `Ψ` form an open set, by uniform local constancy on the support.
  have h_tr : IsLocallyConstant fun (t y : Matrix m b A) ↦ Ψ (t + y) :=
    hΨ.comp_of_leftInverse hK (a := 0) (fun y hy ↦ not_not.1 fun h ↦ hy (hΨO y h))
      (g := fun t y ↦ -t + y) (fun t y ↦ by simp) (by fun_prop) (by fun_prop)
  have h_maps : ∀ᶠ c : ℕ in atTop, Set.MapsTo (ϖ ^ c • ContinuousMap.id (Matrix m b A))
      (Set.range fun t : Matrix m b O ↦ t.map Subtype.val)
      {t | (fun y ↦ Ψ (t + y)) = Ψ} :=
    (hϖ.smul_const (ContinuousMap.id _)).eventually <|
      ContinuousMap.eventually_mapsTo hK (h_tr.isOpen_fiber Ψ) (by simp [Set.MapsTo])
  obtain ⟨c, hc⟩ := h_maps.exists
  exact ⟨c, fun t y ↦ congrFun (hc ⟨t, rfl⟩) y⟩

section Average

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The inclusion of integral matrices is multiplicative. -/
private theorem map_val_mul {l m n : Type*} [Fintype m] (M : Matrix l m O) (N : Matrix m n O) :
    (M * N).map Subtype.val = M.map Subtype.val * N.map Subtype.val :=
  Matrix.map_mul (f := O.subtype)

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- If `P` is idempotent and `α + β = α β`, then `1 - α P` and `1 - β P` are inverse. -/
private theorem one_sub_smul_mul_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n A} (hP : P * P = P) {α β : A} (hαβ : α + β = α * β) :
    (1 - α • P) * (1 - β • P) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, smul_mul_smul_comm, hP, ← hαβ]
  module

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- If `S X = 1`, then for every unit `u` the matrix `u⁻¹ (1 - X (1 - u) S)` is invertible and
fixes `X`: it is `1` on the image of `X` and `u⁻¹` on the kernel of `S`. -/
private theorem exists_smul_val_eq_one_sub {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {X : Matrix n m A} {S : Matrix m n A} (hSX : S * X = 1) (u : Aˣ) :
    ∃ d : GL n A, (u : A) • d.val = 1 - X * ((1 - (u : A)) • S) ∧ d.val * X = X := by
  have hXS : X * S * (X * S) = X * S := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hSX, Matrix.one_mul]
  have hαβ : (1 - (u : A)) + (1 - (↑u⁻¹ : A)) = (1 - (u : A)) * (1 - (↑u⁻¹ : A)) := by
    linear_combination (-1 : A) * u.mul_inv
  have hβα : (1 - (↑u⁻¹ : A)) + (1 - (u : A)) = (1 - (↑u⁻¹ : A)) * (1 - (u : A)) := by
    rw [add_comm, mul_comm, hαβ]
  let D : Matrix n n A := 1 - (1 - (u : A)) • (X * S)
  let D' : Matrix n n A := 1 - (1 - (↑u⁻¹ : A)) • (X * S)
  let d : GL n A := ⟨(↑u⁻¹ : A) • D, (u : A) • D',
    by rw [smul_mul_smul_comm, Units.inv_mul, one_smul, one_sub_smul_mul_one_sub_smul hXS hαβ],
    by rw [smul_mul_smul_comm, Units.mul_inv, one_smul, one_sub_smul_mul_one_sub_smul hXS hβα]⟩
  have hd : (u : A) • d.val = 1 - X * ((1 - (u : A)) • S) := by
    simp only [d, D, smul_smul, Units.mul_inv, one_smul, Matrix.mul_smul]
  refine ⟨d, hd, ?_⟩
  have h₁ : (u : A) • (d.val * X) = (u : A) • X := by
    rw [← Matrix.smul_mul, hd, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hSX, Matrix.mul_one]
    module
  simpa [smul_smul] using congrArg ((↑u⁻¹ : A) • ·) h₁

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

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- Multiplying the first columns of `N` on the left by `M` gives the first columns of `M N`. -/
private theorem toCols₁_mul_eq {n k b a R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (M : Matrix k n R) (N : Matrix n (b ⊕ a) R) : M * N.toCols₁ = (M * N).toCols₁ := by
  ext
  simp [Matrix.mul_apply]

omit [IsTopologicalRing A] in
/-- The inclusion `GL_n(O) → M_n(A)` is continuous. -/
private theorem continuous_val_map (O : Subring A) {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun k : GL n O ↦ (Matrix.GeneralLinearGroup.map O.subtype k).val :=
  Units.continuous_val.matrix_map continuous_subtypeVal

/-- For a compact subring `O` of a Hausdorff ring, `GL_n(O)` is compact. -/
private theorem compactSpace_gl [T2Space A] (hOc : IsCompact (O : Set A)) {n : Type*} [Fintype n]
    [DecidableEq n] : CompactSpace (GL n O) := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 hOc
  have : CompactSpace (Matrix n n O) := inferInstanceAs (CompactSpace (n → n → O))
  exact inferInstanceAs (CompactSpace (Matrix n n O)ˣ)

/-- `GL_n(O)` is a topological group. -/
private theorem isTopologicalGroup_gl (O : Subring A) {n : Type*} [Fintype n] [DecidableEq n] :
    IsTopologicalGroup (GL n O) :=
  inferInstanceAs (IsTopologicalGroup (Matrix n n O)ˣ)

/-- If `p` is locally constant and vanishes off the integral matrices, its translates
`p (d k⁻¹ ·)` by `k ∈ GL_n(O)` form a locally constant family. -/
private theorem isLocallyConstant_translate {n m C : Type*} [Fintype n] [DecidableEq n]
    [Zero C] (hOc : IsCompact (O : Set A)) {p : Matrix n m A → C} (hp : IsLocallyConstant p)
    (hpO : ∀ y, p y ≠ 0 → ∃ y₀ : Matrix n m O, y₀.map Subtype.val = y) (d : GL n A) :
    IsLocallyConstant fun (k : GL n O) y ↦
      p ((d * Matrix.GeneralLinearGroup.map O.subtype k⁻¹).val * y) := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 hOc
  have hκ := continuous_val_map O (n := n)
  refine hp.comp_of_leftInverse (isCompact_range (continuous_id.matrix_map continuous_subtypeVal))
    (a := 0) (fun y hy ↦ not_not.1 fun h ↦ hy (hpO y h))
    (g := fun k z ↦ (Matrix.GeneralLinearGroup.map O.subtype k * d⁻¹).val * z)
    (fun k y ↦ by simp [← Matrix.mul_assoc, ← Units.val_mul, mul_assoc]) ?_ ?_
  · exact (continuous_const.matrix_mul ((hκ.comp continuous_inv).comp continuous_fst)).matrix_mul
      continuous_snd
  · exact (((hκ.comp continuous_fst).matrix_mul continuous_const)).matrix_mul continuous_snd

variable {b a : Type*} [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The key identity of the average: let `Ψ` be matched, invariant under translation by `u` times
integral matrices, let `p` take at each point the value `0` or the value of the standard column
datum of `s`, and let `u d = 1 - x (1 - u) s` with `s x = 1` and `x` the first columns of `j`.
Then `Ψ (k x) p (d w) = [p (d w) ≠ 0] Ψ (k w)` for every integral invertible `k`. -/
private theorem match_mul_translate_eq {χ : MulChar O ℂ} {Φ : Matrix a (b ⊕ a) A → ℂ}
    {Ψ : Matrix (b ⊕ a) b A → ℂ} (h : O.AreMatrixPartners χ Φ Ψ) {u : Aˣ}
    (hu : ∀ (t : Matrix (b ⊕ a) b O) (y : Matrix (b ⊕ a) b A),
      Ψ ((u : A) • t.map Subtype.val + y) = Ψ y)
    {s : Matrix b (b ⊕ a) O} {x : Matrix (b ⊕ a) b O} {j : GL (b ⊕ a) O}
    (hj : (j : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ = x) (hsx : s * x = 1)
    {p : Matrix (b ⊕ a) b A → ℂ} (hp : ∀ y, p y = 0 ∨ p y = O.standardColDatum χ s y)
    {d : Matrix (b ⊕ a) (b ⊕ a) A}
    (hd : (u : A) • d = 1 - x.map Subtype.val * ((1 - (u : A)) • s.map Subtype.val))
    (k : GL (b ⊕ a) O) (w : Matrix (b ⊕ a) b A) :
    Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val * x.map Subtype.val) * p (d * w) =
      (if p (d * w) = 0 then 0 else 1) *
        Ψ ((k : Matrix (b ⊕ a) (b ⊕ a) O).map Subtype.val * w) := by
  set X := x.map Subtype.val with hX
  set S := s.map Subtype.val with hS
  have hSX : S * X = 1 := by rw [hS, hX, ← map_val_mul, hsx, Matrix.map_one _ rfl rfl]
  split_ifs with h0
  · rw [h0, mul_zero, zero_mul]
  rw [one_mul]
  have hpz : p (d * w) = O.standardColDatum χ s (d * w) := (hp _).resolve_left h0
  obtain ⟨z₀, hz₀, hdet⟩ := (O.standardColDatum_ne_zero_iff χ s).1 (hpz ▸ h0)
  -- `s` does not see `d`, so `s z₀ = s w`, and `w` is `x s z₀` modulo `u`.
  have hSd : S * d = S := by
    have h₁ : (u : A) • (S * d) = (u : A) • S := by
      rw [← Matrix.mul_smul, hd, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSX,
        Matrix.one_mul]
      module
    simpa [smul_smul] using congrArg ((↑u⁻¹ : A) • ·) h₁
  set g := s * z₀ with hg
  have hSw : S * w = g.map Subtype.val := by
    rw [hg, map_val_mul, hz₀, ← hS, ← Matrix.mul_assoc, hSd]
  have hw : w = (u : A) • (z₀ - x * g).map Subtype.val + (x * g).map Subtype.val := by
    have h₁ : (u : A) • (d * w) = w - (1 - (u : A)) • (X * (S * w)) := by
      rw [← Matrix.smul_mul, hd, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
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
  let U : GL b O := Matrix.nonsingInvUnit g hdet
  have hcol := h.col_mul_right (k * j) U
  have hkj : ((k * j : GL (b ⊕ a) O) : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ =
      (k : Matrix (b ⊕ a) (b ⊕ a) O) * x := by
    rw [← hj]
    ext i l
    simp [Matrix.mul_apply]
  rw [hkj] at hcol
  have hU : (U : Matrix b b O) = g := rfl
  rw [hU, ← hΨw] at hcol
  rw [hpz, ← hz₀, standardColDatum_map, ← hg, ← map_val_mul, ← hcol, mul_comm (χ _), mul_assoc,
    mul_inv_cancel₀ ((hdet.map χ).ne_zero), mul_one]

/-- Let `O` be a compact subring of a Hausdorff topological ring `A`, let `ϖ` be a unit whose
powers tend to `0`, and let `P` be a space of functions on `(b ⊕ a) × b` matrices that is stable
under translation by `GL_{b ⊕ a}(A)`. Suppose that `P` contains a locally constant function `p`
that takes at every point either the value `0` or the value of the standard column datum of `s`,
and that does not vanish at the first columns `x` of some `j ∈ GL_{b ⊕ a}(O)` with `s x = 1`. Then
`P` contains every locally constant `Ψ` that has a matched function over `O`. -/
theorem mem_of_areMatrixPartners_of_standardColDatum [T2Space A]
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
  obtain ⟨c, hc⟩ := exists_pow_smul_add_eq hOc hϖ hΨ fun y hy ↦
    (h.col_support y hy).elim fun _ hk ↦ ⟨_, hk⟩
  set u : Aˣ := ϖ ^ c with hu_def
  have hu (t : Matrix (b ⊕ a) b O) (y : Matrix (b ⊕ a) b A) :
      Ψ ((u : A) • t.map Subtype.val + y) = Ψ y := by
    simpa [hu_def] using hc t y
  set X := x.map Subtype.val with hX
  have hSX : s.map Subtype.val * X = 1 := by
    rw [hX, ← map_val_mul, hsx, Matrix.map_one _ rfl rfl]
  -- `d = u⁻¹ (1 - (1 - u) x s)` fixes `x` and expands the kernel of `s` by `u⁻¹`.
  obtain ⟨d, hd, hdX⟩ := exists_smul_val_eq_one_sub hSX u
  -- Average the translates `T k = p (d k⁻¹ ·)` over `k ∈ GL_{b ⊕ a}(O)`, with weights `Ψ (k x)`.
  let φ := Matrix.GeneralLinearGroup.map (n := b ⊕ a) O.subtype
  let T (k : GL (b ⊕ a) O) (y : Matrix (b ⊕ a) b A) : ℂ := p ((d * φ k⁻¹).val * y)
  have hT : IsLocallyConstant T := isLocallyConstant_translate hOc hpc (fun y hy ↦ by
    obtain ⟨y₀, hy₀, -⟩ := (O.standardColDatum_ne_zero_iff χ s).1
      (((hp y).resolve_left hy).symm ▸ hy)
    exact ⟨y₀, hy₀⟩) d
  let ρ (k : GL (b ⊕ a) O) (y : Matrix (b ⊕ a) b A) : ℝ := if T k y = 0 then 0 else 1
  have key (k : GL (b ⊕ a) O) (y : Matrix (b ⊕ a) b A) :
      Ψ ((φ k).val * X) * T k y = (ρ k y : ℂ) * Ψ y := by
    have := match_mul_translate_eq h hu hj hsx hp hd k ((φ k⁻¹).val * y)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
    change Ψ ((φ k).val * X) * _ = _ * Ψ ((φ k).val * (φ k⁻¹).val * y) at this
    rw [← Units.val_mul (φ k) (φ k⁻¹), ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      Matrix.one_mul] at this
    simp only [T, ρ, Units.val_mul, Matrix.mul_assoc] at this ⊢
    rw [this]
    split_ifs <;> simp
  have : CompactSpace (GL (b ⊕ a) O) := compactSpace_gl hOc
  have := isTopologicalGroup_gl O (n := b ⊕ a)
  refine mem_of_forall_mul_eq hT ?_ (fun k ↦ hP _ p hpP) key
    ((hT.comp fun f ↦ f X).comp fun v : ℂ ↦ if v = 0 then (0 : ℝ) else 1)
    (fun k ↦ by simp only [ρ]; split_ifs <;> norm_num) (by simp [ρ, T, hdX, hpx]) fun y hy ↦ ?_
  · exact hΨ.comp_continuous ((continuous_val_map O).matrix_mul continuous_const)
  -- the support of `Ψ` is the orbit of `x`
  obtain ⟨l, hl⟩ := h.col_support y hy
  refine ⟨(l * j⁻¹)⁻¹, fun k ↦ ?_⟩
  have hy' : y = (φ (l * j⁻¹)).val * X := by
    rw [← hl, hX, ← hj]
    have hφ : (φ (l * j⁻¹)).val = (Units.val (l * j⁻¹)).map Subtype.val := rfl
    rw [hφ]
    rw [← map_val_mul, toCols₁_mul_eq, ← Units.val_mul, inv_mul_cancel_right]
  simp only [hy', ρ, T, _root_.mul_inv_rev, inv_inv, map_mul, Units.val_mul, Matrix.mul_assoc]

/-- Let `O` be a compact subring of a Hausdorff topological ring `A` with finitely many maximal
ideals, `ϖ ∈ O` a unit of `A` whose powers tend to `0`, and `χ` tame: `χ⁻¹` is inflated from a
primitive character `η` of `R = O / ϖ O`, and `ψ` has conductor `O`. Let `s`, `s'`, `u`, `k` be
integral with `s u = 0`, `s' u = 1`, `s k = 1` and `s' k = 0`, and let `S z` be the shears
`y ↦ Ψ_s (y + u z s y)` of the standard column datum of `s`. Let `P` be a translation-stable space
of locally constant functions that contains every combination of shears killed by all linear forms
`Λ` that multiply the shears by `ψ (tr (T z))` and kill `Ψ_s` when `T ∈ GL_b(O)`. Then `P`
contains every locally constant `Ψ` that has a matched function over `O`. -/
theorem mem_of_areMatrixPartners_of_shear [T2Space A] [Finite (MaximalSpectrum O)]
    (hOc : IsCompact (O : Set A)) {ϖ : Aˣ} (hϖO : (ϖ : A) ∈ O)
    (hϖ : Tendsto (fun c : ℕ ↦ (ϖ : A) ^ c) atTop (𝓝 0)) {R : Type*} [CommRing R] [Finite R]
    {π : O →+* R} (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖO⟩})
    {η : MulChar R ℂ} (hη : ∀ c : R, c ≠ 0 → ∃ d : R, IsUnit (1 + d * c) ∧ η (1 + d * c) ≠ 1)
    {χ : MulChar O ℂ} (hχ : ∀ x, η (π x) = (χ x)⁻¹) {ψ : AddChar A ℂ}
    (hψ : ∀ t : A, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) {s s' : Matrix b (b ⊕ a) O}
    {u k : Matrix (b ⊕ a) b O} (hsu : s * u = 0) (hs'u : s' * u = 1) (hsk : s * k = 1)
    (hs'k : s' * k = 0) {S : Matrix b b A → Matrix (b ⊕ a) b A → ℂ}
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
  obtain ⟨G, hG, hGΛ, hG_val, hG_one⟩ := exists_mem_span_shear_standardColDatum hϖO hπ hker hη hχ
    hψ hsu hs'u hS
  -- `p = G (-ϖ⁻¹ ·)` lies in `P` and takes the values `0` and `Ψ_{s'}` only.
  have hs'x : s' * (u - (⟨ϖ, hϖO⟩ : O) • k) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hs'u, hs'k, smul_zero, sub_zero]
  obtain ⟨j, hj⟩ := (Matrix.exists_toCols₁_eq_iff _).2 ⟨s', hs'x⟩
  let g : GL (b ⊕ a) A := Matrix.GeneralLinearGroup.scalar (b ⊕ a) (-ϖ⁻¹)
  have hg (y : Matrix (b ⊕ a) b A) : g.val * y = -((ϖ⁻¹ : Aˣ) : A) • y := by
    simp [g, Matrix.smul_eq_diagonal_mul, ← Matrix.diagonal_neg]
  have hpP : (fun y ↦ G (g.val * y)) ∈ P := hP g G (h_kill G hG hGΛ)
  exact mem_of_areMatrixPartners_of_standardColDatum hOc hϖ hP h hΨ hj hs'x hpP (hP_lc _ hpP)
    (fun y ↦ by simpa only [hg] using hG_val y) (by simpa only [hg, hG_one k hsk] using one_ne_zero)

end Average

section Kernel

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

/-- **Determinants 3.4 (c), for a stable kernel.** Let `M` be a space of locally constant
functions with compact support on `n × b` over `A`, and `𝒟` linear on it, such that the kernel of
`𝒟` in `M` is stable under translation by `GL_n(A)` acting by `g ⊗ 1`. If the kernel contains a
function that reads along `σ` as a function with the values `0` and the standard column datum of
`s`, not vanishing at the first columns `x` of some `j ∈ GL_{b ⊕ a}(O)` with `s x = 1`, then it
contains every function that reads along `σ` as a locally constant function with a matched
function. -/
theorem mem_ker_of_areMatrixPartners (hOc : IsCompact (O : Set A)) {ϖ : Aˣ}
    (hϖ : Tendsto (fun c : ℕ ↦ (ϖ : A) ^ c) atTop (𝓝 0)) (σ : b ⊕ a ≃ n) {F : Type*}
    [AddCommGroup F] [Module ℂ F]
    {M : Submodule ℂ (LocallyConstant.compactlySupported ℂ (n × b → A) ℂ)}
    {𝒟 : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ →ₗ[ℂ] F}
    (hM : ∀ k : GL n A, ∀ Ψ ∈ M, 𝒟 Ψ = 0 →
      TauCeti.compactlySupportedRep ℂ (GL (n × b) A) (n × b → A) ℂ (kroneckerHom (k, 1)) Ψ ∈ M ∧
        𝒟 (TauCeti.compactlySupportedRep ℂ (GL (n × b) A) (n × b → A) ℂ
          (kroneckerHom (k, 1)) Ψ) = 0)
    {χ : MulChar O ℂ} {s : Matrix b (b ⊕ a) O} {x : Matrix (b ⊕ a) b O} {j : GL (b ⊕ a) O}
    (hj : (j : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ = x) (hsx : s * x = 1)
    {Ψs : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ} (hΨs : Ψs ∈ M) (h𝒟s : 𝒟 Ψs = 0)
    (hs : ∀ y : Matrix (b ⊕ a) b A, Ψs.val (fun i ↦ y (σ.symm i.1) i.2) = 0 ∨
      Ψs.val (fun i ↦ y (σ.symm i.1) i.2) = O.standardColDatum χ s y)
    (hsx' : Ψs.val (fun i ↦ x.map Subtype.val (σ.symm i.1) i.2) ≠ 0)
    {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ}
    (hm : O.AreMatrixPartners χ Φ fun y ↦ Ψ.val fun i ↦ y (σ.symm i.1) i.2) :
    Ψ ∈ M ∧ 𝒟 Ψ = 0 := by
  let re (y : Matrix (b ⊕ a) b A) : n × b → A := fun i ↦ y (σ.symm i.1) i.2
  have hre : Continuous re := continuous_pi fun i ↦ (continuous_apply i.2).comp
    (continuous_apply (σ.symm i.1))
  let R : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ →ₗ[ℂ]
      (Matrix (b ⊕ a) b A → ℂ) :=
    { toFun Ψ y := Ψ.val (re y)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hR_inj : Function.Injective R := fun Ψ Ψ' h ↦ Subtype.ext <| LocallyConstant.ext fun v ↦ by
    have h' : Ψ.val (re (Matrix.of fun c l ↦ v (σ c, l))) =
        Ψ'.val (re (Matrix.of fun c l ↦ v (σ c, l))) := congrFun h _
    simpa [re] using h'
  have hR_lc (Ψ' : LocallyConstant.compactlySupported ℂ (n × b → A) ℂ) : IsLocallyConstant (R Ψ') :=
    Ψ'.val.isLocallyConstant.comp_continuous hre
  let P := (M ⊓ LinearMap.ker 𝒟).map R
  have hP (g : GL (b ⊕ a) A) (f : Matrix (b ⊕ a) b A → ℂ) (hf : f ∈ P) :
      (fun y ↦ f (g.val * y)) ∈ P := by
    obtain ⟨Ψ', ⟨hΨ'M, hΨ'𝒟⟩, rfl⟩ := hf
    obtain ⟨h₁, h₂⟩ := hM ((GeneralLinearGroup.reindex A σ g)⁻¹) Ψ' hΨ'M hΨ'𝒟
    refine ⟨_, ⟨h₁, h₂⟩, funext fun y ↦ ?_⟩
    change (TauCeti.compactlySupportedRep ℂ (GL (n × b) A) (n × b → A) ℂ _ Ψ' :
      LocallyConstant (n × b → A) ℂ) (re y) = Ψ'.val (re (g.val * y))
    rw [TauCeti.compactlySupportedRep_apply_coe, kroneckerHom_inv_smul]
  obtain ⟨Ψ₁, ⟨hΨ₁M, hΨ₁𝒟⟩, hΨ₁⟩ := mem_of_areMatrixPartners_of_standardColDatum hOc hϖ hP hm
    (hR_lc Ψ) hj hsx (p := R Ψs) ⟨Ψs, ⟨hΨs, h𝒟s⟩, rfl⟩ (hR_lc Ψs) hs hsx'
  obtain rfl := hR_inj hΨ₁
  exact ⟨hΨ₁M, hΨ₁𝒟⟩

end Kernel

end Subring
