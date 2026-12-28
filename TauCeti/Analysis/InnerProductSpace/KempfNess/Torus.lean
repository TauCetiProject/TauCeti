/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KempfNess.Basic
public import TauCeti.Geometry.Lie.Exponential.Units.Subgroup
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Symmetric.Exponential
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The Kempf–Ness theorem for split tori, and separation of closed invariant sets

Let `V` be a finite-dimensional real inner product space and `𝔱` a linear subspace of `V →L[ℝ] V`
whose elements are self-adjoint and commute pairwise. The group `T = exp 𝔱`
(`Submodule.expSubgroup`) is a split torus: in an orthonormal basis of simultaneous eigenvectors,
`exp A` multiplies the `i`-th coordinate by `exp (α i A) > 0` for a linear form `α i` on `𝔱`. This
file proves the Kempf–Ness theorem for `T`. The closure of every orbit contains exactly one minimal
vector (`Submodule.existsUnique_mem_closure_orbit_mem_minimalVectors`), an orbit is closed exactly
when it contains a minimal vector, and the closure of every orbit contains exactly one closed orbit.

Sending `v` to the minimal vector in the closure of its orbit is a retraction
`Submodule.toMinimalVector` of `V` onto the minimal vectors. It is constant on orbits, and it is
continuous. It maps every closed `T`-invariant set into itself, so composing it with a function that
separates two disjoint closed `T`-invariant sets gives a `T`-invariant function separating them
(`Submodule.exists_continuous_zero_one_of_isClosed_of_mapsTo_exp`). The subspace `𝔱` need not be a
maximal commuting subspace of self-adjoint operators.

The proof rests on one observation about coordinates. If `x n → x` and `exp (A n) (x n) → y` with
`A n ∈ 𝔱`, then `exp (α i (A n))` converges to `y i / x i` whenever `x i ≠ 0`. Hence `exp (A n) x`
converges to `y` with the coordinates outside the support of `x` set to `0`, and likewise
`exp (-A n) y` converges to `x` with the coordinates outside the support of `y` set to `0`. So the
closures of the orbits of `x` and `y` meet. Uniqueness of the minimal vector follows from the
inequality of arithmetic and geometric means, as the closure of an orbit contains the coordinatewise
geometric mean of any two of its elements.

## Main definitions

* `Submodule.toMinimalVector`: the minimal vector in the closure of the orbit of a vector.

## Main results

* `Submodule.mem_minimalVectors_expSubgroup_iff`: `v` is minimal for `exp 𝔱` exactly when
  `⟪A v, v⟫ = 0` for every `A ∈ 𝔱`.
* `Submodule.existsUnique_mem_closure_orbit_mem_minimalVectors`: the closure of every orbit contains
  exactly one minimal vector.
* `Submodule.isClosed_orbit_expSubgroup_iff`: an orbit is closed exactly when it contains a minimal
  vector.
* `Submodule.existsUnique_isClosed_orbit_subset_closure`: the closure of every orbit contains
  exactly one closed orbit.
* `Submodule.exists_tendsto_exp_smul_apply_mem_orbit_toMinimalVector`: for some `A ∈ 𝔱`, the vectors
  `exp (t A) v` converge to a point of the closed orbit in the closure of the orbit of `v`.
* `Submodule.continuous_toMinimalVector`: the retraction onto the minimal vectors is continuous.
* `Submodule.exists_continuous_zero_one_of_isClosed_of_mapsTo_exp`: disjoint closed
  `exp 𝔱`-invariant sets are separated by a continuous `exp 𝔱`-invariant function with values in
  `[0, 1]`.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021), §4 and
  Corollary 5.5. The proof given there separates closed orbits by monomials in the coordinates.
-/

public section

open NormedSpace Set Filter Topology
open scoped InnerProductSpace

namespace Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {𝔱 : Submodule ℝ (V →L[ℝ] V)} {v w x y m : V}

/-! ### Orbits in coordinates -/

variable {κ : Type*} [Fintype κ] {b : OrthonormalBasis κ ℝ V}
  {α : (V →L[ℝ] V) →ₗ[ℝ] κ → ℝ}

/-- The orbit of `v` under the exponentials of the elements of `𝔱`. -/
private noncomputable abbrev expOrbit (𝔱 : Submodule ℝ (V →L[ℝ] V)) (v : V) : Set V :=
  (fun A : V →L[ℝ] V ↦ exp A v) '' 𝔱

/-- The vector `y` with the coordinates at which `x` vanishes replaced by `0`. -/
private noncomputable def mask (b : OrthonormalBasis κ ℝ V) (x y : V) : V :=
  b.repr.symm (WithLp.toLp 2 fun i ↦ if b.repr x i = 0 then 0 else b.repr y i)

private theorem repr_mask (x y : V) (i : κ) :
    b.repr (mask b x y) i = if b.repr x i = 0 then 0 else b.repr y i := by
  simp [mask]

/-- If `x n → x` and `exp (A n) (x n) → y`, then `exp (A n) x` converges to `y` with the coordinates
at which `x` vanishes replaced by `0`. -/
private theorem tendsto_exp_apply_mask
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    {u : ℕ → V} {A : ℕ → V →L[ℝ] V} (hA : ∀ n, A n ∈ 𝔱) (hu : Tendsto u atTop (𝓝 x))
    (hy : Tendsto (fun n ↦ exp (A n) (u n)) atTop (𝓝 y)) :
    Tendsto (fun n ↦ exp (A n) x) atTop (𝓝 (mask b x y)) := by
  rw [b.tendsto_iff_forall_repr_tendsto] at hu hy ⊢
  intro i
  simp only [repr_mask, hb _ (hA _)] at hy ⊢
  split_ifs with hx
  · simp [hx]
  have h := ((hy i).div (hu i) hx).mul_const (b.repr x i)
  rw [div_mul_cancel₀ _ hx] at h
  refine h.congr' ?_
  filter_upwards [(hu i).eventually_ne hx] with n hn
  rw [Pi.div_apply, mul_div_cancel_right₀ _ hn]

private theorem exp_apply_exp_apply
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    {A B : V →L[ℝ] V} (hA : A ∈ 𝔱) (hB : B ∈ 𝔱) (v : V) : exp B (exp A v) = exp (B + A) v := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  rw [hb _ hB, hb _ hA, hb _ (add_mem hB hA), ← mul_assoc, ← Real.exp_add, map_add, Pi.add_apply]

private theorem mem_closure_expOrbit_iff :
    w ∈ closure (expOrbit 𝔱 v) ↔
      ∃ A : ℕ → V →L[ℝ] V, (∀ n, A n ∈ 𝔱) ∧ Tendsto (fun n ↦ exp (A n) v) atTop (𝓝 w) := by
  refine mem_closure_iff_seq_limit.trans ⟨fun ⟨u, hu, hw⟩ ↦ ?_, fun ⟨A, hA, hw⟩ ↦
    ⟨_, fun n ↦ ⟨A n, hA n, rfl⟩, hw⟩⟩
  choose A hA hAu using hu
  exact ⟨A, hA, by simpa only [hAu] using hw⟩

/-- **Orbit closures meet along limits.** If `x n → x` and `exp (A n) (x n) → y`, then the closures
of the orbits of `x` and `y` meet. -/
private theorem mask_mem_closure
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    {u : ℕ → V} {A : ℕ → V →L[ℝ] V} (hA : ∀ n, A n ∈ 𝔱) (hu : Tendsto u atTop (𝓝 x))
    (hy : Tendsto (fun n ↦ exp (A n) (u n)) atTop (𝓝 y)) :
    mask b y x ∈ closure (expOrbit 𝔱 y) ∧ mask b x y ∈ closure (expOrbit 𝔱 x) ∧
      mask b y x ∈ closure (expOrbit 𝔱 (mask b x y)) := by
  have hx : Tendsto (fun n ↦ exp (-A n) (exp (A n) (u n))) atTop (𝓝 x) := by
    simpa [exp_apply_exp_apply hb (hA _) (neg_mem (hA _))] using hu
  have hneg := fun n ↦ neg_mem (hA n)
  have h1 := tendsto_exp_apply_mask hb hneg hy hx
  refine ⟨mem_closure_expOrbit_iff.2 ⟨_, hneg, h1⟩,
    mem_closure_expOrbit_iff.2 ⟨A, hA, tendsto_exp_apply_mask hb hA hu hy⟩,
    mem_closure_expOrbit_iff.2 ⟨_, hneg, ?_⟩⟩
  rw [b.tendsto_iff_forall_repr_tendsto] at h1 ⊢
  intro i
  have h := h1 i
  simp only [repr_mask, hb _ (hneg _)] at h ⊢
  split_ifs at h ⊢ with h₁ h₂ h₃
  · simp
  · simp [h₁]
  · exact h
  · exact h

/-- Let `m` have least norm in the closure of its orbit. If replacing the coordinates at which `z`
vanishes by `0` gives an element of this closure, then it does not change `m`. -/
private theorem mask_eq_self_of_isLeast
    (hm : ∀ z ∈ closure (expOrbit 𝔱 m), ‖m‖ ≤ ‖z‖) {z : V}
    (hz' : mask b z m ∈ closure (expOrbit 𝔱 m)) : mask b z m = m := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (hm _ hz') 2
  simp only [b.norm_sq_eq_sum_sq_norm_repr, Real.norm_eq_abs, sq_abs] at h
  have hle : ∀ i ∈ Finset.univ, b.repr (mask b z m) i ^ 2 ≤ b.repr m i ^ 2 := fun i _ ↦ by
    rw [repr_mask]
    split_ifs
    · simp [sq_nonneg]
    · rfl
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  have hi := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) h) i
    (Finset.mem_univ i)
  rw [repr_mask] at hi ⊢
  split_ifs with h0
  · exact (by simpa [h0] using hi.symm : b.repr m i = 0).symm
  · rfl

/-- The nonzero coordinates of an element of the closure of the orbit of `v` have the signs of those
of `v`. -/
private theorem sign_mul_abs_repr_of_mem_closure
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    (hx : x ∈ closure (expOrbit 𝔱 v)) (i : κ) :
    SignType.sign (b.repr v i) * |b.repr x i| = b.repr x i := by
  obtain ⟨A, hA, hAx⟩ := mem_closure_expOrbit_iff.1 hx
  have hAi := b.tendsto_iff_forall_repr_tendsto.1 hAx i
  refine tendsto_nhds_unique (hAi.abs.const_mul _) (hAi.congr fun n ↦ ?_)
  rw [hb _ (hA n), abs_mul, Real.abs_exp, mul_left_comm, sign_mul_abs]

/-- The closure of an orbit contains, with any two elements `x` and `y`, a vector `g` with
`‖g‖² ≤ ∑ i, |x i| |y i|`. -/
private theorem exists_mem_closure_norm_sq_le
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    (hx : x ∈ closure (expOrbit 𝔱 v)) (hy : y ∈ closure (expOrbit 𝔱 v)) :
    ∃ g ∈ closure (expOrbit 𝔱 v), ‖g‖ ^ 2 ≤ ∑ i, |b.repr x i| * |b.repr y i| := by
  obtain ⟨A, hA, hAx⟩ := mem_closure_expOrbit_iff.1 hx
  obtain ⟨B, hB, hBy⟩ := mem_closure_expOrbit_iff.1 hy
  rw [b.tendsto_iff_forall_repr_tendsto] at hAx hBy
  simp only [hb _ (hA _), hb _ (hB _)] at hAx hBy
  let g : V := b.repr.symm (WithLp.toLp 2 fun i ↦
    SignType.sign (b.repr v i) * √(|b.repr x i| * |b.repr y i|))
  have hg (i) : b.repr g i = SignType.sign (b.repr v i) * √(|b.repr x i| * |b.repr y i|) := by
    simp [g]
  refine ⟨g, ?_, ?_⟩
  · -- The geometric mean is the limit of the vectors `exp ((A n + B n) / 2) v`.
    have hAB (n) : (2⁻¹ : ℝ) • (A n + B n) ∈ 𝔱 := 𝔱.smul_mem _ (add_mem (hA n) (hB n))
    refine mem_closure_expOrbit_iff.2 ⟨_, hAB, b.tendsto_iff_forall_repr_tendsto.2 fun i ↦ ?_⟩
    simp only [hb _ (hAB _), hg]
    refine (((hAx i).abs.mul (hBy i).abs).sqrt.const_mul _).congr fun n ↦ ?_
    have hexp : Real.exp (α (A n) i) * Real.exp (α (B n) i) =
        Real.exp (α ((2⁻¹ : ℝ) • (A n + B n)) i) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      simp [mul_add]
    have hsq : |Real.exp (α (A n) i) * b.repr v i| * |Real.exp (α (B n) i) * b.repr v i| =
        (Real.exp (α ((2⁻¹ : ℝ) • (A n + B n)) i) * |b.repr v i|) ^ 2 := by
      rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp, mul_pow, ← hexp]
      ring
    rw [hsq, Real.sqrt_sq (by positivity), mul_left_comm, sign_mul_abs]
  · simp only [b.norm_sq_eq_sum_sq_norm_repr, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hg, mul_pow, Real.sq_sqrt (by positivity)]
    refine mul_le_of_le_one_left (by positivity) ?_
    cases SignType.sign (b.repr v i) <;> simp

/-- The closure of an orbit has at most one element of least norm. -/
private theorem eq_of_mem_closure_expOrbit_of_norm_le
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    (hx : x ∈ closure (expOrbit 𝔱 v)) (hy : y ∈ closure (expOrbit 𝔱 v))
    (hx' : ∀ z ∈ closure (expOrbit 𝔱 v), ‖x‖ ≤ ‖z‖)
    (hy' : ∀ z ∈ closure (expOrbit 𝔱 v), ‖y‖ ≤ ‖z‖) : x = y := by
  obtain ⟨g, hgv, hg⟩ := exists_mem_closure_norm_sq_le hb hx hy
  have hsum : ∑ i, (|b.repr x i| - |b.repr y i|) ^ 2 ≤ 0 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hx' g hgv) 2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hy' g hgv) 2
    simp only [b.norm_sq_eq_sum_sq_norm_repr, Real.norm_eq_abs, sq_abs] at h2 h3 hg
    simp only [sub_sq, sq_abs, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    linarith
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1
    (le_antisymm hsum (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) i (Finset.mem_univ i)
  rw [← sign_mul_abs_repr_of_mem_closure hb hx i, ← sign_mul_abs_repr_of_mem_closure hb hy i,
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)]

/-! ### The Kempf–Ness theorem for `exp 𝔱` -/

section CompleteSpace

variable [CompleteSpace V] {hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute}

/-- The group `exp 𝔱` of a commuting subspace of self-adjoint operators has a polar
decomposition. -/
theorem hasPolarDecomposition_expSubgroup (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A) :
    (𝔱.expSubgroup hC).HasPolarDecomposition := by
  refine Subgroup.hasPolarDecomposition_iff.2 fun g hg ↦ ?_
  obtain ⟨A, hA, hgA⟩ := mem_expSubgroup.1 hg
  exact ⟨1, one_mem _, fun _ ↦ by simp, A,
    Subgroup.mem_symmetricPart.2 ⟨hs A hA, subset_linearLieAlgebra_expSubgroup hA⟩, by simp [hgA]⟩

end CompleteSpace

variable [FiniteDimensional ℝ V] {hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute}

/-- A vector `v` is minimal for `exp 𝔱` exactly when `⟪A v, v⟫ = 0` for every `A ∈ 𝔱`. -/
theorem mem_minimalVectors_expSubgroup_iff (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A) :
    v ∈ (𝔱.expSubgroup hC).minimalVectors ↔ ∀ A ∈ 𝔱, ⟪A v, v⟫_ℝ = 0 := by
  refine ⟨fun h A hA ↦ Subgroup.mem_minimalVectors.1 h A
    (Subgroup.mem_symmetricPart.2 ⟨hs A hA, subset_linearLieAlgebra_expSubgroup hA⟩), fun h ↦
    Subgroup.mem_minimalVectors_of_forall_norm_le fun g hg ↦ ?_⟩
  obtain ⟨A, hA, hgA⟩ := mem_expSubgroup.1 hg
  rw [← hgA]
  exact (hs A hA).isSymmetric.norm_le_norm_exp_apply_of_inner_eq_zero (h A hA)

/-- `MulAction.closure_orbit_subset_closure_orbit` for the orbits of `exp 𝔱`, written as images. -/
private theorem closure_expOrbit_subset (hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute)
    (hw : w ∈ closure (expOrbit 𝔱 v)) : closure (expOrbit 𝔱 w) ⊆ closure (expOrbit 𝔱 v) := by
  simp only [expOrbit, ← orbit_expSubgroup (h𝔱 := hC)] at hw ⊢
  exact MulAction.closure_orbit_subset_closure_orbit hw

/-- A minimal vector has least norm in the closure of its orbit. -/
private theorem norm_le_of_mem_closure_expOrbit (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hv : v ∈ (𝔱.expSubgroup hC).minimalVectors) (hw : w ∈ closure (expOrbit 𝔱 v)) :
    ‖v‖ ≤ ‖w‖ := by
  refine Subgroup.norm_le_of_mem_minimalVectors_of_mem_closure_orbit
    (hasPolarDecomposition_expSubgroup hs) hv ?_
  rwa [orbit_expSubgroup]

/-- A minimal vector `v` lies in the closure of the orbit of every element `z` of the closure of its
own orbit, and it vanishes at the coordinates at which `z` vanishes. -/
private theorem mask_eq_self_and_mem_closure (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    (hv : v ∈ (𝔱.expSubgroup hC).minimalVectors) {z : V} (hz : z ∈ closure (expOrbit 𝔱 v)) :
    mask b z v = v ∧ v ∈ closure (expOrbit 𝔱 z) := by
  obtain ⟨A, hA, hAz⟩ := mem_closure_expOrbit_iff.1 hz
  have h := (mask_mem_closure hb hA tendsto_const_nhds hAz).1
  have hzv := mask_eq_self_of_isLeast (fun _ ↦ norm_le_of_mem_closure_expOrbit hs hv)
    (closure_expOrbit_subset hC hz h)
  exact ⟨hzv, hzv ▸ h⟩

/-- If `x n → w` and `exp (A n) (x n) → v` with `v` minimal, then `v` lies in the closure of the
orbit of `w`. -/
private theorem mem_closure_expOrbit_of_tendsto (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hb : ∀ A ∈ 𝔱, ∀ v i, b.repr (exp A v) i = Real.exp (α A i) * b.repr v i)
    (hv : v ∈ (𝔱.expSubgroup hC).minimalVectors) {u : ℕ → V} {A : ℕ → V →L[ℝ] V}
    (hA : ∀ n, A n ∈ 𝔱) (hu : Tendsto u atTop (𝓝 w))
    (hy : Tendsto (fun n ↦ exp (A n) (u n)) atTop (𝓝 v)) : v ∈ closure (expOrbit 𝔱 w) := by
  obtain ⟨h₁, h₂, h₃⟩ := mask_mem_closure hb hA hu hy
  exact closure_expOrbit_subset hC (closure_expOrbit_subset hC h₂ h₃)
    (mask_eq_self_and_mem_closure hs hb hv h₁).2

/-- The closure of an orbit contains at most one minimal vector. -/
private theorem eq_of_mem_closure_expOrbit (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hx : x ∈ closure (expOrbit 𝔱 v)) (hy : y ∈ closure (expOrbit 𝔱 v))
    (hx' : x ∈ (𝔱.expSubgroup hC).minimalVectors) (hy' : y ∈ (𝔱.expSubgroup hC).minimalVectors) :
    x = y := by
  obtain ⟨b, α, -, hb⟩ := exists_orthonormalBasis_repr_exp_apply_eq_of_pairwise_commute hs hC
    (Fintype.card_fin _)
  -- Each of the two vectors lies in the closure of the orbit of the other.
  have key {x y : V} (hx : x ∈ closure (expOrbit 𝔱 v)) (hy : y ∈ closure (expOrbit 𝔱 v))
      (hy' : y ∈ (𝔱.expSubgroup hC).minimalVectors) : y ∈ closure (expOrbit 𝔱 x) := by
    obtain ⟨A, hA, hAx⟩ := mem_closure_expOrbit_iff.1 hx
    obtain ⟨B, hB, hBy⟩ := mem_closure_expOrbit_iff.1 hy
    refine mem_closure_expOrbit_of_tendsto hs hb hy' (fun n ↦ sub_mem (hB n) (hA n)) hAx ?_
    simpa [exp_apply_exp_apply hb (hA _) (sub_mem (hB _) (hA _))] using hBy
  exact eq_of_mem_closure_expOrbit_of_norm_le hb (key hx hx hx') (key hx hy hy')
    (fun _ ↦ norm_le_of_mem_closure_expOrbit hs hx') fun _ hz ↦
      (norm_le_of_mem_closure_expOrbit hs hy' (key hy hx hx')).trans
        (norm_le_of_mem_closure_expOrbit hs hx' hz)

/-- **The closure of every orbit of `exp 𝔱` contains exactly one minimal vector.** -/
theorem existsUnique_mem_closure_orbit_mem_minimalVectors (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute) (v : V) :
    ∃! w, w ∈ closure (MulAction.orbit (𝔱.expSubgroup hC) v) ∧
      w ∈ (𝔱.expSubgroup hC).minimalVectors := by
  obtain ⟨w, hw, hwmin, -⟩ := Subgroup.exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le
    (𝔱.expSubgroup hC) v
  refine ⟨w, ⟨hw, hwmin⟩, fun y hy ↦ ?_⟩
  rw [orbit_expSubgroup] at hw hy
  exact eq_of_mem_closure_expOrbit hs hy.1 hw hy.2 hwmin

/-- The minimal vector for `exp 𝔱` in the closure of the orbit of `v`, for a commuting subspace `𝔱`
of self-adjoint operators. The minimal vectors are its fixed points and its range
(`Submodule.toMinimalVector_eq_self_iff`, `Submodule.range_toMinimalVector`), it is constant on the
orbits of `exp 𝔱` (`Submodule.toMinimalVector_smul`), and it is continuous
(`Submodule.continuous_toMinimalVector`). -/
noncomputable def toMinimalVector (𝔱 : Submodule ℝ (V →L[ℝ] V)) (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute) (v : V) : V :=
  (existsUnique_mem_closure_orbit_mem_minimalVectors hs hC v).choose

section toMinimalVector

variable (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)

/-- `𝔱.toMinimalVector hs hC v` lies in the closure of the orbit of `v`. -/
theorem toMinimalVector_mem_closure_orbit (v : V) :
    𝔱.toMinimalVector hs hC v ∈ closure (MulAction.orbit (𝔱.expSubgroup hC) v) :=
  (existsUnique_mem_closure_orbit_mem_minimalVectors hs hC v).choose_spec.1.1

/-- `𝔱.toMinimalVector hs hC v` is a minimal vector. -/
theorem toMinimalVector_mem_minimalVectors (v : V) :
    𝔱.toMinimalVector hs hC v ∈ (𝔱.expSubgroup hC).minimalVectors :=
  (existsUnique_mem_closure_orbit_mem_minimalVectors hs hC v).choose_spec.1.2

/-- `𝔱.toMinimalVector hs hC v` is the only minimal vector in the closure of the orbit of `v`. -/
theorem toMinimalVector_eq_iff : 𝔱.toMinimalVector hs hC v = w ↔
    w ∈ closure (MulAction.orbit (𝔱.expSubgroup hC) v) ∧
      w ∈ (𝔱.expSubgroup hC).minimalVectors := by
  refine ⟨?_, fun h ↦ ((existsUnique_mem_closure_orbit_mem_minimalVectors hs hC v).choose_spec.2 w
    h).symm⟩
  rintro rfl
  exact ⟨toMinimalVector_mem_closure_orbit hs v, toMinimalVector_mem_minimalVectors hs v⟩

/-- The minimal vectors are the fixed points of `𝔱.toMinimalVector hs hC`. -/
theorem toMinimalVector_eq_self_iff :
    𝔱.toMinimalVector hs hC v = v ↔ v ∈ (𝔱.expSubgroup hC).minimalVectors := by
  rw [toMinimalVector_eq_iff, and_iff_right (subset_closure (MulAction.mem_orbit_self v))]

/-- `𝔱.toMinimalVector hs hC` is idempotent. -/
@[simp]
theorem toMinimalVector_toMinimalVector (v : V) :
    𝔱.toMinimalVector hs hC (𝔱.toMinimalVector hs hC v) = 𝔱.toMinimalVector hs hC v :=
  (toMinimalVector_eq_self_iff hs).2 (toMinimalVector_mem_minimalVectors hs v)

/-- The range of `𝔱.toMinimalVector hs hC` is the set of minimal vectors. -/
@[simp]
theorem range_toMinimalVector :
    range (𝔱.toMinimalVector hs hC) = (𝔱.expSubgroup hC).minimalVectors :=
  Subset.antisymm (range_subset_iff.2 (toMinimalVector_mem_minimalVectors hs)) fun _ hv ↦
    ⟨_, (toMinimalVector_eq_self_iff hs).2 hv⟩

/-- `𝔱.toMinimalVector hs hC` is constant on the orbits of `exp 𝔱`. -/
@[simp]
theorem toMinimalVector_smul (g : 𝔱.expSubgroup hC) (v : V) :
    𝔱.toMinimalVector hs hC (g • v) = 𝔱.toMinimalVector hs hC v := by
  rw [toMinimalVector_eq_iff, MulAction.orbit_smul]
  exact ⟨toMinimalVector_mem_closure_orbit hs v, toMinimalVector_mem_minimalVectors hs v⟩

/-- `𝔱.toMinimalVector hs hC` is invariant under `exp A` for every `A ∈ 𝔱`. -/
@[simp]
theorem toMinimalVector_exp_apply {A : V →L[ℝ] V} (hA : A ∈ 𝔱) (v : V) :
    𝔱.toMinimalVector hs hC (exp A v) = 𝔱.toMinimalVector hs hC v := by
  obtain ⟨g, hg⟩ : exp A v ∈ MulAction.orbit (𝔱.expSubgroup hC) v := by
    rw [orbit_expSubgroup]
    exact ⟨A, hA, rfl⟩
  rw [← hg, toMinimalVector_smul]

/-- `𝔱.toMinimalVector hs hC` maps every closed `exp 𝔱`-invariant set into itself. -/
theorem mapsTo_toMinimalVector {C : Set V} (hCc : IsClosed C)
    (hCi : ∀ A ∈ 𝔱, MapsTo (exp A : V →L[ℝ] V) C C) :
    MapsTo (𝔱.toMinimalVector hs hC) C C := fun v hv ↦ by
  refine closure_minimal ?_ hCc (toMinimalVector_mem_closure_orbit hs v)
  rw [orbit_expSubgroup]
  rintro _ ⟨A, hA, rfl⟩
  exact hCi A hA hv

/-- `𝔱.toMinimalVector hs hC v` has least norm in the closure of the orbit of `v`. -/
theorem norm_toMinimalVector_le_of_mem_closure_orbit
    (hw : w ∈ closure (MulAction.orbit (𝔱.expSubgroup hC) v)) :
    ‖𝔱.toMinimalVector hs hC v‖ ≤ ‖w‖ := by
  obtain ⟨m, hm, hmin, hle⟩ := Subgroup.exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le
    (𝔱.expSubgroup hC) v
  exact (toMinimalVector_eq_iff hs).2 ⟨hm, hmin⟩ ▸ hle w hw

/-- `𝔱.toMinimalVector hs hC` does not increase the norm. -/
theorem norm_toMinimalVector_le (v : V) : ‖𝔱.toMinimalVector hs hC v‖ ≤ ‖v‖ :=
  norm_toMinimalVector_le_of_mem_closure_orbit hs (subset_closure (MulAction.mem_orbit_self v))

/-- **The map sending a vector to the minimal vector in the closure of its orbit is
continuous.** -/
theorem continuous_toMinimalVector : Continuous (𝔱.toMinimalVector hs hC) := by
  obtain ⟨b, α, -, hb⟩ := exists_orthonormalBasis_repr_exp_apply_eq_of_pairwise_commute hs hC
    (Fintype.card_fin _)
  refine continuous_iff_continuousAt.2 fun v ↦ tendsto_of_subseq_tendsto fun u hu ↦ ?_
  -- The minimal vectors of a convergent sequence are bounded; let `w` be a limit point.
  obtain ⟨R, hR⟩ := hu.norm.bddAbove_range
  obtain ⟨w, -, φ, hφ, hw⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := 0)
    (r := R)) fun n ↦ mem_closedBall_zero_iff.2
      ((norm_toMinimalVector_le (hC := hC) hs (u n)).trans (hR ⟨n, rfl⟩))
  refine ⟨φ, ?_⟩
  have hwmin : w ∈ (𝔱.expSubgroup hC).minimalVectors :=
    Subgroup.isClosed_minimalVectors.mem_of_tendsto hw
      (.of_forall fun n ↦ toMinimalVector_mem_minimalVectors hs _)
  -- `w` is a limit of points in the orbits of the `u (φ n)`, so it lies in the closure of the
  -- orbit of their limit `v`.
  have hA (n : ℕ) : ∃ A ∈ 𝔱, dist (𝔱.toMinimalVector hs hC (u (φ n))) (exp A (u (φ n))) <
      1 / (n + 1) := by
    have h := toMinimalVector_mem_closure_orbit (hC := hC) hs (u (φ n))
    rw [orbit_expSubgroup] at h
    obtain ⟨_, ⟨A, hA, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 h _ (Nat.one_div_pos_of_nat (n := n))
    exact ⟨A, hA, hd⟩
  choose A hA hAd using hA
  have hAw : Tendsto (fun n ↦ exp (A n) (u (φ n))) atTop (𝓝 w) :=
    (tendsto_iff_of_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hAd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)).1 hw
  rw [(toMinimalVector_eq_iff hs).2 ⟨?_, hwmin⟩]
  · exact hw
  rw [orbit_expSubgroup]
  exact mem_closure_expOrbit_of_tendsto hs hb hwmin hA (hu.comp hφ.tendsto_atTop) hAw

end toMinimalVector

/-! ### Closed orbits -/

/-- **The Kempf–Ness theorem for `exp 𝔱`.** For a commuting subspace `𝔱` of self-adjoint operators
on a finite-dimensional real inner product space, an orbit of `exp 𝔱` is closed exactly when it
contains a minimal vector. -/
theorem isClosed_orbit_expSubgroup_iff (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A) (v : V) :
    IsClosed (MulAction.orbit (𝔱.expSubgroup hC) v) ↔
      (MulAction.orbit (𝔱.expSubgroup hC) v ∩ (𝔱.expSubgroup hC).minimalVectors).Nonempty := by
  refine ⟨fun h ↦ ⟨𝔱.toMinimalVector hs hC v, ?_, toMinimalVector_mem_minimalVectors hs v⟩, ?_⟩
  · simpa only [h.closure_eq] using toMinimalVector_mem_closure_orbit (hC := hC) hs v
  rintro ⟨m, hmv, hm⟩
  obtain ⟨b, α, -, hb⟩ := exists_orthonormalBasis_repr_exp_apply_eq_of_pairwise_commute hs hC
    (Fintype.card_fin _)
  rw [← MulAction.orbit_eq_iff.2 hmv, orbit_expSubgroup]
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  have hzm := (mask_eq_self_and_mem_closure hs hb hm hz).1
  have hz0 (i) (hi : b.repr m i ≠ 0) : b.repr z i ≠ 0 := fun h ↦ hi <| by
    rw [← hzm, repr_mask, ite_eq_left h]
  obtain ⟨A, hA, hAz⟩ := mem_closure_expOrbit_iff.1 hz
  rw [b.tendsto_iff_forall_repr_tendsto] at hAz
  simp only [hb _ (hA _)] at hAz
  -- The weights of `A n` on the support of `m` converge, and their limit is attained on `𝔱`.
  let β : 𝔱 →ₗ[ℝ] {i // b.repr m i ≠ 0} → ℝ :=
    LinearMap.pi fun i ↦ LinearMap.proj i.val ∘ₗ α ∘ₗ 𝔱.subtype
  have hβ_apply (B : 𝔱) (i : {i // b.repr m i ≠ 0}) : β B i = α B i := by
    simp only [β, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply]
  have hβ : (fun i : {i // b.repr m i ≠ 0} ↦ Real.log (b.repr z i / b.repr m i)) ∈
      LinearMap.range β := by
    refine (LinearMap.range β).isClosed_of_finiteDimensional.mem_of_tendsto
      (f := fun n ↦ β ⟨A n, hA n⟩) (b := atTop) (tendsto_pi_nhds.2 fun i ↦ ?_)
      (.of_forall fun n ↦ ⟨_, rfl⟩)
    refine (((hAz i).div_const _).log (div_ne_zero (hz0 i i.property) i.property)).congr fun n ↦ ?_
    rw [mul_div_cancel_right₀ _ i.property, Real.log_exp, hβ_apply]
  obtain ⟨B, hB⟩ := hβ
  refine ⟨B, B.property, b.repr.injective (PiLp.ext fun i ↦ ?_)⟩
  rw [hb _ B.property]
  by_cases hi : b.repr m i = 0
  · simpa [hi, eq_comm] using hAz i
  · have hpos : 0 < b.repr z i / b.repr m i :=
      (ge_of_tendsto' ((hAz i).div_const (b.repr m i)) fun n ↦ by
        rw [mul_div_cancel_right₀ _ hi]
        exact (Real.exp_pos _).le).lt_of_ne' (div_ne_zero (hz0 i hi) hi)
    have hBi : α B i = Real.log (b.repr z i / b.repr m i) :=
      (hβ_apply B ⟨i, hi⟩).symm.trans (congr_fun hB ⟨i, hi⟩)
    rw [hBi, Real.exp_log hpos, div_mul_cancel₀ _ hi]

/-- If, along a sequence in a real vector space `U`, the linear forms `α i` with `i ∈ s` converge and
those with `i ∈ t` tend to `-∞`, then some element of `U` is a zero of the former and negative on the
latter. -/
private theorem exists_apply_eq_zero_and_apply_neg {U ι : Type*} [Finite ι] [AddCommGroup U]
    [Module ℝ U] (α : U →ₗ[ℝ] ι → ℝ) {a : ℕ → U} {s t : Set ι}
    (hs : ∀ i ∈ s, ∃ c, Tendsto (fun n ↦ α (a n) i) atTop (𝓝 c))
    (ht : ∀ i ∈ t, Tendsto (fun n ↦ α (a n) i) atTop atBot) :
    ∃ u, (∀ i ∈ s, α u i = 0) ∧ ∀ i ∈ t, α u i < 0 := by
  -- `β` collects the forms of index in `s`, and `g (β u)` has the same values under `β` as `u`.
  let β : U →ₗ[ℝ] s → ℝ := LinearMap.pi fun i ↦ LinearMap.proj i.val ∘ₗ α
  obtain ⟨g, hg⟩ : ∃ g : (s → ℝ) →ₗ[ℝ] U, ∀ u, β (g (β u)) = β u := by
    obtain ⟨r, hr⟩ := β.rangeRestrict.exists_rightInverse_of_surjective β.range_rangeRestrict
    obtain ⟨g, hg⟩ := r.exists_extend
    refine ⟨g, fun u ↦ ?_⟩
    have h : g (β u) = r (β.rangeRestrict u) := LinearMap.congr_fun hg (β.rangeRestrict u)
    rw [h]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (β.rangeRestrict u))
  choose! c hc using hs
  have hlim : Tendsto (fun n ↦ β (a n)) atTop (𝓝 fun i ↦ c i) :=
    tendsto_pi_nhds.2 fun i ↦ hc i i.property
  -- For large `n`, the element `a n - g (β (a n))` is as required.
  have hneg : ∀ᶠ n in atTop, ∀ i ∈ t, α (a n - g (β (a n))) i < 0 := by
    refine (eventually_all_finite t.toFinite).2 fun i hi ↦ ?_
    let ℓ : (s → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i ∘ₗ α ∘ₗ g
    have h : Tendsto (fun n ↦ ℓ (β (a n))) atTop (𝓝 _) :=
      (ℓ.continuous_of_finiteDimensional.tendsto _).comp hlim
    filter_upwards [((ht i hi).atBot_add h.neg).eventually_lt_atBot 0] with n hn
    rw [map_sub, Pi.sub_apply, sub_eq_add_neg]
    exact hn
  obtain ⟨n, hn⟩ := hneg.exists
  refine ⟨_, fun i hi ↦ ?_, hn⟩
  rw [map_sub, Pi.sub_apply, sub_eq_zero]
  exact (congr_fun (hg (a n)) ⟨i, hi⟩).symm

/-- **The minimal vector is reached, up to `exp 𝔱`, along a one-parameter subgroup.** For every `v`
there is `A ∈ 𝔱` such that `exp (t A) v` converges, as `t → ∞`, to a point of the orbit of the
minimal vector in the closure of the orbit of `v`. -/
theorem exists_tendsto_exp_smul_apply_mem_orbit_toMinimalVector (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute) (v : V) :
    ∃ A ∈ 𝔱, ∃ w ∈ MulAction.orbit (𝔱.expSubgroup hC) (𝔱.toMinimalVector hs hC v),
      Tendsto (fun t : ℝ ↦ exp (t • A) v) atTop (𝓝 w) := by
  obtain ⟨b, α, -, hb⟩ := exists_orthonormalBasis_repr_exp_apply_eq_of_pairwise_commute hs hC
    (Fintype.card_fin _)
  have hmin := toMinimalVector_mem_minimalVectors (hC := hC) hs v
  have hcl := toMinimalVector_mem_closure_orbit (hC := hC) hs v
  set m := 𝔱.toMinimalVector hs hC v
  rw [orbit_expSubgroup] at hcl
  obtain ⟨A, hA, hAm⟩ := mem_closure_expOrbit_iff.1 hcl
  -- The limit is `v` with the coordinates outside the support of `m` set to `0`.
  have hw : mask b m v ∈ MulAction.orbit (𝔱.expSubgroup hC) m := by
    rw [← ((isClosed_orbit_expSubgroup_iff hs m).2 ⟨m, MulAction.mem_orbit_self m,
      hmin⟩).closure_eq, orbit_expSubgroup]
    exact (mask_mem_closure hb hA tendsto_const_nhds hAm).1
  rw [b.tendsto_iff_forall_repr_tendsto] at hAm
  simp only [hb _ (hA _)] at hAm
  have hv0 (i) (hi : b.repr m i ≠ 0) : b.repr v i ≠ 0 := fun h ↦ hi <|
    tendsto_nhds_unique (hAm i) (by simp [h])
  -- `B` has weight `0` on the support of `m`, and negative weights at the other nonzero coordinates
  -- of `v`.
  obtain ⟨B, hB0, hBneg⟩ := exists_apply_eq_zero_and_apply_neg (α ∘ₗ 𝔱.subtype)
    (a := fun n ↦ ⟨A n, hA n⟩) (s := {i | b.repr m i ≠ 0})
    (t := {i | b.repr m i = 0 ∧ b.repr v i ≠ 0})
    (fun i hi ↦ by
      refine ⟨_, (((hAm i).div_const _).log (div_ne_zero hi (hv0 i hi))).congr fun n ↦ ?_⟩
      rw [mul_div_cancel_right₀ _ (hv0 i hi), Real.log_exp, LinearMap.comp_apply,
        Submodule.subtype_apply])
    (fun i hi ↦ by
      have h := (hAm i).div_const (b.repr v i)
      rw [hi.1, zero_div] at h
      refine Real.tendsto_exp_comp_nhds_zero.1 (h.congr fun n ↦ ?_)
      rw [mul_div_cancel_right₀ _ hi.2, LinearMap.comp_apply, Submodule.subtype_apply])
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hB0 hBneg
  refine ⟨B, B.property, _, hw, b.tendsto_iff_forall_repr_tendsto.2 fun i ↦ ?_⟩
  simp only [repr_mask, hb _ (𝔱.smul_mem _ B.property), map_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · by_cases hvi : b.repr v i = 0
    · simp [hvi]
    · have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (hBneg i ⟨hi, hvi⟩))).mul_const (b.repr v i)
      simpa using h
  · simp [hB0 i hi]

/-- **The closure of every orbit of `exp 𝔱` contains exactly one closed orbit.** -/
theorem existsUnique_isClosed_orbit_subset_closure (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute) (v : V) :
    ∃! O : Set V, (∃ w, O = MulAction.orbit (𝔱.expSubgroup hC) w ∧ IsClosed O) ∧
      O ⊆ closure (MulAction.orbit (𝔱.expSubgroup hC) v) := by
  have hmem := toMinimalVector_mem_closure_orbit (hC := hC) hs v
  have hmin := toMinimalVector_mem_minimalVectors (hC := hC) hs v
  refine ⟨MulAction.orbit (𝔱.expSubgroup hC) (𝔱.toMinimalVector hs hC v), ⟨⟨_, rfl,
    (isClosed_orbit_expSubgroup_iff hs _).2 ⟨_, MulAction.mem_orbit_self _, hmin⟩⟩, ?_⟩, ?_⟩
  · exact subset_closure.trans (MulAction.closure_orbit_subset_closure_orbit hmem)
  · rintro _ ⟨⟨w, rfl, hw⟩, hwv⟩
    obtain ⟨m, hmw, hm⟩ := (isClosed_orbit_expSubgroup_iff hs w).1 hw
    rw [(toMinimalVector_eq_iff hs).2 ⟨hwv hmw, hm⟩, MulAction.orbit_eq_iff.2 hmw]

/-! ### Separation of closed invariant sets -/

/-- **Separation of closed invariant sets.** Let `𝔱` be a commuting subspace of self-adjoint
operators on a finite-dimensional real inner product space. Two disjoint closed sets that are
invariant under `exp A` for every `A ∈ 𝔱` are separated by a continuous function with values in
`[0, 1]` that is invariant under `exp A` for every `A ∈ 𝔱`. -/
theorem exists_continuous_zero_one_of_isClosed_of_mapsTo_exp (hs : ∀ A ∈ 𝔱, IsSelfAdjoint A)
    (hC : (𝔱 : Set (V →L[ℝ] V)).Pairwise Commute) {C D : Set V} (hCc : IsClosed C)
    (hDc : IsClosed D) (hCi : ∀ A ∈ 𝔱, MapsTo (exp A : V →L[ℝ] V) C C)
    (hDi : ∀ A ∈ 𝔱, MapsTo (exp A : V →L[ℝ] V) D D) (hCD : Disjoint C D) :
    ∃ f : C(V, ℝ), (∀ A ∈ 𝔱, ∀ v, f (exp A v) = f v) ∧ EqOn f 0 C ∧ EqOn f 1 D ∧
      ∀ v, f v ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hCc hDc hCD
  refine ⟨f.comp ⟨𝔱.toMinimalVector hs hC, continuous_toMinimalVector hs⟩, fun A hA v ↦ ?_,
    fun v hv ↦ hf0 (mapsTo_toMinimalVector hs hCc hCi hv),
    fun v hv ↦ hf1 (mapsTo_toMinimalVector hs hDc hDi hv), fun v ↦ hf _⟩
  simp [toMinimalVector_exp_apply hs hA]

end Submodule
