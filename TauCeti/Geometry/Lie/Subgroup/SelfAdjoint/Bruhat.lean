/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MinimalParabolic
import TauCeti.Analysis.Matrix.GeneralLinearGroup.RelativePosition
import TauCeti.Geometry.Lie.Subgroup.ProductNeighborhood
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The Bruhat decomposition of a self-adjoint linear group

Let `G` be a closed subgroup of `GL m ℝ`, stable under transposition and containing the line
`t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`; for instance a closed transpose-stable
subgroup with finitely many components (`Subgroup.expUnit_smul_mem_of_isClosed`). Let `𝔞` be a
maximal abelian subspace of the symmetric part of its Lie algebra and `H₀` a regular element of `𝔞`,
and put

* `K = G ⊓ unitarySubgroup (GL m ℝ)`, `M = G.orthogonalCentralizer 𝔞` and
  `N_K(𝔞) = G.orthogonalNormalizer 𝔞`;
* `N = G.dynamicUnipotent H₀` and `N⁻ = G.dynamicUnipotent (-H₀)`;
* `P = G.minimalParabolic 𝔞 H₀ = M * exp 𝔞 * N`, the minimal parabolic subgroup.

This file proves that `G` is the disjoint union of the double cosets `P * k * P`, for `k` in
`N_K(𝔞)` modulo `M`, and that `(u, p) ↦ u * k * p` is a bijection from `(N ∩ k N⁻ k⁻¹) × P` onto
`P * k * P`. No connectedness of `G` and no condition on its components is assumed.

## The proof

Write `exp (-t H₀) * g = k(t) * p(t)` with `k(t) ∈ K` and `p(t) ∈ P`, and let `w ∈ K` be a limit
point of `k(t)` as `t → ∞`. Then `w⁻¹ * H₀ * w` commutes with `H₀`
(`Subgroup.commute_inv_mul_mul_of_tendsto`), and `w` normalizes `𝔞` because `H₀` is regular. As
`𝔤 = Lie N⁻ + Lie P`, elements of `G` near `w` lie in `w * N⁻ * P`, with small factor in `N⁻`. This
holds for `k(t)` at some times `t → ∞`, and `w` normalizes `exp 𝔞`, so `g = w * v * p` with
`v ∈ N⁻` and `p ∈ P`. The conjugates of `w * v * w⁻¹` by `exp (-t H₀)` tend to `1` along these
times, so `w * v * w⁻¹ ∈ N`.

For disjointness, `P * k * P = N * k * P`, since `k` normalizes `M * exp 𝔞`. If `u * k = k' * p`
with `u ∈ N` and `p ∈ P`, then conjugating `u` by `exp (-t H₀)` keeps `k'⁻¹ * u * k` in `P`, which
is closed, so that `k'⁻¹ * k ∈ K ∩ P = M` in the limit.

## Main results

All in the namespace `Subgroup.IsMaximalAbelianSymmetric`:

* `mem_doubleCoset_minimalParabolic_iff`: `P * k * P = N * k * P` for `k ∈ N_K(𝔞)`.
* `exists_mem_doubleCoset_minimalParabolic`, `iUnion_doubleCoset_minimalParabolic`: `G` is the union
  of the double cosets `P * k * P` with `k ∈ N_K(𝔞)`.
* `inv_mul_mem_orthogonalCentralizer_of_not_disjoint`, `doubleCoset_minimalParabolic_eq_iff`: two of
  them meet, or are equal, only when `k⁻¹ * k' ∈ M`.
* `existsUnique_dynamicUnipotent_mul_mul_minimalParabolic`: the coordinates `(u, p)` on `P * k * P`.
* `mem_dynamicParabolic_iff_exists_mem_doubleCoset`: the dynamic parabolic subgroup of `H₀` is the
  union of the `P * k * P` with `k ∈ N_K(𝔞)` commuting with `H₀`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §4.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Filter Topology

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]
variable {G : Subgroup (GL m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)} {H₀ : Matrix m m ℝ}

/-- Moving `exp (t X)` across `w` replaces `X` by `w⁻¹ * X * w`. -/
private theorem expUnit_smul_mul (w : GL m ℝ) (X : Matrix m m ℝ) (t : ℝ) :
    TauCeti.expUnit (t • X) * w =
      w * TauCeti.expUnit (t • (((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * X * w)) := by
  rw [← smul_mul_assoc, ← mul_smul_comm, TauCeti.expUnit_units_conj']
  group

/-- If the conjugates of `v` by `exp (-t i W)`, with `W = w⁻¹ * X * w`, tend to `1` while
`t i → ∞`, then `w * v * w⁻¹` lies in the dynamic unipotent subgroup of the symmetric matrix `X`. -/
private theorem conj_mem_dynamicUnipotent_of_tendsto {X : Matrix m m ℝ} (hX : X.IsSymm)
    {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l atTop) {v w : GL m ℝ}
    (hv : v ∈ G) (hw : w ∈ G)
    (h : Tendsto (fun i ↦
      (TauCeti.expUnit (t i • (((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * X * w)))⁻¹ * v *
        TauCeti.expUnit (t i • (((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * X * w))) l (𝓝 1)) :
    w * v * w⁻¹ ∈ G.dynamicUnipotent X := by
  refine mem_dynamicUnipotent_of_tendsto hX (mul_mem (mul_mem hw hv) (inv_mem hw)) ht ?_
  have h1 := (Units.continuous_val.tendsto _).comp
    (((tendsto_const_nhds (x := w)).mul h).mul (tendsto_const_nhds (x := w⁻¹)))
  rw [mul_one, mul_inv_cancel, Units.val_one] at h1
  refine h1.congr fun i ↦ ?_
  rw [Function.comp_apply, ← TauCeti.expUnit_coe, ← TauCeti.expUnit_coe, ← Units.val_mul,
    ← Units.val_mul, ← smul_mul_assoc, ← mul_smul_comm, TauCeti.expUnit_units_conj', neg_smul,
    TauCeti.expUnit_neg]
  congr 1
  group

/-- `w⁻¹ * H * w ∈ 𝔞` for `w ∈ N_K(𝔞)` and `H ∈ 𝔞`. -/
private theorem inv_mul_mul_mem {w : GL m ℝ} (hw : w ∈ G.orthogonalNormalizer 𝔞)
    {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : ((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * H * w ∈ 𝔞 := by
  have h := (mem_orthogonalNormalizer.1 (inv_mem hw)).2.2 H hH
  rwa [TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup (mem_orthogonalNormalizer.1 hw).2.1,
    transpose_transpose,
    ← TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup (mem_orthogonalNormalizer.1 hw).2.1] at h

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-! ### Elements of `N_K(𝔞)` and the opposite unipotent group -/

/-- For a regular element `H₀` of `𝔞`, an orthogonal element `w` of `G` normalizes `𝔞` as soon as
`w⁻¹ * H₀ * w` commutes with `H₀`. -/
theorem mem_orthogonalNormalizer_of_commute (hH₀ : G.IsRegularElement 𝔞 H₀) {w : GL m ℝ}
    (hwG : w ∈ G) (hwK : w ∈ unitarySubgroup (GL m ℝ))
    (hw : Commute (((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * H₀ * w) H₀) :
    w ∈ G.orthogonalNormalizer 𝔞 := by
  have hwT := TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hwK
  have hconj {v : GL m ℝ} (hv : v ∈ G) {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieAlgebra) :
      (v : Matrix m m ℝ) * Z * ((v⁻¹ : GL m ℝ) : Matrix m m ℝ) ∈ G.linearLieAlgebra :=
    mem_linearLieAlgebra_iff.2 fun t ↦ by
      rw [← smul_mul_assoc, ← mul_smul_comm, TauCeti.expUnit_units_conj]
      exact mul_mem (mul_mem hv (mem_linearLieAlgebra_iff.1 hZ t)) (inv_mem hv)
  have hW : ((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * H₀ * w ∈ 𝔞 := by
    refine (hH₀.mem_iff_commute h𝔞).2 ⟨?_, ?_, hw⟩
    · simpa only [inv_inv] using hconj (inv_mem hwG) (h𝔞.mem_linearLieAlgebra H₀ hH₀.mem)
    · rw [IsSymm, hwT, transpose_mul, transpose_mul, transpose_transpose, h𝔞.isSymm H₀ hH₀.mem,
        mul_assoc]
  refine mem_orthogonalNormalizer.2 ⟨hwG, hwK, fun H hH ↦ (hH₀.mem_iff_commute h𝔞).2 ⟨?_, ?_, ?_⟩⟩
  · rw [← hwT]
    exact hconj hwG (h𝔞.mem_linearLieAlgebra H hH)
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h𝔞.isSymm H hH, mul_assoc]
  · -- Conjugate by `w` the relation that `H` commutes with `w⁻¹ * H₀ * w`.
    have h := congrArg (fun A ↦ (w : Matrix m m ℝ) * A * ((w⁻¹ : GL m ℝ) : Matrix m m ℝ))
      (h𝔞.commute H hH _ hW).eq
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at h
    rw [← hwT, commute_iff_eq]
    simpa only [mul_assoc] using h

/-- **`N⁻ ∩ P = 1`**, for the opposite unipotent group `N⁻ = G.dynamicUnipotent (-H₀)` and any
`H₀ ∈ 𝔞`. -/
theorem dynamicUnipotent_neg_inf_minimalParabolic (hH₀ : H₀ ∈ 𝔞) :
    G.dynamicUnipotent (-H₀) ⊓ G.minimalParabolic 𝔞 H₀ = ⊥ := by
  rw [eq_bot_iff, ← dynamicParabolic_inf_dynamicUnipotent_neg G (h𝔞.isSymm H₀ hH₀), inf_comm]
  exact inf_le_inf_right _ (h𝔞.minimalParabolic_le_dynamicParabolic hH₀)

/-- The factors of `v * p` with `v ∈ N⁻` and `p ∈ P` are unique. -/
private theorem eq_and_eq_of_mul_eq (hH₀ : H₀ ∈ 𝔞) {v v' p p' : GL m ℝ}
    (hv : v ∈ G.dynamicUnipotent (-H₀)) (hv' : v' ∈ G.dynamicUnipotent (-H₀))
    (hp : p ∈ G.minimalParabolic 𝔞 H₀) (hp' : p' ∈ G.minimalParabolic 𝔞 H₀)
    (h : v * p = v' * p') : v = v' ∧ p = p' := by
  have h1 : v'⁻¹ * v = p' * p⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have h2 : v'⁻¹ * v ∈ G.dynamicUnipotent (-H₀) ⊓ G.minimalParabolic 𝔞 H₀ :=
    mem_inf.2 ⟨mul_mem (inv_mem hv') hv, h1 ▸ mul_mem hp' (inv_mem hp)⟩
  rw [h𝔞.dynamicUnipotent_neg_inf_minimalParabolic hH₀, mem_bot, inv_mul_eq_one] at h2
  obtain rfl := h2
  exact ⟨rfl, mul_left_cancel h⟩

/-- `M * exp 𝔞` normalizes the dynamic unipotent subgroup of each element of `𝔞`. -/
private theorem conj_mem_dynamicUnipotent {X : Matrix m m ℝ} (hX : X ∈ 𝔞) {k : GL m ℝ}
    (hk : k ∈ G.orthogonalCentralizer 𝔞) {H : Matrix m m ℝ} (hH : H ∈ 𝔞) {u : GL m ℝ}
    (hu : u ∈ G.dynamicUnipotent X) :
    k * TauCeti.expUnit H * u * (k * TauCeti.expUnit H)⁻¹ ∈ G.dynamicUnipotent X :=
  mul_mul_inv_mem_dynamicUnipotent
    (dynamicLevi_le_dynamicParabolic G X (h𝔞.mul_expUnit_mem_dynamicLevi hX hk hH)) hu

/-! ### Existence -/

/-- Near `w ∈ G`, the elements of `G` lie in `w * N⁻ * P`, with factor in `N⁻` near `1`. -/
private theorem eventually_exists_mul_eq (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G) (hH₀ : G.IsRegularElement 𝔞 H₀) {ι : Type*} {l : Filter ι}
    {k : ι → GL m ℝ} {w : GL m ℝ} (hkG : ∀ i, k i ∈ G) (hw : w ∈ G) (hk : Tendsto k l (𝓝 w))
    {U : Set (GL m ℝ)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ i in l, ∃ v ∈ G.dynamicUnipotent (-H₀), v ∈ U ∧ ∃ p ∈ G.minimalParabolic 𝔞 H₀,
      v * p = w⁻¹ * k i := by
  have h1 : Tendsto (fun i ↦ (⟨w⁻¹ * k i, mul_mem (inv_mem hw) (hkG i)⟩ : G)) l (𝓝 1) := by
    rw [tendsto_subtype_rng]
    simpa using (tendsto_const_nhds (x := w⁻¹)).mul hk
  exact h1.eventually (eventually_exists_mem_mul_eq_of_linearLieSubalgebra_le_sup hG
    (dynamicUnipotent_le G _) (h𝔞.linearLieSubalgebra_le_sup_dynamicUnipotent_neg hstar hH₀) hU)

/-- If `exp (-t i H₀) * g = k i * p i` with `k i ∈ G` tending to `w ∈ N_K(𝔞)`, `p i ∈ P` and
`t i → ∞`, then `g = u * w * p` with `u ∈ N ∩ w N⁻ w⁻¹` and `p ∈ P`. -/
private theorem exists_mul_mul_eq_of_tendsto (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G) (hH₀ : G.IsRegularElement 𝔞 H₀) {ι : Type*} {l : Filter ι}
    [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l atTop) {k p : ι → GL m ℝ} {w g : GL m ℝ}
    (hkG : ∀ i, k i ∈ G) (hw : w ∈ G.orthogonalNormalizer 𝔞) (hk : Tendsto k l (𝓝 w))
    (hp : ∀ i, p i ∈ G.minimalParabolic 𝔞 H₀)
    (hg : ∀ i, k i * p i = TauCeti.expUnit ((-t i) • H₀) * g) :
    ∃ u ∈ G.dynamicUnipotent H₀, ∃ q ∈ G.minimalParabolic 𝔞 H₀,
      w⁻¹ * u * w ∈ G.dynamicUnipotent (-H₀) ∧ u * w * q = g := by
  have hwG : w ∈ G := (mem_orthogonalNormalizer.1 hw).1
  set W := ((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * H₀ * w
  have hW : W ∈ 𝔞 := inv_mul_mul_mem hw hH₀.mem
  let E (r : ℝ) : GL m ℝ := TauCeti.expUnit (r • W)
  have hEP (r : ℝ) : E r ∈ G.minimalParabolic 𝔞 H₀ :=
    expUnit_mem_minimalParabolic (𝔞.smul_mem r hW)
  have hEN (r : ℝ) {v : GL m ℝ} (hv : v ∈ G.dynamicUnipotent (-H₀)) :
      E r * v * (E r)⁻¹ ∈ G.dynamicUnipotent (-H₀) := by
    have h := h𝔞.conj_mem_dynamicUnipotent (neg_mem hH₀.mem) (one_mem _) (𝔞.smul_mem r hW) hv
    rwa [one_mul] at h
  have hEE (r : ℝ) : E (-r) = (E r)⁻¹ := by simp only [E, neg_smul, TauCeti.expUnit_neg]
  have hEw (r : ℝ) : TauCeti.expUnit (r • H₀) * w = w * E r := expUnit_smul_mul w H₀ r
  have hEw' (i : ι) : w⁻¹ * k i * p i = E (-t i) * (w⁻¹ * g) := by
    have h : w⁻¹ * TauCeti.expUnit ((-t i) • H₀) = E (-t i) * w⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hEw, mul_inv_cancel_right]
    rw [mul_assoc, hg, ← mul_assoc, h, mul_assoc]
  -- One good index gives `g = w * v * q` with `v ∈ N⁻` and `q ∈ P`.
  obtain ⟨i₀, v₀, hv₀, -, q₀, hq₀, h₀⟩ :=
    (h𝔞.eventually_exists_mul_eq hG hstar hH₀ hkG hwG hk univ_mem).exists
  set v := E (t i₀) * v₀ * (E (t i₀))⁻¹
  set q := E (t i₀) * q₀ * p i₀
  have hv : v ∈ G.dynamicUnipotent (-H₀) := hEN _ hv₀
  have hq : q ∈ G.minimalParabolic 𝔞 H₀ := mul_mem (mul_mem (hEP _) hq₀) (hp _)
  have hvq : w⁻¹ * g = v * q := by
    have h := hEw' i₀
    rw [← h₀, hEE, eq_inv_mul_iff_mul_eq] at h
    rw [← h]
    simp only [v, q]
    group
  -- By uniqueness of the factors, the conjugates of `v` by `exp (-t i W)` tend to `1`.
  have hlim : Tendsto (fun i ↦ (E (t i))⁻¹ * v * E (t i)) l (𝓝 1) := by
    refine tendsto_iff_eventually.2 fun {U} hU ↦ ?_
    filter_upwards [h𝔞.eventually_exists_mul_eq hG hstar hH₀ hkG hwG hk hU]
      with i ⟨v', hv', hv'U, q', hq', h'⟩
    have h := hEw' i
    rw [← h', hvq, hEE] at h
    have h1 := hEN (-t i) hv
    rw [hEE, inv_inv] at h1
    rw [← (h𝔞.eq_and_eq_of_mul_eq hH₀.mem hv' h1 (mul_mem hq' (hp i))
      (mul_mem (inv_mem (hEP (t i))) hq) (by rw [← mul_assoc, h]; group)).1]
    exact hv'U
  -- So those of `w * v * w⁻¹` by `exp (-t i H₀)` do too, and `w * v * w⁻¹ ∈ N`.
  have hu : w * v * w⁻¹ ∈ G.dynamicUnipotent H₀ := conj_mem_dynamicUnipotent_of_tendsto
    (h𝔞.isSymm H₀ hH₀.mem) ht (dynamicUnipotent_le _ _ hv) hwG hlim
  refine ⟨_, hu, q, hq, ?_, ?_⟩
  · convert hv using 1
    group
  · rw [inv_mul_cancel_right, mul_assoc, ← hvq, mul_inv_cancel_left]

/-- **The Bruhat decomposition, with coordinates**: every element of `G` is `u * k * p` with
`k ∈ N_K(𝔞)`, `p ∈ P`, `u ∈ N` and `k⁻¹ * u * k ∈ N⁻`. -/
theorem exists_dynamicUnipotent_mul_mul_eq (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) {g : GL m ℝ} (hg : g ∈ G) :
    ∃ k ∈ G.orthogonalNormalizer 𝔞, ∃ u ∈ G.dynamicUnipotent H₀, ∃ p ∈ G.minimalParabolic 𝔞 H₀,
      k⁻¹ * u * k ∈ G.dynamicUnipotent (-H₀) ∧ u * k * p = g := by
  have hmem (n : ℕ) : TauCeti.expUnit ((-(n : ℝ)) • H₀) * g ∈ G :=
    mul_mem (h𝔞.expUnit_mem (𝔞.smul_mem _ hH₀.mem)) hg
  choose k hk p hp hkp using fun n ↦ h𝔞.exists_mul_eq hG hstar hexp hH₀ (hmem n)
  -- A limit point of `k n`, along an ultrafilter finer than `atTop`.
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _)
  obtain ⟨w, hw, hlw⟩ := (isCompact_unitarySubgroup.inter_left hG).ultrafilter_le_nhds
    (l.map k) (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (univ_mem' fun n ↦ mem_inf.1 (hk n)))
  have hkw : Tendsto k l (𝓝 w) := hlw
  have hc := commute_inv_mul_mul_of_tendsto (h𝔞.isSymm H₀ hH₀.mem) ht hkw hw.2 (g := g) fun n ↦ by
    rw [← hkp n, inv_mul_cancel_left]
    exact dynamicParabolic_mono le_top H₀ (h𝔞.minimalParabolic_le_dynamicParabolic hH₀.mem (hp n))
  have hwN := h𝔞.mem_orthogonalNormalizer_of_commute hH₀ hw.1 hw.2 hc
  exact ⟨w, hwN, h𝔞.exists_mul_mul_eq_of_tendsto hG hstar hH₀ ht (fun n ↦ (mem_inf.1 (hk n)).1)
    hwN hkw hp hkp⟩

/-! ### The double cosets -/

/-- **`P * k * P = N * k * P`** for `k ∈ N_K(𝔞)`, since `k` normalizes `M * exp 𝔞`. -/
theorem mem_doubleCoset_minimalParabolic_iff (hH₀ : H₀ ∈ 𝔞) {k : GL m ℝ}
    (hk : k ∈ G.orthogonalNormalizer 𝔞) {g : GL m ℝ} :
    g ∈ DoubleCoset.doubleCoset k (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀) ↔
      ∃ u ∈ G.dynamicUnipotent H₀, ∃ p ∈ G.minimalParabolic 𝔞 H₀, u * k * p = g := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨p, hp, p', hp', rfl⟩
    obtain ⟨a, ha, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic hH₀).1 hp
    refine ⟨_, h𝔞.conj_mem_dynamicUnipotent hH₀ ha hH hu,
      k⁻¹ * (a * TauCeti.expUnit H) * k * p', mul_mem ?_ hp', by group⟩
    -- `k⁻¹ * a * k ∈ M` and `k⁻¹ * exp H * k = exp (k⁻¹ * H * k)`.
    have ha' : k⁻¹ * a * k ∈ G.orthogonalCentralizer 𝔞 := by
      have h := (normal_orthogonalCentralizer_subgroupOf G 𝔞).conj_mem
        ⟨a, orthogonalCentralizer_le_orthogonalNormalizer G 𝔞 ha⟩ (mem_subgroupOf.2 ha)
        ⟨k⁻¹, inv_mem hk⟩
      simpa [mem_subgroupOf] using h
    have h := mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ ha')
      (expUnit_mem_minimalParabolic (G := G) (H₀ := H₀) (inv_mul_mul_mem hk hH))
    rw [TauCeti.expUnit_units_conj'] at h
    convert h using 1
    group
  · rintro ⟨u, hu, p, hp, rfl⟩
    exact ⟨u, dynamicUnipotent_le_minimalParabolic G 𝔞 H₀ hu, p, hp, rfl⟩

/-- **`G` is the union of the double cosets `P * k * P` with `k ∈ N_K(𝔞)`**: the existence half of
the Bruhat decomposition. -/
theorem exists_mem_doubleCoset_minimalParabolic (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) {g : GL m ℝ} (hg : g ∈ G) :
    ∃ k ∈ G.orthogonalNormalizer 𝔞,
      g ∈ DoubleCoset.doubleCoset k (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀) := by
  obtain ⟨k, hk, u, hu, p, hp, -, rfl⟩ :=
    h𝔞.exists_dynamicUnipotent_mul_mul_eq hG hstar hexp hH₀ hg
  exact ⟨k, hk, (h𝔞.mem_doubleCoset_minimalParabolic_iff hH₀.mem hk).2 ⟨u, hu, p, hp, rfl⟩⟩

/-- `G` is the union of the double cosets `P * k * P` with `k ∈ N_K(𝔞)`, as an equality of sets. -/
theorem iUnion_doubleCoset_minimalParabolic (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) :
    ⋃ k ∈ G.orthogonalNormalizer 𝔞,
      DoubleCoset.doubleCoset k (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀) =
        (G : Set (GL m ℝ)) := by
  ext g
  simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]
  refine ⟨?_, fun hg ↦ h𝔞.exists_mem_doubleCoset_minimalParabolic hG hstar hexp hH₀ hg⟩
  rintro ⟨k, hk, hg⟩
  obtain ⟨p, hp, p', hp', rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
  have hP := h𝔞.minimalParabolic_le hH₀.mem
  exact mul_mem (mul_mem (hP hp) (mem_orthogonalNormalizer.1 hk).1) (hP hp')

/-- If `u * k * p = u' * k' * p'` with `k, k' ∈ N_K(𝔞)`, `u, u' ∈ N` and `p, p' ∈ P`, then
`k⁻¹ * k' ∈ M`. Here `H₀` can be any element of `𝔞`, regular or not. -/
theorem inv_mul_mem_orthogonalCentralizer_of_mul_mul_eq (hG : IsClosed (G : Set (GL m ℝ)))
    (hH₀ : H₀ ∈ 𝔞) {k k' : GL m ℝ} (hk : k ∈ G.orthogonalNormalizer 𝔞)
    (hk' : k' ∈ G.orthogonalNormalizer 𝔞) {u u' p p' : GL m ℝ} (hu : u ∈ G.dynamicUnipotent H₀)
    (hu' : u' ∈ G.dynamicUnipotent H₀) (hp : p ∈ G.minimalParabolic 𝔞 H₀)
    (hp' : p' ∈ G.minimalParabolic 𝔞 H₀) (h : u * k * p = u' * k' * p') :
    k⁻¹ * k' ∈ G.orthogonalCentralizer 𝔞 := by
  -- `x = u⁻¹ * u' ∈ N` satisfies `k⁻¹ * x * k' ∈ P`.
  have hx : u⁻¹ * u' ∈ G.dynamicUnipotent H₀ := mul_mem (inv_mem hu) hu'
  set x := u⁻¹ * u'
  have hxP : k⁻¹ * x * k' ∈ G.minimalParabolic 𝔞 H₀ := by
    convert mul_mem hp (inv_mem hp') using 1
    simp only [x]
    rw [eq_mul_inv_iff_mul_eq, ← mul_left_cancel_iff (a := u * k), h]
    group
  -- The same holds for its conjugates by `exp (-t H₀)`, which tend to `1`.
  let y (t : ℝ) : GL m ℝ := TauCeti.expUnit ((-t) • H₀) * x * TauCeti.expUnit (t • H₀)
  have hy : Tendsto y atTop (𝓝 1) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
    refine (mem_dynamicUnipotent.1 hx).2.congr fun t ↦ ?_
    simp only [y, Function.comp_apply, Units.val_mul, TauCeti.expUnit_coe]
  have hyP (t : ℝ) : k⁻¹ * y t * k' ∈ G.minimalParabolic 𝔞 H₀ := by
    have h1 := expUnit_smul_mul k H₀ (-t)
    have h2 : k⁻¹ * TauCeti.expUnit ((-t) • H₀) =
        TauCeti.expUnit ((-t) • (((k⁻¹ : GL m ℝ) : Matrix m m ℝ) * H₀ * k)) * k⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, mul_inv_cancel_right]
    have h3 := mul_mem (mul_mem
      (expUnit_mem_minimalParabolic (𝔞.smul_mem (-t) (inv_mul_mul_mem hk hH₀))) hxP)
      (expUnit_mem_minimalParabolic (𝔞.smul_mem t (inv_mul_mul_mem hk' hH₀)))
    convert h3 using 1
    calc k⁻¹ * y t * k'
        = k⁻¹ * TauCeti.expUnit ((-t) • H₀) * x * (TauCeti.expUnit (t • H₀) * k') := by
          simp only [y]; group
      _ = _ := by rw [h2, expUnit_smul_mul k' H₀ t]; group
  have hlim : k⁻¹ * k' ∈ G.minimalParabolic 𝔞 H₀ := by
    have h1 := ((tendsto_const_nhds (x := k⁻¹)).mul hy).mul (tendsto_const_nhds (x := k'))
    rw [mul_one] at h1
    exact (h𝔞.isClosed_minimalParabolic hG hH₀).mem_of_tendsto h1 (Eventually.of_forall hyP)
  rw [← h𝔞.unitarySubgroup_inf_minimalParabolic hH₀]
  exact mem_inf.2 ⟨mul_mem (inv_mem (mem_orthogonalNormalizer.1 hk).2.1)
    (mem_orthogonalNormalizer.1 hk').2.1, hlim⟩

/-- **Disjointness in the Bruhat decomposition**: if `P * k * P` and `P * k' * P` meet, with
`k, k' ∈ N_K(𝔞)`, then `k⁻¹ * k'` lies in `M`, that is, it commutes with `𝔞`. Here `H₀` can be any
element of `𝔞`, regular or not. -/
theorem inv_mul_mem_orthogonalCentralizer_of_not_disjoint (hG : IsClosed (G : Set (GL m ℝ)))
    (hH₀ : H₀ ∈ 𝔞) {k k' : GL m ℝ} (hk : k ∈ G.orthogonalNormalizer 𝔞)
    (hk' : k' ∈ G.orthogonalNormalizer 𝔞)
    (h : ¬Disjoint
      (DoubleCoset.doubleCoset k (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀))
      (DoubleCoset.doubleCoset k' (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀))) :
    k⁻¹ * k' ∈ G.orthogonalCentralizer 𝔞 := by
  obtain ⟨g, hg, hg'⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨u, hu, p, hp, rfl⟩ := (h𝔞.mem_doubleCoset_minimalParabolic_iff hH₀ hk).1 hg
  obtain ⟨u', hu', p', hp', he⟩ := (h𝔞.mem_doubleCoset_minimalParabolic_iff hH₀ hk').1 hg'
  exact h𝔞.inv_mul_mem_orthogonalCentralizer_of_mul_mul_eq hG hH₀ hk hk' hu hu' hp hp' he.symm

/-- The double cosets `P * k * P` and `P * k' * P` of `k, k' ∈ N_K(𝔞)` are equal exactly when `k`
and `k'` have the same class in `N_K(𝔞) / M`. -/
theorem doubleCoset_minimalParabolic_eq_iff (hG : IsClosed (G : Set (GL m ℝ)))
    (hH₀ : H₀ ∈ 𝔞) {k k' : GL m ℝ} (hk : k ∈ G.orthogonalNormalizer 𝔞)
    (hk' : k' ∈ G.orthogonalNormalizer 𝔞) :
    DoubleCoset.doubleCoset k (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀) =
        DoubleCoset.doubleCoset k' (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀) ↔
      k⁻¹ * k' ∈ G.orthogonalCentralizer 𝔞 := by
  refine ⟨fun h ↦ h𝔞.inv_mul_mem_orthogonalCentralizer_of_not_disjoint hG hH₀ hk hk' ?_,
    fun h ↦ ?_⟩
  · exact Set.not_disjoint_iff.2 ⟨k, DoubleCoset.mem_doubleCoset_self _ _ k,
      h ▸ DoubleCoset.mem_doubleCoset_self _ _ k⟩
  · refine (DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.2
      ⟨1, one_mem _, _, orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ h, ?_⟩)).symm
    rw [one_mul, mul_inv_cancel_left]

/-! ### Coordinates on a double coset -/

/-- **The coordinates of a Bruhat cell**: for `k ∈ N_K(𝔞)`, every element of `P * k * P` is
`u * k * p` for unique `u ∈ N` with `k⁻¹ * u * k ∈ N⁻` and `p ∈ P`. -/
theorem existsUnique_dynamicUnipotent_mul_mul_minimalParabolic
    (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) {k : GL m ℝ} (hk : k ∈ G.orthogonalNormalizer 𝔞) {g : GL m ℝ}
    (hg : g ∈ DoubleCoset.doubleCoset k (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀)) :
    ∃! q : GL m ℝ × GL m ℝ, (q.1 ∈ G.dynamicUnipotent H₀ ∧
      k⁻¹ * q.1 * k ∈ G.dynamicUnipotent (-H₀)) ∧ q.2 ∈ G.minimalParabolic 𝔞 H₀ ∧
        q.1 * k * q.2 = g := by
  obtain ⟨u, hu, p, hp, rfl⟩ := (h𝔞.mem_doubleCoset_minimalParabolic_iff hH₀.mem hk).1 hg
  have hgG : u * k * p ∈ G := mul_mem (mul_mem (dynamicUnipotent_le _ _ hu)
    (mem_orthogonalNormalizer.1 hk).1) (h𝔞.minimalParabolic_le hH₀.mem hp)
  obtain ⟨k', hk', u', hu', p', hp', hv, he⟩ :=
    h𝔞.exists_dynamicUnipotent_mul_mul_eq hG hstar hexp hH₀ hgG
  -- `k' = k * a` with `a ∈ M`, so `u' * k' * p' = u' * k * (a * p')`.
  have ha := h𝔞.inv_mul_mem_orthogonalCentralizer_of_mul_mul_eq hG hH₀.mem hk hk' hu hu' hp hp'
    he.symm
  have hv' : k⁻¹ * u' * k ∈ G.dynamicUnipotent (-H₀) := by
    have h := h𝔞.conj_mem_dynamicUnipotent (neg_mem hH₀.mem) ha (zero_mem _) hv
    rw [TauCeti.expUnit_zero, mul_one] at h
    convert h using 1
    group
  refine ⟨(u', k⁻¹ * k' * p'), ⟨⟨hu', hv'⟩,
    mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ ha) hp', ?_⟩, ?_⟩
  · rw [← he]
    group
  · rintro ⟨u₁, p₁⟩ ⟨⟨-, hv₁⟩, hp₁, he₁⟩
    obtain ⟨h1, h2⟩ := h𝔞.eq_and_eq_of_mul_eq hH₀.mem hv₁ hv' hp₁
      (mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ ha) hp') (by
        rw [← mul_left_cancel_iff (a := k)]
        calc k * (k⁻¹ * u₁ * k * p₁) = u₁ * k * p₁ := by group
          _ = u' * k' * p' := he₁.trans he.symm
          _ = _ := by group)
    exact Prod.ext (mul_left_cancel (mul_right_cancel h1)) h2

/-! ### The dynamic parabolic subgroup of a regular element -/

/-- **The dynamic parabolic subgroup of `H₀`** is the union of the double cosets `P * k * P` over
the `k ∈ N_K(𝔞)` commuting with `H₀`. For disconnected `G` these need not all lie in `M`. -/
theorem mem_dynamicParabolic_iff_exists_mem_doubleCoset (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) {g : GL m ℝ} :
    g ∈ G.dynamicParabolic H₀ ↔ ∃ k ∈ G.orthogonalNormalizer 𝔞, Commute (k : Matrix m m ℝ) H₀ ∧
      g ∈ DoubleCoset.doubleCoset k (G.minimalParabolic 𝔞 H₀) (G.minimalParabolic 𝔞 H₀) := by
  have hPQ := h𝔞.minimalParabolic_le_dynamicParabolic hH₀.mem
  constructor
  · intro hg
    obtain ⟨k, hk, hgk⟩ := h𝔞.exists_mem_doubleCoset_minimalParabolic hG hstar hexp hH₀
      (dynamicParabolic_le _ _ hg)
    refine ⟨k, hk, ?_, hgk⟩
    obtain ⟨p, hp, p', hp', rfl⟩ := DoubleCoset.mem_doubleCoset.1 hgk
    have hkQ : k ∈ G.dynamicParabolic H₀ :=
      (mul_mem_cancel_left (hPQ hp)).1 ((mul_mem_cancel_right (hPQ hp')).1 hg)
    -- `k` is its own inverse transpose, so it lies in the Levi subgroup.
    have hθ : inverseTranspose k = k := by
      ext1
      rw [coe_inverseTranspose, TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup
        (mem_orthogonalNormalizer.1 hk).2.1, transpose_transpose]
    have hkL : k ∈ (⊤ : Subgroup (GL m ℝ)).dynamicLevi H₀ := by
      rw [← dynamicParabolic_inf_map_inverseTranspose (fun _ _ ↦ mem_top _)
        (h𝔞.isSymm H₀ hH₀.mem)]
      have h := dynamicParabolic_mono le_top H₀ hkQ
      exact mem_inf.2 ⟨h, mem_map.2 ⟨k, h, hθ⟩⟩
    exact (mem_dynamicLevi.1 hkL).2
  · rintro ⟨k, hk, hkH, hg⟩
    obtain ⟨p, hp, p', hp', rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
    exact mul_mem (mul_mem (hPQ hp) (dynamicLevi_le_dynamicParabolic G H₀
      (mem_dynamicLevi.2 ⟨(mem_orthogonalNormalizer.1 hk).1, hkH⟩))) (hPQ hp')

end IsMaximalAbelianSymmetric

end Subgroup
