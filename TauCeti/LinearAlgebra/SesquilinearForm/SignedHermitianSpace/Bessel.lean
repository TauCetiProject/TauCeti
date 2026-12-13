/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair

/-!
# The Bessel subgroup and the Bessel character of a framed relevant pair

Let `f` be a frame of a relevant pair `i : W → V` of hermitian spaces of codimension `2 r + 1`
over a commutative ring `K` with involution `σ`: a hyperbolic frame `x₁, …, x_r`, `y₁, …, y_r`
and a vector `e` with unit norm spanning, with `i W`, the space `V`. Write `h` for the form of `V`
(semilinear in the first variable) and `X_j = ⟨x₁, …, x_j⟩` for the isotropic flag
`0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ X_r`. Following Gan, Gross and Prasad, the frame determines

* the unipotent radical `N` of the stabilizer of the flag in `U(V)`: the isometries `n` with
  `n xⱼ - xⱼ ∈ X_{j-1}` for every `j`, and `n v - v ∈ X_r` for every `v` orthogonal to `X_r`;
* the additive coordinate
  `b(n) = h(y₁, n x₂) + ⋯ + h(y_{r-1}, n x_r) + h(y_r, n e)` of `N`;
* the embedding `U(W) → U(V)` extending an isometry of `W` by the identity of `(i W)ᗮ`;
* the **Bessel subgroup** `H = N ⋊ U(W)`, embedded in `U(V) × U(W)` by `(n, g) ↦ (n g, g)`;
* the **Bessel character** `ν(n, g) = ψ(b(n))` of `H`, for an additive character `ψ`.

Gan, Gross and Prasad write their forms linearly in the first variable; the term
`h_{GGP}(n x_{j+1}, y_j)` of their coordinate is `h(y_j, n x_{j+1})` here, by the slot exchange
`h_{GGP}(u, v) = h(v, u)` (`TauCeti.SignedHermitianSpace.flipEquiv`).

The constructions work over any commutative ring with involution, so they apply to rational,
local and adelic points alike. The Bessel model of a pair of representations of `U(V)` and `U(W)`
is the space of functionals on their tensor product transforming under `H` by `ν`.

## Main definitions

* `TauCeti.SignedHermitianSpace.RelevantFrame.flag`: the isotropic flag `X_j = ⟨x₁, …, x_j⟩`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.flagStabilizer`: the flag parabolic `P ≤ U(V)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselUnipotent`: the subgroup `N` of `P`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.characterVector`: the vectors `x₂, …, x_r, e`
  paired with `y₁, …, y_r` in the coordinate.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselCoordinate`: the homomorphism `b` from `N`
  to the additive group of `K`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.unitaryEmbedding`: the embedding `U(W) → U(V)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselAction`: the conjugation action of `U(W)` on
  `N`, defining the Bessel subgroup `N ⋊ U(W)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselEmbedding`: the embedding
  `N ⋊ U(W) → U(V) × U(W)`, `(n, g) ↦ (n g, g)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselSubgroupCoordinate`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter`: the coordinate `(n, g) ↦ b(n)`
  of `N ⋊ U(W)` and the Bessel character `ν = ψ ∘ b`.

## Main statements

* `TauCeti.SignedHermitianSpace.RelevantFrame.besselUnipotent_le_flagStabilizer`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.flagStabilizer_le_normalizer`: `N` is a subgroup of
  the flag parabolic, normalized by it.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselCoordinate_mul_mul_inv`: conjugation by an
  isometry fixing every `xⱼ`, every `yⱼ` and `e`, for instance by an element of `U(W)`, preserves
  the coordinate `b`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.unitaryEmbedding_injective`: the embedding of
  `U(W)` is injective; it extends `g` along `i`
  (`TauCeti.SignedHermitianSpace.RelevantFrame.unitaryEmbedding_apply_apply`) and fixes `(i W)ᗮ`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselEmbedding_injective`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.mem_range_besselEmbedding_iff`: the embedding of the
  Bessel subgroup is injective, with image the pairs `(u, g)` with `u g⁻¹ ∈ N`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_inl`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_inr`: `ν` is `ψ ∘ b` on `N` and
  trivial on `U(W)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselUnipotent_eq_bot`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.range_besselEmbedding_eq_range_prod`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_eq_one`: in codimension one
  (`r = 0`), `N` is trivial, the Bessel subgroup is the diagonal copy of `U(W)`, and `ν` is
  trivial.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §12.
-/

public section

open Module

namespace TauCeti

namespace SignedHermitianSpace

namespace RelevantFrame

variable {K W V : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ} (f : RelevantFrame HW HV i r)

/-! ### The isotropic flag -/

/-- The isotropic flag of a frame: `f.flag j` is the span `⟨x₁, …, x_j⟩` of the first `j`
hyperbolic vectors (of the `f.x k` with `k < j`, counting from `0`). It is `⊥` for `j = 0` and
`⟨x₁, …, x_r⟩` for `j ≥ r`. -/
def flag (j : ℕ) : Submodule K V :=
  Submodule.span K (f.x '' {k | (k : ℕ) < j})

/-- The `j`-th subspace of the flag lies in a submodule `p` exactly when every `xₖ` with `k < j`
does. -/
theorem flag_le_iff {j : ℕ} {p : Submodule K V} :
    f.flag j ≤ p ↔ ∀ k : Fin r, (k : ℕ) < j → f.x k ∈ p := by
  simp [flag, Submodule.span_le, Set.subset_def]

/-- The vector `xₖ` (counting from `0`) lies in `⟨x₁, …, x_j⟩` for `k < j`. -/
theorem x_mem_flag {j : ℕ} {k : Fin r} (hk : (k : ℕ) < j) : f.x k ∈ f.flag j :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- The flag starts at `0`. -/
@[simp]
theorem flag_zero : f.flag 0 = ⊥ := by
  simp [flag]

/-- The flag is increasing. -/
theorem flag_mono : Monotone f.flag :=
  fun _ _ h ↦ f.flag_le_iff.2 fun _ hk ↦ f.x_mem_flag (hk.trans_le h)

/-- The dual vector `yⱼ` (counting from `0`) is orthogonal to `⟨x₁, …, x_j⟩`. -/
theorem form_y_eq_zero_of_mem_flag {j : Fin r} {z : V} (hz : z ∈ f.flag j) :
    HV.form (f.y j) z = 0 := by
  have hle : f.flag j ≤ LinearMap.ker (HV.form (f.y j)) :=
    f.flag_le_iff.2 fun k hk ↦ by
      simp [f.isHyperbolicFrame.form_right_left, (Fin.ne_of_lt (Fin.lt_def.2 hk)).symm]
  exact hle hz

/-- A vector orthogonal to every `xₖ` is orthogonal to the whole flag. -/
theorem form_eq_zero_of_mem_flag {v : V} (hv : ∀ k, HV.form (f.x k) v = 0) {j : ℕ} {z : V}
    (hz : z ∈ f.flag j) : HV.form z v = 0 := by
  have hle : f.flag j ≤ LinearMap.ker (HV.form.flip v) :=
    f.flag_le_iff.2 fun k _ ↦ by simpa using hv k
  simpa using hle hz

/-! ### Linear maps unipotent along the flag -/

/-- If a linear map moves each `xₖ` with `k < j` only within `⟨x₁, …, x_{k-1}⟩`, it maps the
`j`-th subspace of the flag into itself. -/
private theorem apply_mem_flag {g : V →ₗ[K] V} {j : ℕ}
    (hg : ∀ k : Fin r, (k : ℕ) < j → g (f.x k) - f.x k ∈ f.flag k) {z : V} (hz : z ∈ f.flag j) :
    g z ∈ f.flag j := by
  have hle : f.flag j ≤ (f.flag j).comap g := by
    refine f.flag_le_iff.2 fun k hk ↦ ?_
    rw [Submodule.mem_comap, ← sub_add_cancel (g (f.x k)) (f.x k)]
    exact add_mem (f.flag_mono hk.le (hg k hk)) (f.x_mem_flag hk)
  exact hle hz

/-- If a linear map moves each `xₖ` with `k ≤ j` only within `⟨x₁, …, x_{k-1}⟩`, it moves every
vector of the `(j + 1)`-st subspace of the flag only within the `j`-th one. -/
private theorem apply_sub_mem_flag {g : V →ₗ[K] V} {j : ℕ}
    (hg : ∀ k : Fin r, (k : ℕ) ≤ j → g (f.x k) - f.x k ∈ f.flag k) {z : V}
    (hz : z ∈ f.flag (j + 1)) : g z - z ∈ f.flag j := by
  have hle : f.flag (j + 1) ≤ (f.flag j).comap (g - LinearMap.id) :=
    f.flag_le_iff.2 fun k hk ↦ f.flag_mono (Nat.lt_succ_iff.1 hk) (hg k (Nat.lt_succ_iff.1 hk))
  simpa using hle hz

/-- The inverse of a linear automorphism moving each `xₖ` only within `⟨x₁, …, x_{k-1}⟩` has the
same property. -/
private theorem symm_apply_x_sub_mem_flag {g : V ≃ₗ[K] V}
    (hg : ∀ k : Fin r, g (f.x k) - f.x k ∈ f.flag k) (k : Fin r) :
    g.symm (f.x k) - f.x k ∈ f.flag k := by
  -- Induct on a strict upper bound for `k`: `g⁻¹ xₖ - xₖ = -g⁻¹ (g xₖ - xₖ)`, and `g⁻¹`
  -- preserves `⟨x₁, …, x_{k-1}⟩` by the inductive hypothesis.
  suffices h : ∀ j : ℕ, ∀ k : Fin r, (k : ℕ) < j → g.symm (f.x k) - f.x k ∈ f.flag k from
    h _ k (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => exact fun k hk ↦ absurd hk (Nat.not_lt_zero _)
  | succ j ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih k hk
    · have hmem : g.symm (g (f.x k) - f.x k) ∈ f.flag k :=
        f.apply_mem_flag (g := g.symm.toLinearMap) ih (hg k)
      have heq : g.symm (f.x k) - f.x k = -g.symm (g (f.x k) - f.x k) := by simp
      rw [heq]
      exact neg_mem hmem

/-! ### The Bessel unipotent subgroup -/

/-- The **Bessel unipotent subgroup** `N` of a frame: the isometries `n` of `V` with
`n xₖ - xₖ ∈ ⟨x₁, …, x_{k-1}⟩` for every `k` (that is, `n (f.x k) - f.x k ∈ f.flag k`), and
`n v - v ∈ ⟨x₁, …, x_r⟩` for every `v` orthogonal to all of the `xₖ`. These isometries act
trivially on the successive quotients of the flag `0 ⊂ ⟨x₁⟩ ⊂ ⋯ ⊂ ⟨x₁, …, x_r⟩ = X` and on
`Xᗮ / X`: they form the unipotent radical of the stabilizer of the flag. -/
def besselUnipotent : Subgroup HV.form.isometryGroup where
  carrier := {n | (∀ k : Fin r, (n : V ≃ₗ[K] V) (f.x k) - f.x k ∈ f.flag k) ∧
    ∀ v, (∀ k, HV.form (f.x k) v = 0) → (n : V ≃ₗ[K] V) v - v ∈ f.flag r}
  one_mem' := ⟨fun k ↦ by simp, fun v _ ↦ by simp⟩
  mul_mem' := by
    rintro n m ⟨hnx, hnv⟩ ⟨hmx, hmv⟩
    -- `(n * m) z - z = n (m z - z) + (n z - z)`, and `n` preserves each subspace of the flag.
    have key (z : V) : ((n * m : HV.form.isometryGroup) : V ≃ₗ[K] V) z - z =
        (n : V ≃ₗ[K] V) ((m : V ≃ₗ[K] V) z - z) + ((n : V ≃ₗ[K] V) z - z) := by
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
      abel
    refine ⟨fun k ↦ ?_, fun v hv ↦ ?_⟩
    · rw [key]
      exact add_mem (f.apply_mem_flag (g := (n : V ≃ₗ[K] V).toLinearMap)
        (fun l _ ↦ hnx l) (hmx k)) (hnx k)
    · rw [key]
      exact add_mem (f.apply_mem_flag (g := (n : V ≃ₗ[K] V).toLinearMap)
        (fun l _ ↦ hnx l) (hmv v hv)) (hnv v hv)
  inv_mem' := by
    rintro n ⟨hnx, hnv⟩
    have hsymm := f.symm_apply_x_sub_mem_flag hnx
    refine ⟨fun k ↦ by simpa using hsymm k, fun v hv ↦ ?_⟩
    -- `n⁻¹ v - v = -n⁻¹ (n v - v)`, and `n⁻¹` preserves `⟨x₁, …, x_r⟩`.
    have hmem : (n : V ≃ₗ[K] V).symm ((n : V ≃ₗ[K] V) v - v) ∈ f.flag r :=
      f.apply_mem_flag (g := (n : V ≃ₗ[K] V).symm.toLinearMap) (fun l _ ↦ hsymm l) (hnv v hv)
    have heq : ((n⁻¹ : HV.form.isometryGroup) : V ≃ₗ[K] V) v - v =
        -(n : V ≃ₗ[K] V).symm ((n : V ≃ₗ[K] V) v - v) := by
      simp
    rw [heq]
    exact neg_mem hmem

/-- Membership in `N`, restated. -/
theorem mem_besselUnipotent_iff {n : HV.form.isometryGroup} :
    n ∈ f.besselUnipotent ↔ (∀ k : Fin r, (n : V ≃ₗ[K] V) (f.x k) - f.x k ∈ f.flag k) ∧
      ∀ v, (∀ k, HV.form (f.x k) v = 0) → (n : V ≃ₗ[K] V) v - v ∈ f.flag r :=
  Iff.rfl

/-- An element of `N` moves every vector of the `(j + 1)`-st subspace of the flag only within the
`j`-th one. -/
theorem apply_sub_mem_flag_of_mem_besselUnipotent {n : HV.form.isometryGroup}
    (hn : n ∈ f.besselUnipotent) {j : ℕ} {z : V} (hz : z ∈ f.flag (j + 1)) :
    (n : V ≃ₗ[K] V) z - z ∈ f.flag j :=
  f.apply_sub_mem_flag (g := (n : V ≃ₗ[K] V).toLinearMap) (fun k _ ↦ hn.1 k) hz

/-- The group `N` stabilizes every subspace of the flag. -/
theorem map_flag_of_mem_besselUnipotent {n : HV.form.isometryGroup}
    (hn : n ∈ f.besselUnipotent) (j : ℕ) :
    (f.flag j).map ((n : V ≃ₗ[K] V) : V →ₗ[K] V) = f.flag j := by
  have hinv := ((f.mem_besselUnipotent_iff).1 (f.besselUnipotent.inv_mem hn)).1
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z hz ↦
    f.apply_mem_flag (g := (n : V ≃ₗ[K] V).toLinearMap) (fun k _ ↦ hn.1 k) hz) fun z hz ↦ ?_
  refine ⟨((n⁻¹ : HV.form.isometryGroup) : V ≃ₗ[K] V) z,
    f.apply_mem_flag (g := ((n⁻¹ : HV.form.isometryGroup) : V ≃ₗ[K] V).toLinearMap)
      (fun k _ ↦ hinv k) hz, ?_⟩
  simp

/-- In codimension one (`r = 0`) the group `N` is trivial. -/
theorem besselUnipotent_eq_bot (f : RelevantFrame HW HV i 0) : f.besselUnipotent = ⊥ := by
  refine eq_bot_iff.2 fun n hn ↦ ?_
  have h := hn.2
  simp only [IsEmpty.forall_iff, forall_const, flag_zero, Submodule.mem_bot, sub_eq_zero] at h
  exact Subgroup.mem_bot.2 (Subtype.ext (LinearEquiv.ext h))

/-! ### The flag parabolic -/

/-- The **flag parabolic** of a frame: the isometries of `V` stabilizing every subspace
`⟨x₁, …, x_j⟩` of the isotropic flag. -/
def flagStabilizer : Subgroup HV.form.isometryGroup where
  carrier := {g | ∀ j, (f.flag j).map ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = f.flag j}
  one_mem' j := by simp
  mul_mem' {g g'} hg hg' j := by
    rw [Subgroup.coe_mul, LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp,
      hg' j, hg j]
  inv_mem' {g} hg j := by
    have h : (((g : V ≃ₗ[K] V)⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V) = (g : V ≃ₗ[K] V).symm :=
      LinearMap.ext fun _ ↦ by simp
    rw [Subgroup.coe_inv, h, Submodule.map_symm_eq_iff, hg j]

/-- Membership in the flag parabolic, restated. -/
theorem mem_flagStabilizer_iff {g : HV.form.isometryGroup} :
    g ∈ f.flagStabilizer ↔ ∀ j, (f.flag j).map ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = f.flag j :=
  Iff.rfl

/-- An isometry fixing every `xₖ` lies in the flag parabolic. -/
theorem mem_flagStabilizer_of_apply_x {g : HV.form.isometryGroup}
    (hg : ∀ k, (g : V ≃ₗ[K] V) (f.x k) = f.x k) : g ∈ f.flagStabilizer := fun j ↦ by
  rw [flag, Submodule.map_span, ← Set.image_comp]
  congr 2
  exact funext hg

/-- The group `N` lies in the flag parabolic. -/
theorem besselUnipotent_le_flagStabilizer : f.besselUnipotent ≤ f.flagStabilizer :=
  fun _ hn ↦ f.map_flag_of_mem_besselUnipotent hn

/-- Every element of the flag parabolic normalizes the group `N`. -/
theorem mul_mul_inv_mem_besselUnipotent {g n : HV.form.isometryGroup}
    (hg : g ∈ f.flagStabilizer) (hn : n ∈ f.besselUnipotent) :
    g * n * g⁻¹ ∈ f.besselUnipotent := by
  have hg := f.mem_flagStabilizer_iff.1 hg
  set G : V ≃ₗ[K] V := ↑g
  -- `g` and `g⁻¹` both preserve each subspace of the flag.
  have hG {j z} (hz : z ∈ f.flag j) : G z ∈ f.flag j := by
    rw [← hg j]
    exact Submodule.mem_map_of_mem hz
  have hGsymm {j z} (hz : z ∈ f.flag j) : G.symm z ∈ f.flag j := by
    rw [← hg j] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    simpa using hy
  have key (z : V) : ((g * n * g⁻¹ : HV.form.isometryGroup) : V ≃ₗ[K] V) z - z =
      G ((n : V ≃ₗ[K] V) (G.symm z) - G.symm z) := by
    simp [G, mul_apply_eq_comp, map_sub]
  refine ⟨fun k ↦ ?_, fun v hv ↦ ?_⟩
  · rw [key]
    exact hG (f.apply_sub_mem_flag_of_mem_besselUnipotent hn
      (hGsymm (f.x_mem_flag (Nat.lt_succ_self k))))
  · rw [key]
    refine hG (hn.2 _ fun k ↦ ?_)
    -- `g⁻¹ v` is orthogonal to `xₖ`, since `g xₖ` lies in `X` and `v` is orthogonal to `X`.
    rw [← HV.form.isometryGroup_map_app g, LinearEquiv.apply_symm_apply]
    exact f.form_eq_zero_of_mem_flag hv (hG (f.x_mem_flag (j := r) k.isLt))

/-- The flag parabolic normalizes the group `N`. -/
theorem flagStabilizer_le_normalizer :
    f.flagStabilizer ≤ Subgroup.normalizer (f.besselUnipotent : Set HV.form.isometryGroup) :=
  fun g hg ↦ Subgroup.mem_normalizer_iff.2 fun n ↦
    ⟨f.mul_mul_inv_mem_besselUnipotent hg, fun h ↦ by
      simpa [mul_assoc] using f.mul_mul_inv_mem_besselUnipotent (inv_mem hg) h⟩

/-! ### The Bessel coordinate -/

/-- The vectors paired with the dual vectors in the Bessel coordinate: `characterVector k` is the
next hyperbolic vector `f.x (k + 1)` when `k + 1 < r`, and the line vector `f.e` for the last
index. In the usual numbering these are `x₂, …, x_r, e`. -/
def characterVector (k : Fin r) : V :=
  if h : (k : ℕ) + 1 < r then f.x ⟨k + 1, h⟩ else f.e

/-- Away from the last index, `characterVector k` is the next hyperbolic vector. -/
theorem characterVector_of_lt {k : Fin r} (h : (k : ℕ) + 1 < r) :
    f.characterVector k = f.x ⟨k + 1, h⟩ := by
  simp [characterVector, h]

/-- At the last index, `characterVector k` is the line vector `e`. -/
theorem characterVector_of_add_one_eq {k : Fin r} (h : (k : ℕ) + 1 = r) :
    f.characterVector k = f.e := by
  simp [characterVector, h]

/-- `characterVector k` is orthogonal to the dual vector `y k` it is paired with. -/
@[simp]
theorem form_y_characterVector (k : Fin r) : HV.form (f.y k) (f.characterVector k) = 0 := by
  unfold characterVector
  split_ifs with h
  · simp [f.isHyperbolicFrame.form_right_left, Fin.ext_iff]
  · exact f.form_y_e k

/-- An element of `N` moves `characterVector k` only within the `(k + 1)`-st subspace of the
flag. -/
theorem apply_characterVector_sub_mem_flag {n : HV.form.isometryGroup}
    (hn : n ∈ f.besselUnipotent) (k : Fin r) :
    (n : V ≃ₗ[K] V) (f.characterVector k) - f.characterVector k ∈ f.flag (k + 1) := by
  by_cases h : (k : ℕ) + 1 < r
  · rw [f.characterVector_of_lt h]
    exact hn.1 ⟨k + 1, h⟩
  · have h' : (k : ℕ) + 1 = r := by omega
    rw [f.characterVector_of_add_one_eq h', h']
    exact hn.2 _ f.form_x_e

/-- Each term of the Bessel coordinate is additive on `N`. -/
private theorem form_y_mul_apply_characterVector {n m : HV.form.isometryGroup}
    (hn : n ∈ f.besselUnipotent) (hm : m ∈ f.besselUnipotent) (k : Fin r) :
    HV.form (f.y k)
        (((n * m : HV.form.isometryGroup) : V ≃ₗ[K] V) (f.characterVector k)) =
      HV.form (f.y k) ((n : V ≃ₗ[K] V) (f.characterVector k)) +
        HV.form (f.y k) ((m : V ≃ₗ[K] V) (f.characterVector k)) := by
  -- With `z = m v - v ∈ ⟨x₁, …, x_{k+1}⟩`, `n z - z` lies in `⟨x₁, …, x_k⟩`, which `yₖ` pairs
  -- trivially, so `h(yₖ, (n * m) v) = h(yₖ, n v) + h(yₖ, z)`.
  set v := f.characterVector k
  set z := (m : V ≃ₗ[K] V) v - v
  have hz : (n : V ≃ₗ[K] V) z - z ∈ f.flag k :=
    f.apply_sub_mem_flag_of_mem_besselUnipotent hn (f.apply_characterVector_sub_mem_flag hm k)
  have heq : ((n * m : HV.form.isometryGroup) : V ≃ₗ[K] V) v =
      (n : V ≃ₗ[K] V) v + ((n : V ≃ₗ[K] V) z - z) + ((m : V ≃ₗ[K] V) v - v) := by
    simp only [z, Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
    abel
  rw [heq, map_add, map_add, f.form_y_eq_zero_of_mem_flag hz, map_sub, form_y_characterVector]
  simp

/-- The **Bessel coordinate** of a frame: the homomorphism
`n ↦ ∑ₖ h(yₖ, n (characterVector k))` from `N` to the additive group of `K`, that is,
`b(n) = h(y₁, n x₂) + ⋯ + h(y_{r-1}, n x_r) + h(y_r, n e)`. -/
def besselCoordinate : f.besselUnipotent →* Multiplicative K where
  toFun n := Multiplicative.ofAdd
    (∑ k, HV.form (f.y k) (((n : HV.form.isometryGroup) : V ≃ₗ[K] V) (f.characterVector k)))
  map_one' := by simp
  map_mul' n m := by
    rw [← ofAdd_add, ← Finset.sum_add_distrib]
    exact congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun k _ ↦
      f.form_y_mul_apply_characterVector n.prop m.prop k)

/-- The Bessel coordinate of `n` is `∑ₖ h(yₖ, n (characterVector k))`. -/
@[simp]
theorem toAdd_besselCoordinate (n : f.besselUnipotent) :
    (f.besselCoordinate n).toAdd =
      ∑ k, HV.form (f.y k) (((n : HV.form.isometryGroup) : V ≃ₗ[K] V) (f.characterVector k)) :=
  (rfl)

/-- Conjugation by an isometry fixing every `xₖ`, every `yₖ` and `e` preserves the Bessel
coordinate. Such an isometry normalizes `N` (`mul_mul_inv_mem_besselUnipotent`,
`mem_flagStabilizer_of_apply_x`). -/
theorem besselCoordinate_mul_mul_inv {g n : HV.form.isometryGroup}
    (hx : ∀ k, (g : V ≃ₗ[K] V) (f.x k) = f.x k) (hy : ∀ k, (g : V ≃ₗ[K] V) (f.y k) = f.y k)
    (he : (g : V ≃ₗ[K] V) f.e = f.e) (hn : n ∈ f.besselUnipotent)
    (hgn : g * n * g⁻¹ ∈ f.besselUnipotent) :
    f.besselCoordinate ⟨g * n * g⁻¹, hgn⟩ = f.besselCoordinate ⟨n, hn⟩ := by
  set G : V ≃ₗ[K] V := ↑g
  have hv (k : Fin r) : G.symm (f.characterVector k) = f.characterVector k := by
    rw [LinearEquiv.symm_apply_eq]
    unfold characterVector
    split_ifs
    exacts [(hx _).symm, he.symm]
  refine congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, LinearEquiv.coe_inv]
  rw [hv, ← hy k, HV.form.isometryGroup_map_app g, hy k]

/-! ### The embedding of `U(W)` -/

variable [RingHomInvPair σ σ]

/-- The **embedding of `U(W)` into `U(V)`** attached to a frame: an isometry `g` of `W` acts on
`V = i W ⊕ (i W)ᗮ` by `g` on `i W` and by the identity on `(i W)ᗮ`. It is the transport of
`g × id` along the model `W ⊥ (H^r ⊥ ⟨h e e⟩) ≅ V` of the frame
(`TauCeti.SignedHermitianSpace.RelevantFrame.isometryEquiv`). -/
noncomputable def unitaryEmbedding : HW.form.isometryGroup →* HV.form.isometryGroup where
  toFun g :=
    let φ := f.isometryEquiv.symm.trans (((IsometryEquiv.ofMemIsometryGroup g.prop).prod
      (IsometryEquiv.refl _)).trans f.isometryEquiv)
    ⟨φ.toLinearEquiv, φ.toLinearEquiv_mem_isometryGroup⟩
  map_one' := by
    ext v
    simp [-isometryEquiv_apply]
  map_mul' g g' := by
    ext v
    simp [-isometryEquiv_apply, mul_apply_eq_comp]

/-- The embedding of `U(W)` acts on the model `W ⊥ (H^r ⊥ ⟨h e e⟩)` of the frame by `g` on the
first factor and by the identity on the second. -/
theorem unitaryEmbedding_isometryEquiv (g : HW.form.isometryGroup)
    (p : W × (((Fin r → K) × (Fin r → K)) × (Fin 1 → K))) :
    (f.unitaryEmbedding g : V ≃ₗ[K] V) (f.isometryEquiv p) =
      f.isometryEquiv ((g : W ≃ₗ[K] W) p.1, p.2) := by
  simp [unitaryEmbedding, -isometryEquiv_apply]

/-- The embedding of `U(W)` extends `g` along `i`. -/
@[simp]
theorem unitaryEmbedding_apply_apply (g : HW.form.isometryGroup) (w : W) :
    (f.unitaryEmbedding g : V ≃ₗ[K] V) (i w) = i ((g : W ≃ₗ[K] W) w) := by
  simpa using f.unitaryEmbedding_isometryEquiv g (w, 0)

/-- The embedding of `U(W)` fixes every vector orthogonal to `i W`. -/
theorem unitaryEmbedding_apply_of_forall_form_eq_zero (g : HW.form.isometryGroup) {v : V}
    (hv : ∀ w, HV.form (i w) v = 0) : (f.unitaryEmbedding g : V ≃ₗ[K] V) v = v := by
  have hv' : v ∈ LinearMap.range (relevantComplementMap K f.x f.y f.e) := by
    rw [f.range_relevantComplementMap]
    exact Submodule.mem_orthogonalBilin.2 fun _ ⟨w, hw⟩ ↦ hw ▸ hv w
  obtain ⟨p, rfl⟩ := hv'
  simpa using f.unitaryEmbedding_isometryEquiv g (0, p)

/-- The embedding of `U(W)` fixes the hyperbolic vectors `xₖ`. -/
@[simp]
theorem unitaryEmbedding_apply_x (g : HW.form.isometryGroup) (k : Fin r) :
    (f.unitaryEmbedding g : V ≃ₗ[K] V) (f.x k) = f.x k :=
  f.unitaryEmbedding_apply_of_forall_form_eq_zero g fun w ↦ f.form_apply_x w k

/-- The embedding of `U(W)` fixes the dual hyperbolic vectors `yₖ`. -/
@[simp]
theorem unitaryEmbedding_apply_y (g : HW.form.isometryGroup) (k : Fin r) :
    (f.unitaryEmbedding g : V ≃ₗ[K] V) (f.y k) = f.y k :=
  f.unitaryEmbedding_apply_of_forall_form_eq_zero g fun w ↦ f.form_apply_y w k

/-- The embedding of `U(W)` fixes the line vector `e`. -/
@[simp]
theorem unitaryEmbedding_apply_e (g : HW.form.isometryGroup) :
    (f.unitaryEmbedding g : V ≃ₗ[K] V) f.e = f.e :=
  f.unitaryEmbedding_apply_of_forall_form_eq_zero g f.form_apply_e

/-- The embedding of `U(W)` is injective. -/
theorem unitaryEmbedding_injective : Function.Injective f.unitaryEmbedding := by
  refine (injective_iff_map_eq_one _).2 fun g hg ↦ Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  have h := f.unitaryEmbedding_apply_apply g w
  rw [hg] at h
  exact (injective_of_form_apply_eq f.map_app h).symm

/-- The embedding of `U(W)` lands in the flag parabolic. -/
theorem unitaryEmbedding_mem_flagStabilizer (g : HW.form.isometryGroup) :
    f.unitaryEmbedding g ∈ f.flagStabilizer :=
  f.mem_flagStabilizer_of_apply_x (f.unitaryEmbedding_apply_x g)

/-- Conjugation by the embedding of `U(W)` preserves the Bessel coordinate. -/
theorem besselCoordinate_unitaryEmbedding_mul_mul_inv (g : HW.form.isometryGroup)
    {n : HV.form.isometryGroup} (hn : n ∈ f.besselUnipotent) :
    f.besselCoordinate ⟨f.unitaryEmbedding g * n * (f.unitaryEmbedding g)⁻¹,
      f.mul_mul_inv_mem_besselUnipotent (f.unitaryEmbedding_mem_flagStabilizer g) hn⟩ =
      f.besselCoordinate ⟨n, hn⟩ :=
  f.besselCoordinate_mul_mul_inv (f.unitaryEmbedding_apply_x g) (f.unitaryEmbedding_apply_y g)
    (f.unitaryEmbedding_apply_e g) hn _

/-! ### The Bessel subgroup `N ⋊ U(W)` -/

/-- The action of `U(W)` on `N` by conjugation through the embedding `U(W) → U(V)`:
`g • n = g n g⁻¹`. The Bessel subgroup is the semidirect product `N ⋊ U(W)` for this action. -/
noncomputable def besselAction : HW.form.isometryGroup →* MulAut f.besselUnipotent :=
  f.besselUnipotent.normalizerMonoidHom.comp
    (f.unitaryEmbedding.codRestrict _ fun g ↦
      f.flagStabilizer_le_normalizer (f.unitaryEmbedding_mem_flagStabilizer g))

/-- `U(W)` acts on `N` by conjugation through its embedding in `U(V)`. -/
@[simp]
theorem coe_besselAction_apply (g : HW.form.isometryGroup) (n : f.besselUnipotent) :
    (f.besselAction g n : HV.form.isometryGroup) =
      f.unitaryEmbedding g * n * (f.unitaryEmbedding g)⁻¹ := by
  simp [besselAction]

/-- The **embedding of the Bessel subgroup** `N ⋊ U(W) → U(V) × U(W)`, `(n, g) ↦ (n g, g)`, where
`g` acts on `V` through the embedding of `U(W)`. It is injective
(`TauCeti.SignedHermitianSpace.RelevantFrame.besselEmbedding_injective`), and its image consists
of the pairs `(u, g)` with `u g⁻¹ ∈ N`
(`TauCeti.SignedHermitianSpace.RelevantFrame.mem_range_besselEmbedding_iff`). -/
noncomputable def besselEmbedding :
    f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup →*
      HV.form.isometryGroup × HW.form.isometryGroup :=
  SemidirectProduct.lift ((f.besselUnipotent.subtype).prod 1)
    (f.unitaryEmbedding.prod (MonoidHom.id _)) fun g ↦ by
      ext n
      · simp [mul_assoc]
      · simp

/-- The embedding of the Bessel subgroup sends `(n, g)` to `(n g, g)`. -/
@[simp]
theorem besselEmbedding_apply (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    f.besselEmbedding p = ((p.left : HV.form.isometryGroup) * f.unitaryEmbedding p.right,
      p.right) := by
  simp [besselEmbedding, SemidirectProduct.lift]

/-- The embedding of the Bessel subgroup is injective. -/
theorem besselEmbedding_injective : Function.Injective f.besselEmbedding := by
  intro p q h
  simp only [besselEmbedding_apply, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₂, mul_left_inj] at h₁
  exact SemidirectProduct.ext (Subtype.ext h₁) h₂

/-- The image of the Bessel subgroup in `U(V) × U(W)` consists of the pairs `(u, g)` with
`u g⁻¹ ∈ N`. -/
theorem mem_range_besselEmbedding_iff {p : HV.form.isometryGroup × HW.form.isometryGroup} :
    p ∈ f.besselEmbedding.range ↔ p.1 * (f.unitaryEmbedding p.2)⁻¹ ∈ f.besselUnipotent := by
  refine ⟨?_, fun h ↦ ⟨⟨⟨_, h⟩, p.2⟩, by simp⟩⟩
  rintro ⟨q, rfl⟩
  simp

/-- In codimension one (`r = 0`) the Bessel subgroup is the diagonal copy `g ↦ (g, g)` of
`U(W)` in `U(V) × U(W)`. -/
theorem range_besselEmbedding_eq_range_prod (f : RelevantFrame HW HV i 0) :
    f.besselEmbedding.range = (f.unitaryEmbedding.prod (MonoidHom.id _)).range := by
  ext p
  rw [mem_range_besselEmbedding_iff, f.besselUnipotent_eq_bot, Subgroup.mem_bot,
    mul_inv_eq_one]
  refine ⟨fun h ↦ ⟨p.2, Prod.ext h.symm rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  simp

/-! ### The Bessel character -/

/-- The coordinate of the Bessel subgroup `N ⋊ U(W)`: the homomorphism `(n, g) ↦ b(n)` to the
additive group of `K`, extending the Bessel coordinate `b` of `N` trivially on `U(W)`. It is a
homomorphism because `b` is invariant under conjugation by `U(W)`. -/
noncomputable def besselSubgroupCoordinate :
    f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup →* Multiplicative K :=
  SemidirectProduct.lift f.besselCoordinate 1 fun g ↦ MonoidHom.ext fun n ↦ by
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MonoidHom.one_apply, map_one]
    rw [← f.besselCoordinate_unitaryEmbedding_mul_mul_inv g n.prop]
    exact congrArg f.besselCoordinate (Subtype.ext (f.coe_besselAction_apply g n))

/-- The coordinate of `(n, g)` is `b(n)`. -/
@[simp]
theorem besselSubgroupCoordinate_apply
    (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    f.besselSubgroupCoordinate p = f.besselCoordinate p.left := by
  simp [besselSubgroupCoordinate, SemidirectProduct.lift]

/-- The **Bessel character** `ν` of the Bessel subgroup `N ⋊ U(W)` attached to an additive
character `ψ` of `K`: `ν(n, g) = ψ(b(n))`, that is,
`ψ(h(y₁, n x₂) + ⋯ + h(y_{r-1}, n x_r) + h(y_r, n e))`. It extends `ψ ∘ b` on `N`
(`TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_inl`) and is trivial on `U(W)`
(`TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_inr`); by
`SemidirectProduct.hom_ext`, these two values determine it. -/
noncomputable def besselCharacter {A : Type*} [Monoid A] (ψ : AddChar K A) :
    f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup →* A :=
  ψ.toMonoidHom.comp f.besselSubgroupCoordinate

variable {A : Type*} [Monoid A] (ψ : AddChar K A)

/-- The Bessel character of `(n, g)` is `ψ(b(n))`. -/
theorem besselCharacter_apply (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    f.besselCharacter ψ p = ψ (f.besselCoordinate p.left).toAdd := by
  simp [besselCharacter]

/-- The Bessel character extends `ψ ∘ b` on `N`. -/
@[simp]
theorem besselCharacter_inl (n : f.besselUnipotent) :
    f.besselCharacter ψ (SemidirectProduct.inl n) = ψ (f.besselCoordinate n).toAdd := by
  simp [besselCharacter_apply]

/-- The Bessel character is trivial on `U(W)`. -/
@[simp]
theorem besselCharacter_inr (g : HW.form.isometryGroup) :
    f.besselCharacter ψ (SemidirectProduct.inr g) = 1 := by
  simp [besselCharacter_apply]

/-- In codimension one (`r = 0`) the Bessel character is trivial. -/
theorem besselCharacter_eq_one (f : RelevantFrame HW HV i 0) : f.besselCharacter ψ = 1 := by
  ext p
  simp [besselCharacter_apply]

end RelevantFrame

end SignedHermitianSpace

end TauCeti
