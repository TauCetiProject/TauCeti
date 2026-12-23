/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.DiagonalFrame
public import TauCeti.RingTheory.DiscreteValuationRing.ColumnReduction
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Hodge frames over a discrete valuation ring of de Rham type

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `π`, with a map
`θ : R →+* ℂ_p` whose kernel is the maximal ideal, a section `s : ℚ_p^alg →+* R` of `θ`, and
compatible actions `φR g`, `φK g` of `G = Gal(ℚ_p^alg / ℚ_p)` on `R` and `K` such that `θ` and `s`
are equivariant and `g π = c g * π` with `θ (c g) = χ(g)`. Let `j : Γ → G` and let `F` be a filter
on `Γ` with `𝓝 1 ≤ map j F`. An invertible matrix `U` over `K` with `N g * U.map (φK (j g)) = U`
for `F`-almost all `g` then has a **Hodge frame** (`PadicComplex.exists_hodge_frame`): a matrix
`Y ∈ SL_ι(ℚ_p^alg)` with integral entries, fixed by `map j F`-almost all elements of `G`
(`PadicComplex.integralFixedSL`, a subgroup), such that `U * Y = W * diag (π ^ k i)` with `W`
invertible over `R`.

The proof is the minimal-determinant descent `Irreducible.exists_isUnit_mul_diagonal_zpow` for the
integral, eventually fixed `Y`, whose kernel-elimination step is
`PadicComplex.exists_mem_ker_of_not_isUnit_mul_diagonal_zpow`, applied along `map j F` to a choice
of the matrices `N g` over the fibres of `j`.

The case of interest is `R = B_dR⁺` of `𝓞_ℂ_p` with its Galois action, `π = t` and `s` the
embedding of `ℚ_p^alg`.

## Provenance

Adapted from `New.Period.exists_isHodgeFrame` in
`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean, generalized
from `B_dR⁺` to a discrete valuation ring with the listed structure.
-/

public section

open Matrix Topology Filter
open scoped NormedField Valued

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "G" => (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)

/-- The matrices in `SL_ι(ℚ_p^alg)` with integral entries that are fixed by `F`-almost all `g`. -/
def integralFixedSL (F : Filter G) : Subgroup (SpecialLinearGroup ι (PadicAlgCl p)) where
  carrier := {Y | (Y : Matrix ι ι (PadicAlgCl p)) ∈ (𝒪[PadicAlgCl p]).matrix ∧
    ∀ᶠ g : G in F, (Y : Matrix ι ι (PadicAlgCl p)).map g = Y}
  mul_mem' {Y Y'} hY hY' := by
    refine ⟨?_, ?_⟩
    · rw [SpecialLinearGroup.coe_mul]
      exact mul_mem hY.1 hY'.1
    · filter_upwards [hY.2, hY'.2] with g hg hg'
      rw [SpecialLinearGroup.coe_mul]
      exact (Matrix.map_mul (f := (g : PadicAlgCl p →+* PadicAlgCl p))).trans
        (congrArg₂ (· * ·) hg hg')
  one_mem' := by
    refine ⟨?_, .of_forall fun g ↦ ?_⟩
    · rw [SpecialLinearGroup.coe_one]
      exact one_mem _
    · rw [SpecialLinearGroup.coe_one]
      exact Matrix.map_one _ (map_zero g) (map_one g)
  inv_mem' {Y} hY := by
    refine ⟨?_, ?_⟩
    · -- the adjugate of an integral matrix is integral
      let M : Matrix ι ι 𝒪[PadicAlgCl p] := fun i j ↦ ⟨_, hY.1 i j⟩
      have hM : (𝒪[PadicAlgCl p]).subtype.mapMatrix M = Y := rfl
      rw [SpecialLinearGroup.coe_inv, ← hM, ← RingHom.map_adjugate]
      exact fun i j ↦ (M.adjugate i j).property
    · filter_upwards [hY.2] with g hg
      rw [SpecialLinearGroup.coe_inv]
      exact (RingHom.map_adjugate (g : PadicAlgCl p →+* PadicAlgCl p) _).trans
        (congrArg adjugate hg)

/-- Membership in `integralFixedSL F`: integral entries, fixed by `F`-almost all `g`. -/
@[simp]
theorem mem_integralFixedSL {F : Filter G} {Y : SpecialLinearGroup ι (PadicAlgCl p)} :
    Y ∈ integralFixedSL F ↔ (∀ i j, ‖(Y : Matrix ι ι (PadicAlgCl p)) i j‖ ≤ 1) ∧
      ∀ᶠ g : G in F, (Y : Matrix ι ι (PadicAlgCl p)).map g = Y :=
  and_congr_left' (forall₂_congr fun _ _ ↦ Valued.integer.mem_iff)

/-- A property that holds for `F`-almost all `g` at `(j g, N g)` holds for `map j F`-almost all
elements of `G` at some choice of `N` over the fibres of `j`. -/
private theorem exists_eventually_map {Γ X : Type*} [Nonempty X] {j : Γ → G} {F : Filter Γ}
    {N : Γ → X} {P : G → X → Prop} (h : ∀ᶠ g in F, P (j g) (N g)) :
    ∃ N' : G → X, ∀ᶠ g in map j F, P g (N' g) := by
  refine ⟨fun g ↦ Classical.epsilon (P g), ?_⟩
  filter_upwards [image_mem_map h] with g ⟨γ, hγ, hg⟩
  exact Classical.epsilon_spec ⟨N γ, hg ▸ hγ⟩

variable {θ : R →+* ℂ_[p]} {s : PadicAlgCl p →+* R}
  {φR : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → R →+* R}
  {φK : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → K →+* K}
  {π : R} {c : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Rˣ}

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [DecidableEq ι] in
/-- If `U * s(Y) = M` with `Y` fixed by `j g` and `U` invariant under
`M ↦ N g * M.map (φK (j g))` for `F`-almost all `g`, then so is `M`. -/
private theorem eventually_mul_map_eq_of_mul_eq
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hsφ : ∀ (g : G) a, φR g (s a) = s (g a)) {Γ : Type*} {j : Γ → G} {F : Filter Γ}
    {N : Γ → Matrix ι ι R} {U : Matrix ι ι K}
    (hinv : ∀ᶠ g in F, (N g).map (algebraMap R K) * U.map (φK (j g)) = U)
    {Y : Matrix ι ι (PadicAlgCl p)} (hY : ∀ᶠ g in F, Y.map (j g) = Y) {M : Matrix ι ι K}
    (hUY : U * Y.map (algebraMap R K ∘ s) = M) :
    ∀ᶠ g in F, (N g).map (algebraMap R K) * M.map (φK (j g)) = M := by
  filter_upwards [hinv, hY] with g hg hYg
  have hfix : (Y.map (algebraMap R K ∘ s)).map (φK (j g)) = Y.map (algebraMap R K ∘ s) := by
    ext i l
    rw [Matrix.map_apply, Matrix.map_apply, Function.comp_apply, hφ (j g), hsφ (j g),
      ← Matrix.map_apply (f := j g), hYg]
  rw [← hUY, Matrix.map_mul, hfix, ← mul_assoc, hg]

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype ι] [DecidableEq ι] in
/-- The image of a nonzero `π` in `K`, as a unit on which `φK g` acts by `c g`. -/
private theorem exists_units_coe_zpow_eq
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hπ : π ≠ 0) (hπφ : ∀ g : G, φR g π = c g * π) :
    ∃ t : Kˣ, (∀ n : ℤ, ((t ^ n : Kˣ) : K) = algebraMap R K π ^ n) ∧
      ∀ g : G, φK g t = algebraMap R K (c g) * t := by
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ
  refine ⟨Units.mk0 _ hπK, fun n ↦ ?_, fun g ↦ ?_⟩
  · rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · rw [Units.val_mk0, hφ g, hπφ g, map_mul]

/-- The kernel-elimination step of `exists_hodge_frame`: a singular `W` in a factorization
`U * Y = W * diag (π ^ k i)` with `Y` integral and eventually fixed admits a residual kernel
vector supported on one weight, whose column operation is again integral and eventually fixed. -/
private theorem exists_updateCol_mem_of_not_isUnit
    (hθ : ∀ x, θ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R) (hs : ∀ a, θ (s a) = a)
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθφ : ∀ (g : G) x, θ (φR g x) = g • θ x) (hsφ : ∀ (g : G) a, φR g (s a) = s (g a))
    (hπ : π ≠ 0) (hπφ : ∀ g : G, φR g π = c g * π)
    (hc : ∀ g : G, θ (c g) = twist 1 g.toRingEquiv)
    {F : Filter G} (hF : 𝓝 1 ≤ F) {N : G → Matrix ι ι R} {U : Matrix ι ι K}
    (hinv : ∀ᶠ g in F, (N g).map (algebraMap R K) * U.map (φK g) = U) (W : Matrix ι ι R)
    (Y : SpecialLinearGroup ι (PadicAlgCl p)) (k : ι → ℤ) (hY : Y ∈ integralFixedSL F)
    (hUY : U * (Y : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) =
      W.map (algebraMap R K) * diagonal (fun j ↦ algebraMap R K π ^ k j))
    (hW : ¬IsUnit W) :
    ∃ (i : ι) (a : ι → R), (∀ x, k x = k i ∨ a x = 0) ∧
      W.map (IsLocalRing.residue R) *ᵥ (IsLocalRing.residue R ∘ a) = 0 ∧
      ∃ E ∈ (integralFixedSL F).toSubmonoid.map (SpecialLinearGroup.map (n := ι) s),
        (E : Matrix ι ι R) = (1 : Matrix ι ι R).updateCol i a := by
  obtain ⟨t, htk, ht⟩ := exists_units_coe_zpow_eq hφ hπ hπφ
  have hWθ : ¬IsUnit (W.map θ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      (hθ _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (mt (Matrix.isUnit_iff_isUnit_det W).mpr
        hW))]
    exact not_isUnit_zero
  obtain ⟨a, i, hker, hai, hnorm, hk, hfix⟩ :=
    exists_mem_ker_of_not_isUnit_mul_diagonal_zpow (t := t) hF hφ hθφ ht hc
      (N := N) (W := W) (k := k) hWθ <| by
      simpa only [htk, id_eq] using
        eventually_mul_map_eq_of_mul_eq (j := id) hφ hsφ hinv (mem_integralFixedSL.mp hY).2 hUY
  let E₀ : SpecialLinearGroup ι (PadicAlgCl p) :=
    ⟨(1 : Matrix ι ι (PadicAlgCl p)).updateCol i a, by rw [Matrix.det_one_updateCol, hai]⟩
  have hE₀ : (E₀ : Matrix ι ι (PadicAlgCl p)) = (1 : Matrix ι ι (PadicAlgCl p)).updateCol i a :=
    SpecialLinearGroup.coe_mk _
  refine ⟨i, s ∘ a, fun x ↦ ?_, funext fun m ↦ ?_, SpecialLinearGroup.map s E₀,
    ⟨E₀, (Subgroup.mem_toSubmonoid _ _).mpr (mem_integralFixedSL.mpr ⟨fun x l ↦ ?_, ?_⟩), rfl⟩, ?_⟩
  · by_cases hx : k x = k i
    · exact .inl hx
    · exact .inr (by rw [Function.comp_apply, hk x hx, map_zero])
  · rw [Pi.zero_apply, ← RingHom.map_mulVec,
      IsLocalRing.residue_eq_zero_iff, ← hθ, RingHom.map_mulVec]
    have : θ ∘ (s ∘ a) = (↑) ∘ a := funext fun x ↦ hs (a x)
    rw [this, hker, Pi.zero_apply]
  · rw [hE₀, Matrix.updateCol_apply]
    split_ifs
    · exact hnorm x
    · exact Valued.integer.mem_iff.mp
        ((one_mem (𝒪[PadicAlgCl p]).matrix : (1 : Matrix ι ι (PadicAlgCl p)) ∈ _) x l)
  · filter_upwards [hfix] with g hg
    rw [hE₀, Matrix.map_updateCol, Matrix.map_one _ (map_zero g) (map_one g)]
    exact congrArg _ (funext hg)
  · rw [SpecialLinearGroup.map_apply_coe, hE₀, Matrix.map_updateCol,
      Matrix.map_one _ (map_zero s) (map_one s)]

/-- **Hodge frames.** Over a discrete valuation ring `R` of de Rham type (see the module
docstring), let `j : Γ → G` and `F` a filter on `Γ` with `𝓝 1 ≤ map j F`. An invertible matrix
`U` over `K` with `N g * U.map (φK (j g)) = U` for `F`-almost all `g` has a factorization
`U * Y = W * diag (π ^ k i)` with `W` invertible over `R` and `Y ∈ SL_ι(ℚ_p^alg)` integral and
fixed by `map j F`-almost all elements of `G`. Then `W * diag (π ^ k i)` is invariant for
`F`-almost all `g`, and the columns of `θ(W)` are Hodge–Tate vectors of weights `k`. -/
theorem exists_hodge_frame (hθ : ∀ x, θ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (hs : ∀ a, θ (s a) = a)
    (hφ : ∀ (g : G) x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθφ : ∀ (g : G) x, θ (φR g x) = g • θ x) (hsφ : ∀ (g : G) a, φR g (s a) = s (g a))
    (hπ : Irreducible π) (hπφ : ∀ g : G, φR g π = c g * π)
    (hc : ∀ g : G, θ (c g) = twist 1 g.toRingEquiv)
    {Γ : Type*} {j : Γ → G} {F : Filter Γ} (hF : 𝓝 1 ≤ map j F) {N : Γ → Matrix ι ι R}
    {U : Matrix ι ι K} (hU : IsUnit U)
    (hinv : ∀ᶠ g in F, (N g).map (algebraMap R K) * U.map (φK (j g)) = U) :
    ∃ Y ∈ integralFixedSL (ι := ι) (map j F), ∃ (W : Matrix ι ι R) (k : ι → ℤ), IsUnit W ∧
      U * (Y : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) =
        W.map (algebraMap R K) * diagonal (fun i ↦ algebraMap R K π ^ k i) ∧
      (∀ᶠ g in F, (N g).map (algebraMap R K) *
          (W.map (algebraMap R K) * diagonal (fun i ↦ algebraMap R K π ^ k i)).map (φK (j g)) =
        W.map (algebraMap R K) * diagonal (fun i ↦ algebraMap R K π ^ k i)) ∧
      ∀ᶠ g in F, ∀ l, (N g).map θ *ᵥ (j g • (W.map θ).col l) =
        twist (-k l) (j g).toRingEquiv • (W.map θ).col l := by
  -- move the invariance to `map j F` on `G`, choosing the matrices over the fibres of `j`
  obtain ⟨N', hinv'⟩ := exists_eventually_map (P := fun g (X : Matrix ι ι R) ↦
    X.map (algebraMap R K) * U.map (φK g) = U) hinv
  have hYs (Y₀ : SpecialLinearGroup ι (PadicAlgCl p)) :
      ((SpecialLinearGroup.map s Y₀ : SpecialLinearGroup ι R) : Matrix ι ι R).map
        (algebraMap R K) = (Y₀ : Matrix ι ι (PadicAlgCl p)).map (algebraMap R K ∘ s) := by
    rw [SpecialLinearGroup.map_apply_coe, Matrix.map_map]
  obtain ⟨Y, W, k, ⟨Y₀, hY₀, rfl⟩, hW, hUY⟩ :=
    hπ.exists_isUnit_mul_diagonal_zpow
      ((integralFixedSL (map j F)).toSubmonoid.map (SpecialLinearGroup.map s)) hU
      fun W Y k hY hUY hW ↦ by
        obtain ⟨Y₀, hY₀, rfl⟩ := hY
        exact exists_updateCol_mem_of_not_isUnit hθ hs hφ hθφ hsφ hπ.ne_zero hπφ hc hF hinv' W Y₀
          k ((Subgroup.mem_toSubmonoid _ _).mp hY₀) (hYs Y₀ ▸ hUY) hW
  rw [hYs] at hUY
  replace hY₀ := (Subgroup.mem_toSubmonoid _ _).mp hY₀
  have hWinv := eventually_mul_map_eq_of_mul_eq hφ hsφ hinv
    (eventually_map.mp (mem_integralFixedSL.mp hY₀).2) hUY
  obtain ⟨t, htk, ht⟩ := exists_units_coe_zpow_eq hφ hπ.ne_zero hπφ
  refine ⟨Y₀, hY₀, W, k, hW, hUY, hWinv, hWinv.mono fun g hg l ↦ ?_⟩
  exact col_eq_of_mul_diagonal_zpow_eq (hφ (j g)) (hθφ (j g)) (ht (j g)) (hc (j g))
    (by simpa only [htk] using hg) l

end PadicComplex
