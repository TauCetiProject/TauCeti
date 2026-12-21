/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Algebra.Star.Basic

/-!
# Geometric uniqueness of modular conjugation

Two involutive conjugate-linear isometries taking a cyclic closed real subspace to its
symplectic complement and having nonnegative real quadratic form on the subspace must coincide.
Iterating their product rules out a strict inequality of their quadratic forms. Polarization
and cyclicity then determine the maps everywhere. This argument does not need completeness.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Proposition 2.3.
-/

namespace ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The quadratic form of `J'` is bounded above by that of `J` on `K`. -/
private theorem quadratic_le (K : ClosedSubmodule ℝ H) (J J' : H →ₗᵢ⋆[ℂ] H)
    (hJ : Function.Involutive J) (hJ' : Function.Involutive J')
    (mJ : ∀ x, x ∈ K ↔ J x ∈ K.symplComp)
    (mJ' : ∀ x, x ∈ K ↔ J' x ∈ K.symplComp)
    (pJ : ∀ x ∈ K, 0 ≤ inner ℝ x (J x))
    (pJ' : ∀ x ∈ K, 0 ≤ inner ℝ x (J' x))
    (x : H) (hx : x ∈ K) : inner ℝ x (J' x) ≤ inner ℝ x (J x) := by
  by_contra! h
  let d := inner ℝ x (J' x) - inner ℝ x (J x)
  have hd : 0 < d := sub_pos.mpr h
  -- Iteration of `J ∘ J'` would force unbounded growth on a sphere.
  have gain (n : ℕ) : ∃ y ∈ K, ‖y‖ = ‖x‖ ∧
      (n : ℝ) * d ≤ inner ℝ y (J y) ∧ d ≤ inner ℝ y (J' y) - inner ℝ y (J y) := by
    induction n with
    | zero => exact ⟨x, hx, rfl, by simpa using pJ x hx, le_rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, yn, ynn, dy⟩ := ih
      let z := J (J' y)
      have e : J z = J' y := hJ (J' y)
      have hz : z ∈ K := (mJ _).mpr (e.symm ▸ (mJ' _).mp hy)
      have a := pJ (z - y) (K.sub_mem hz hy)
      have b := pJ' (z - y) (K.sub_mem hz hy)
      simp only [map_sub, inner_sub_left, inner_sub_right] at a b
      rw [LinearIsometry.real_inner_map_comm_of_involutive J hJ z y, e] at a
      rw [LinearIsometry.real_inner_map_comm_of_involutive J' hJ' y z, ← e] at b
      refine ⟨z, hz, by simp only [z, J.norm_map, J'.norm_map, yn], ?_, ?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]
        rw [← e] at a dy
        linarith only [a, ynn, dy, hd]
      · rw [← e] at a dy
        linarith only [a, b, dy]
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ * ‖x‖ / d)
  obtain ⟨y, _, hy, hny, _⟩ := gain n
  have upper := real_inner_le_norm y (J y)
  rw [J.norm_map, hy] at upper
  exact (div_lt_iff₀ hd).mp hn |>.not_ge (hny.trans upper)

/-- For a closed real subspace `K` with dense complex span, at most one involutive
conjugate-linear isometry `J` maps `K` onto its symplectic complement and satisfies
`Re ⟪x, J x⟫ ≥ 0` for every `x ∈ K`. Neither separation nor completeness is required. -/
public theorem modularConjugation_unique (K : ClosedSubmodule ℝ H)
    (hK : K ⊔ K.mulI = ⊤) (J J' : H →ₗᵢ⋆[ℂ] H)
    (hJ : Function.Involutive J) (hJ' : Function.Involutive J')
    (mJ : ∀ x, x ∈ K ↔ J x ∈ K.symplComp)
    (mJ' : ∀ x, x ∈ K ↔ J' x ∈ K.symplComp)
    (pJ : ∀ x ∈ K, 0 ≤ (inner ℂ x (J x)).re)
    (pJ' : ∀ x ∈ K, 0 ≤ (inner ℂ x (J' x)).re) : J = J' := by
  simp only [← inner_real_eq_re_inner] at pJ pJ'
  have eq (x : H) (hx : x ∈ K) : inner ℝ x (J x) = inner ℝ x (J' x) :=
    le_antisymm (quadratic_le K J' J hJ' hJ mJ' mJ pJ' pJ x hx)
      (quadratic_le K J J' hJ hJ' mJ mJ' pJ pJ' x hx)
  -- Restrict the pairings to K before polarizing the diagonal identity.
  let f (j : H →ₗᵢ⋆[ℂ] H) (hj : Function.Involutive j) :=
    (LinearEquiv.ofInvolutive j.toLinearMap hj).restrictScalarsₛₗ ℝ
  have coe (j : H →ₗᵢ⋆[ℂ] H) (hj : Function.Involutive j) : ⇑(f j hj) = j := by
    simp only [f, LinearEquiv.coe_restrictScalarsₛₗ, LinearEquiv.coe_ofInvolutive,
      LinearIsometry.coe_toLinearMap]
  let B (j : H →ₗᵢ⋆[ℂ] H) (hj : Function.Involutive j) : LinearMap.BilinForm ℝ K :=
    LinearMap.BilinForm.restrict ((innerₗ H).compl₂ (f j hj).toLinearMap) K.toSubmodule
  have eval (j : H →ₗᵢ⋆[ℂ] H) (hj : Function.Involutive j) (x y : K) :
      B j hj x y = inner ℝ (x : H) (j y) := by
    dsimp only [B]
    rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap, coe, innerₗ_apply_apply]
  have sym (j : H →ₗᵢ⋆[ℂ] H) (hj : Function.Involutive j) : (B j hj).IsSymm := by
    constructor
    intro x y
    rw [eval, eval, LinearIsometry.real_inner_map_comm_of_involutive j hj]
  have forms := LinearMap.BilinForm.ext_of_isSymm (sym J hJ) (sym J' hJ')
    (fun x => by rw [eval, eval, eq x x.property])
  have eqK (x : H) (hx : x ∈ K) : J x = J' x := by
    have ho : J x - J' x ∈ Kᗮ := by
      apply K.sub_mem_orthogonal_of_inner_right
      intro y
      rw [← eval J hJ y ⟨x, hx⟩, forms, eval]
    have hh : J x - J' x ∈ Kᗮ ⊓ K.mulIᗮ :=
      ⟨ho, K.symplComp.sub_mem ((mJ x).mp hx) ((mJ' x).mp hx)⟩
    rw [inf_orthogonal, hK, mem_orthogonal] at hh
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hh _ mem_top))
  -- The two real restrictions agree on the algebraic sum and hence on its closure.
  have hsum : Set.EqOn (f J hJ) (f J' hJ') ↑(K.toSubmodule ⊔ K.mulI.toSubmodule) := by
    apply LinearMap.eqOn_sup
    · rw [coe, coe]
      exact fun x hx => eqK x hx
    · rw [coe, coe]
      intro y hy
      rw [SetLike.mem_coe, ClosedSubmodule.mulI, mapEquiv_apply, Submodule.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simp [Units.smul_def, map_smulₛₗ, eqK z hz]
  rw [coe, coe] at hsum
  exact LinearIsometry.ext fun x =>
    hsum.closure J.continuous J'.continuous (mem_sup.mp (by rw [hK]; exact mem_top))

end ClosedSubmodule

namespace StandardSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two involutive antiunitaries carrying a standard subspace to its symplectic complement
with nonnegative real quadratic form on that subspace agree, even without completeness. -/
public theorem modularConjugation_unique (S : StandardSubspace H) (J J' : H ≃ₗᵢ⋆[ℂ] H)
    (hJ : Function.Involutive J) (hJ' : Function.Involutive J')
    (mJ : ∀ x, x ∈ S.toClosedSubmodule ↔ J x ∈ S.toClosedSubmodule.symplComp)
    (mJ' : ∀ x, x ∈ S.toClosedSubmodule ↔ J' x ∈ S.toClosedSubmodule.symplComp)
    (pJ : ∀ x ∈ S.toClosedSubmodule, 0 ≤ (inner ℂ x (J x)).re)
    (pJ' : ∀ x ∈ S.toClosedSubmodule, 0 ≤ (inner ℂ x (J' x)).re) : J = J' := by
  apply LinearIsometryEquiv.toLinearIsometry_injective
  exact S.toClosedSubmodule.modularConjugation_unique S.IsCyclic
    J.toLinearIsometry J'.toLinearIsometry hJ hJ' mJ mJ' pJ pJ'

end StandardSubspace
