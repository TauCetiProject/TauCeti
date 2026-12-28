/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Floer data truncated outside a compact set

The analysis of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` in a symplectic vector
space `(V, ω)`, such as the Newton iteration for the gluing theorem, needs bounds on `J_t(y)`, on
the first derivatives in `y` of `J_t(y)` and of the zeroth-order term
`G_t(y) = -J_t(y) X_{H_t}(y)`, and on the Lipschitz constants of these two derivatives, which hold
uniformly in `(t, y)`. Smooth data of period one in `t`
have such bounds only over compact sets of `y`. For solutions with values in a compact set `K` this
is no restriction: multiplying `J` and `H` by a compactly supported cutoff equal to one near `K`
gives data with uniform bounds that agree with `J` and `H` near `K`, so that maps with values near
`K` solve the same Floer equation and have the same linearized operator for both
(`TauCeti.SymplecticForm.exists_floerData_eventually_nhdsSet_eq_and_bounds`,
`TauCeti.SymplecticForm.floerOperator_congr_data_of_eventually_nhdsSet` and
`TauCeti.SymplecticForm.floerSobolevOperator_congr_data_of_eventually_nhdsSet`). The truncated `J`
is a family of endomorphisms, which are complex structures only near `K`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the uniform estimates of the gluing argument.
-/

public section

open Filter Function Set Topology
open scoped NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Truncated Floer data.** Let `J_t(y)` be a family of endomorphisms of class `C^n` and `H_t(y)`
a Hamiltonian of class `C^(n+1)`, where `n ≥ 2`, both of period one in `t`, and let `K ⊆ V` be
compact. Then there are a family `J'` and a Hamiltonian `H'` of the same regularity and of period
one in `t` that agree with `J` and `H` for `y` near `K`, and for which `J'`, `∂_y J'` and the
derivative `∂_y G'` of the zeroth-order term `G' = -J' X_{H'}` of the Floer operator are bounded,
and `∂_y J'` and `∂_y G'` are Lipschitz in `y`, uniformly in the other variables. -/
theorem exists_floerData_eventually_nhdsSet_eq_and_bounds [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {n : ℕ∞} (hn : 2 ≤ n)
    (hJ : ContDiff ℝ n (uncurry J)) (hH : ContDiff ℝ (n + 1) (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) {K : Set V} (hK : IsCompact K) :
    ∃ (J' : ℝ → V → V →L[ℝ] V) (H' : ℝ → V → ℝ), ContDiff ℝ n (uncurry J') ∧
      ContDiff ℝ (n + 1) (uncurry H') ∧ Periodic J' 1 ∧ Periodic H' 1 ∧
      (∀ᶠ y in 𝓝ˢ K, ∀ t, J' t y = J t y ∧ H' t y = H t y) ∧
      ∃ C : ℝ≥0, (∀ t y, ‖J' t y‖ ≤ C) ∧ (∀ t y, ‖fderiv ℝ (J' t) y‖ ≤ C) ∧
        (∀ t, LipschitzWith C (fderiv ℝ (J' t))) ∧
        (∀ z y, ‖fderiv ℝ
          (ω.floerZerothOrder (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2) z) y‖ ≤ C) ∧
        ∀ z, LipschitzWith C (fderiv ℝ
          (ω.floerZerothOrder (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2) z)) := by
  have hn' : (2 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  obtain ⟨χ, hχs, -, hχ1, hχc, -⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ K)
  set S := tsupport χ
  have hS : IsCompact S := hχc.isCompact
  have hχ0 (y : V) (hy : y ∉ S) : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  replace hχ1 : ∀ᶠ y in 𝓝ˢ K, χ y = 1 := eventually_nhdsSet_iff_forall.2 hχ1
  have hχ (m : ℕ∞) : ContDiff ℝ m χ := hχs.of_le (mod_cast le_top)
  set J' : ℝ → V → V →L[ℝ] V := fun t y ↦ χ y • J t y with hJ'def
  set H' : ℝ → V → ℝ := fun t y ↦ χ y * H t y with hH'def
  have hJ' : ContDiff ℝ n (uncurry J') := ((hχ n).comp contDiff_snd).smul hJ
  have hH' : ContDiff ℝ (n + 1) (uncurry H') :=
    ((hχ (n + 1)).comp contDiff_snd).mul hH
  have hJ'p : Periodic J' 1 := fun t ↦ by simp only [hJ'def, hJp t]
  have hH'p : Periodic H' 1 := fun t ↦ by simp only [hH'def, hHp t]
  have hJ'0 (t : ℝ) (y : V) (hy : y ∉ S) : J' t y = 0 := by simp [hJ'def, hχ0 y hy]
  obtain ⟨C₁, hC₁⟩ :=
    hJ'p.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact one_pos (hJ'.of_le hn') hS
      hJ'0
  -- The zeroth-order term, as a family in `t` alone.
  have hG : ContDiff ℝ 2 (uncurry fun t y ↦ -J' t y (ω.hamiltonianVectorField (H' t) y)) :=
    ((hJ'.of_le hn').clm_apply (ω.contDiff_hamiltonianVectorField_uncurry
      (hH'.of_le (by gcongr)))).neg
  obtain ⟨C₂, hC₂⟩ := Periodic.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact
    (fun t ↦ by simp only [hJ'p t, hH'p t]) one_pos hG hS fun t y hy ↦ by simp [hJ'0 t y hy]
  have hGz (z : ℝ × ℝ) : ω.floerZerothOrder (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2) z =
      fun y ↦ -J' z.2 y (ω.hamiltonianVectorField (H' z.2) y) :=
    funext fun y ↦ ω.floerZerothOrder_cylindrical J' H' z y
  refine ⟨J', H', hJ', hH', hJ'p, hH'p, hχ1.mono fun y hy t ↦ by simp [hJ'def, hH'def, hy],
    C₁ ⊔ C₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t y ↦ ((hC₁ t).1 y).trans (mod_cast le_sup_left)
  · exact fun t y ↦ ((hC₁ t).2.1 y).trans (mod_cast le_sup_left)
  · exact fun t ↦ (hC₁ t).2.2.weaken le_sup_left
  · exact fun z y ↦ by
      rw [hGz]
      exact ((hC₂ z.2).2.1 y).trans (mod_cast le_sup_right)
  · exact fun z ↦ by
      rw [hGz]
      exact (hC₂ z.2).2.2.weaken le_sup_right

/-- If `J'`, `H'` agree with `J`, `H` near `K` for all `t`, then so do `J'` and `J` and the
Hamiltonian vector fields of `H'` and `H`, the data that enter the Floer equation. -/
theorem eventually_nhdsSet_forall_hamiltonianVectorField_eq [FiniteDimensional ℝ V]
    (ω : SymplecticForm V)
    {J J' : ℝ → V → V →L[ℝ] V} {H H' : ℝ → V → ℝ} {K : Set V}
    (h : ∀ᶠ y in 𝓝ˢ K, ∀ t, J' t y = J t y ∧ H' t y = H t y) :
    ∀ᶠ y in 𝓝ˢ K, ∀ t, J' t y = J t y ∧
      ω.hamiltonianVectorField (H' t) y = ω.hamiltonianVectorField (H t) y :=
  h.eventually_nhdsSet.mono fun _ hy t ↦ ⟨(hy.self_of_nhds t).1,
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hy.mono fun _ hy' ↦ (hy' t).2)⟩

/-- **Data that agree near a set have the same Floer operator at points mapped into it.** If `J'`,
`H'` agree with `J`, `H` near `K` for all `t`, and `u z ∈ K`, then the Floer operators of the two
data along `u` are equal at `z`. In particular a map into `K` solves the Floer equation of `J'`,
`H'` if and only if it solves that of `J`, `H`. -/
theorem floerOperator_congr_data_of_eventually_nhdsSet [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J J' : ℝ → V → V →L[ℝ] V} {H H' : ℝ → V → ℝ} {K : Set V}
    (h : ∀ᶠ y in 𝓝ˢ K, ∀ t, J' t y = J t y ∧ H' t y = H t y) {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hu : u z ∈ K) :
    ω.floerOperator (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2) u z =
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z := by
  have hz := (eventually_nhdsSet_iff_forall.1 h) (u z) hu
  exact ω.floerOperator_congr_data_of_eventuallyEq u (hz.self_of_nhds z.2).1 .rfl
    (hz.mono fun _ hy ↦ (hy z.2).2)

end TauCeti.SymplecticForm
