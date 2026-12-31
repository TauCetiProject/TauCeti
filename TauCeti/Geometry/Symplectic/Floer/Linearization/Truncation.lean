/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.CompactFamily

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

The data of a continuation cylinder depend on `s` as well as on `t`, but are constant in `s` near
the ends. The bounds hold for all data `J_z(y)`, `K_{s,z}(y)`, `K_{t,z}(y)` on the cylinder that
take all their values on a compact set of points `z`
(`TauCeti.SymplecticForm.exists_cutoff_eventually_nhdsSet_eq_one_and_floerData_bounds`), such as
data of period one in `t` that are cylindrical near the ends
(`TauCeti.SymplecticForm.exists_floerData_eventually_eq_and_bounds`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the uniform estimates of the gluing argument.
-/

public section

open Filter Function Set Topology
open scoped NNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Truncated Floer data on the cylinder.** Let `(J, K_s, K_t)` be Floer data on `ℝ × ℝ` with `J`
of class `C²` and `K_s`, `K_t` of class `C³`, which take all their values `(J_z, K_{s,z}, K_{t,z})`
on a compact set `Q` of points `z`, as data do that have period one in `t` and are cylindrical near
the ends. For a compact set `K ⊆ V` there is a smooth function `χ`, equal to one near `K`, such
that `χ J`, `∂_y (χ J)` and the derivative `∂_y G` of the zeroth-order term
`G = -X_{χ K_s} - χ J X_{χ K_t}` of the Floer operator are bounded, and `∂_y (χ J)` and `∂_y G` are
Lipschitz in `y`, uniformly in `z`. -/
theorem exists_cutoff_eventually_nhdsSet_eq_one_and_floerData_bounds [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ContDiff ℝ 2 (uncurry J)) (hKs : ContDiff ℝ 3 (uncurry Ks))
    (hKt : ContDiff ℝ 3 (uncurry Kt)) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hJQ : ∀ z, ∃ z' ∈ Q, J z' = J z ∧ Ks z' = Ks z ∧ Kt z' = Kt z) {K : Set V}
    (hK : IsCompact K) :
    ∃ χ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ᶠ y in 𝓝ˢ K, χ y = 1) ∧
      ∃ C : ℝ≥0, (∀ z y, ‖χ y • J z y‖ ≤ C) ∧ (∀ z y, ‖fderiv ℝ (fun y ↦ χ y • J z y) y‖ ≤ C) ∧
        (∀ z, LipschitzWith C (fderiv ℝ fun y ↦ χ y • J z y)) ∧
        (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder (fun z y ↦ χ y • J z y) (fun z y ↦ χ y * Ks z y)
          (fun z y ↦ χ y * Kt z y) z) y‖ ≤ C) ∧
        ∀ z, LipschitzWith C (fderiv ℝ (ω.floerZerothOrder (fun z y ↦ χ y • J z y)
          (fun z y ↦ χ y * Ks z y) (fun z y ↦ χ y * Kt z y) z)) := by
  obtain ⟨χ, hχs, -, hχ1, hχc, -⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ K)
  have hχ0 (y : V) (hy : y ∉ tsupport χ) : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
  have hχ (m : ℕ∞) : ContDiff ℝ m fun p : (ℝ × ℝ) × V ↦ χ p.2 :=
    (hχs.of_le (mod_cast le_top)).comp contDiff_snd
  have hJ' : ContDiff ℝ 2 (uncurry fun z y ↦ χ y • J z y) := (hχ 2).smul hJ
  have hX (F : V → ℝ) (y : V) (hy : y ∉ tsupport χ) :
      ω.hamiltonianVectorField (fun y ↦ χ y * F y) y = 0 := by
    have h : (fun y ↦ χ y * F y) =ᶠ[𝓝 y] fun _ ↦ 0 := (hχ0 y hy).mono fun _ h ↦ by simp [h]
    rw [ω.hamiltonianVectorField_congr_of_eventuallyEq h, hamiltonianVectorField_const,
      Pi.zero_apply]
  -- The truncated data and their zeroth-order term are families supported in the support of `χ`.
  obtain ⟨C₁, hC₁⟩ := hJ'.exists_forall_norm_le_and_lipschitzWith_fderiv hQ
    (fun z ↦ (hJQ z).imp fun z' h ↦ ⟨h.1, by simp only [h.2.1]⟩) hχc.isCompact
    fun z y hy ↦ by simp [(hχ0 y hy).eq_of_nhds]
  obtain ⟨C₂, hC₂⟩ := (ω.contDiff_uncurry_floerZerothOrder (n := 2) hJ'
    (Ks := fun z y ↦ χ y * Ks z y) (Kt := fun z y ↦ χ y * Kt z y) ((hχ 3).mul hKs)
    ((hχ 3).mul hKt)).exists_forall_norm_le_and_lipschitzWith_fderiv hQ
    (fun z ↦ (hJQ z).imp fun z' h ↦ ⟨h.1, funext fun y ↦ by
      simp only [floerZerothOrder_def, h.2.1, h.2.2.1, h.2.2.2]⟩) hχc.isCompact
    fun z y hy ↦ by simp [floerZerothOrder_def, hX _ y hy]
  exact ⟨χ, hχs, eventually_nhdsSet_iff_forall.2 hχ1, C₁ ⊔ C₂,
    fun z y ↦ ((hC₁ z).1 y).trans (mod_cast le_sup_left),
    fun z y ↦ ((hC₁ z).2.1 y).trans (mod_cast le_sup_left),
    fun z ↦ (hC₁ z).2.2.weaken le_sup_left,
    fun z y ↦ ((hC₂ z).2.1 y).trans (mod_cast le_sup_right),
    fun z ↦ (hC₂ z).2.2.weaken le_sup_right⟩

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
  have hn2 : (2 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  have hn3 : (3 : WithTop ℕ∞) ≤ n + 1 := by
    simpa [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] using add_le_add_left hn2 1
  -- The data have period one in `t`, so they take all their values on `{0} × [0, 1]`.
  obtain ⟨χ, hχs, hχ1, C, h₁, h₂, h₃, h₄, h₅⟩ :=
    ω.exists_cutoff_eventually_nhdsSet_eq_one_and_floerData_bounds (J := fun z ↦ J z.2)
      (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2)
      ((hJ.of_le hn2).comp (contDiff_fst.snd.prodMk contDiff_snd)) contDiff_const
      ((hH.of_le hn3).comp (contDiff_fst.snd.prodMk contDiff_snd))
      (isCompact_singleton.prod isCompact_Icc) (Q := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1)
      (fun z ↦ ⟨(0, Int.fract z.2), ⟨rfl, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        hJp.apply_fract z.2, rfl, hHp.apply_fract z.2⟩) hK
  have hχ (m : ℕ∞) : ContDiff ℝ m fun p : ℝ × V ↦ χ p.2 :=
    (hχs.of_le (mod_cast le_top)).comp contDiff_snd
  simp only [mul_zero] at h₄ h₅
  exact ⟨fun t y ↦ χ y • J t y, fun t y ↦ χ y * H t y, (hχ n).smul hJ, (hχ (n + 1)).mul hH,
    fun t ↦ by simp only [hJp t], fun t ↦ by simp only [hHp t],
    hχ1.mono fun y hy t ↦ by simp [hy], C, fun t ↦ h₁ (0, t), fun t ↦ h₂ (0, t),
    fun t ↦ h₃ (0, t), h₄, h₅⟩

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

/-- The perturbed derivative `du - X_K` at `z` depends on the perturbation only through the germs of
its components at the target point `u z`. -/
theorem perturbedFDeriv_congr_data_of_eventuallyEq [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hs : Ks z =ᶠ[𝓝 (u z)] Ks' z)
    (ht : Kt z =ᶠ[𝓝 (u z)] Kt' z) :
    ω.perturbedFDeriv Ks Kt u z = ω.perturbedFDeriv Ks' Kt' u z :=
  ContinuousLinearMap.ext fun a ↦ by
    simp only [perturbedFDeriv_apply, ω.hamiltonianVectorField_congr_of_eventuallyEq hs,
      ω.hamiltonianVectorField_congr_of_eventuallyEq ht]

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

/-- **Truncation of cylindrical Floer data near a compact set.** Data `(J, 0, H)` with `J` of class
`C²` and `H` of class `C³`, of period one in `t` and cylindrical near the ends, agree near a compact
set `B₀` with data `(J', 0, H')` of the same regularity for which `J'` and the derivatives of `J'`
and of the zeroth-order term of the Floer operator are bounded, and the derivatives Lipschitz,
uniformly on the cylinder. The new data at a point of the cylinder only depend on the old data at
that point, so they are again periodic, and independent of `s` near the ends. -/
theorem exists_floerData_eventually_eq_and_bounds [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
    {B₀ : Set V} (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hB₀ : IsCompact B₀) :
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (H' : ℝ × ℝ → V → ℝ), ContDiff ℝ 2 (uncurry J') ∧
      ContDiff ℝ 3 (uncurry H') ∧
      (∀ᶠ y in 𝓝ˢ B₀, ∀ z, J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
        H' z =ᶠ[𝓝 y] H z) ∧
      (∀ z z', J z = J z' → H z = H z' → J' z = J' z' ∧ H' z = H' z') ∧
      ∃ A : ℝ≥0, (∀ z y, ‖J' z y‖ ≤ A) ∧ (∀ z y, ‖fderiv ℝ (J' z) y‖ ≤ A) ∧
        (∀ z, LipschitzWith A (fderiv ℝ (J' z))) ∧
        (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z) y‖ ≤ A) ∧
        ∀ z, LipschitzWith A (fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z)) := by
  obtain ⟨χ, hχ, hχ1, A, hbd⟩ := ω.exists_cutoff_eventually_nhdsSet_eq_one_and_floerData_bounds
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    hJ contDiff_const hH (isCompact_Icc.prod isCompact_Icc)
    (fun z ↦ (hcyl.exists_mem_Icc_prod_Icc_eq hJper (fun _ _ ↦ rfl) hHper z).imp
      fun z' h ↦ ⟨h.1, by simp only [h.2.1], h.2.2⟩) hB₀
  simp only [mul_zero] at hbd
  have hχs {n : ℕ∞} : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ χ p.2 :=
    (hχ.of_le (mod_cast le_top)).comp contDiff_snd
  exact ⟨fun z y ↦ χ y • (J z y).toLinearMap.toContinuousLinearMap, fun z y ↦ χ y * H z y,
    (hχs (n := 2)).smul hJ, (hχs (n := 3)).mul hH,
    hχ1.eventually_nhdsSet.mono fun y hy z ↦
      ⟨hy.mono fun y hy ↦ by simp [hy], hy.mono fun y hy ↦ by simp [hy]⟩,
    fun z z' hJz hHz ↦ ⟨by simp only [hJz], by simp only [hHz]⟩, A, hbd⟩

end TauCeti.SymplecticForm
