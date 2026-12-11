/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.NormalGeneration
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.ThetaCoordinates
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.Analysis.Complex.AppellHumbert.BasePoints
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.TrivialValuation

/-!
# Good reduction and normal generation of the theta coordinates

Let `x` be a polarized period map for PEL data `D` (`TauCeti.PolarizedPeriodMap`), with form `B`,
period lattice `Λ_0`, the lattices `Λ_Λ ⊆ Λ_T` over the subgroups `Λ ⊆ T` of `D`, the level `r` of
`D` (`TauCeti.PELData.paddedNorm`) and the Appell–Humbert datum `(B, χ_D)`
(`TauCeti.PolarizedPeriodMap.appellHumbertData`). Let `ϑ` be a theta function of `(B, χ_D)` for
`Λ_0`, with theta coordinates `θ_t`, `t ∈ T` (`TauCeti.PolarizedPeriodMap.thetaCoord`). For a
valuation `v` of `ℂ` with valuation ring `O`, the theta norm (`TauCeti.AppellHumbertData.thetaNorm`)
is the supremum of the sizes `v (exp (-B (a, a) / 2) f (a))` over the torsion points `a` of
`V ⧸ Λ_0`, and the ball of `f` (`TauCeti.AppellHumbertData.thetaBall`) is the `O`-module of theta
functions whose theta norm is at most that of `f`.

* The theta coordinates all have the theta norm of `ϑ`, at every valuation, since `a_t` and
  `β₁ a_t` are torsion points modulo `Λ_0`.
* At the trivial valuation, `(B, χ_D)` for `Λ_0` has good reduction with level `r`.
* (**Integral normal generation**) Let `ϑ` be a theta function for `Λ_Λ`. If `(B, χ_D)` for `Λ_0`
  has good reduction at `v` with level `r`, then for every `c ∈ T` and every `j` the `O`-module
  spanned by the products of `r ^ j` theta coordinates, which are the values at `(θ_t)_t` of the
  forms of degree `r ^ j` with coefficients in `O`, is the ball of `θ_c ^ r ^ j` for
  `r ^ j • (B, χ_D)`. The `θ_t` span the ball of `θ_c`, as the translates of `θ_c` by `Λ_T`, the
  dual of `Λ_0`, are multiples of theta coordinates by roots of unity (the theta law), and `θ_c` is
  a theta function for the lattice `Λ_Λ ⊇ r⁻¹ Λ_0`, with the character twisted by `a_c`.
* (**No common zero**) If `ϑ ≠ 0`, then for every `z ∈ V` some `θ_t (z)` is nonzero. The `θ_t`
  span the theta functions for `Λ_0`, so this holds for every nonzero `ϑ` once it holds for one.
  For `ϑ` a theta function for `Λ_Λ` it holds since, at the trivial valuation, the ball of
  `θ_0 ^ r` consists of all theta functions of `r • (B, χ_D)`, one of which does not vanish at `z`,
  and they are forms of degree `r` in the `θ_t`.

## Main results

* `TauCeti.PolarizedPeriodMap.thetaNorm_thetaCoord`: `θ_t` has the theta norm of `ϑ`.
* `TauCeti.PolarizedPeriodMap.hasGoodReduction_one`: good reduction at the trivial valuation.
* `TauCeti.PolarizedPeriodMap.span_thetaCoord_pow_eq_thetaBall`: integral normal generation of the
  theta coordinates.
* `TauCeti.PolarizedPeriodMap.map_homogeneousSubmodule_aeval_thetaCoord_eq_thetaBall`: the values at
  the theta coordinates of the integral forms of degree `r ^ j` are the ball of `θ_c ^ r ^ j`.
* `TauCeti.PolarizedPeriodMap.exists_thetaCoord_apply_ne_zero`: the theta coordinates have no
  common zero.

## References

* Ported from `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean):
  `New.ThetaTori.PeriodMap.hasGoodReduction_one`, `New.ThetaTori.PeriodMap.thetaNorm_thetaCoord`,
  `New.ThetaTori.PeriodMap.formSpan_eq_normBall` and
  `New.ThetaTori.PeriodMap.thetaCoord_vector_ne_zero`. Here the theta norm of `θ_t` is compared
  with that of `ϑ` at every valuation, without good reduction, the forms of degree `r ^ j` are
  the `r ^ j`-th power of the `O`-span of the theta coordinates, and the theta coordinates of every
  nonzero theta function for `Λ_0` are shown to have no common zero.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped NNReal NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- The vectors of `Λ_T` are torsion points of `V ⧸ Λ_0`, as `#T Λ_T ⊆ Λ_0`. -/
theorem mem_torsionPoints_periodLattice {u : V} (hu : u ∈ x.latticeOver D.dualTorsion) :
    u ∈ x.periodLattice.torsionPoints :=
  Submodule.mem_torsionPoints_iff.mpr
    ⟨_, Nat.card_pos.ne', x.natCard_nsmul_mem_periodLattice hu⟩

/-- **Theta coordinates have the theta norm of `ϑ`**: at every valuation `v` of `ℂ`, the theta norm
of `θ_t` in degree `B` for `Λ_0` is that of `ϑ`. -/
@[simp]
theorem thetaNorm_thetaCoord (v : Valuation ℂ ℝ≥0) (ϑ : V → ℂ) (t : D.dualTorsion) :
    AppellHumbertData.thetaNorm x.periodLattice v x.form (x.thetaCoord ϑ t) =
      AppellHumbertData.thetaNorm x.periodLattice v x.form ϑ := by
  set w : x.periodLattice.torsionPoints :=
    ⟨_, x.mem_torsionPoints_periodLattice (x.liftPoint_mem_dualTorsion t)⟩
  have hbw := x.mem_torsionPoints_periodLattice
    (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl (x.liftPoint_mem_dualTorsion t))
  have h (y : x.periodLattice.torsionPoints) :
      AppellHumbertData.thetaSize x.periodLattice v x.form (x.thetaCoord ϑ t) y =
        AppellHumbertData.thetaSize x.periodLattice v x.form ϑ (y + w) := by
    rw [thetaCoord_def, ← x.form_appellHumbertData (x.latticeOver_mono bot_le)]
    exact AppellHumbertData.thetaSize_normalizedTranslate _ _ _ w y hbw
  simp only [AppellHumbertData.thetaNorm_def, h]
  exact (Equiv.addRight w).iSup_comp (g := fun y ↦
    (AppellHumbertData.thetaSize x.periodLattice v x.form ϑ y : ENNReal))

/-- **Good reduction at the trivial valuation**: `(B, χ_D)` for `Λ_0` has good reduction at the
trivial valuation of `ℂ` with level `r`. -/
theorem hasGoodReduction_one :
    (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction 1
      D.paddedNorm := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  exact (x.isAmpleType_appellHumbertData _).hasGoodReduction_one D.one_lt_paddedNorm

variable {x} {ϑ : V → ℂ}

/-- **Integral normal generation of the theta coordinates.** Let `ϑ` be a theta function of
`(B, χ_D)` for `Λ_Λ`, and `v` a valuation of `ℂ`, with valuation ring `O`, at which `(B, χ_D)` for
`Λ_0` has good reduction with level `r`. For every `c ∈ T` and every `j`, the `O`-module spanned by
the products of `r ^ j` theta coordinates `θ_t` is the ball of `θ_c ^ r ^ j` for
`r ^ j • (B, χ_D)`. -/
theorem span_thetaCoord_pow_eq_thetaBall {v : Valuation ℂ ℝ≥0}
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (c : D.dualTorsion) (j : ℕ) :
    Submodule.span v.valuationSubring (Set.range (x.thetaCoord ϑ)) ^ D.paddedNorm ^ j =
      (D.paddedNorm ^ j • x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaBall
        v (x.thetaCoord ϑ c ^ D.paddedNorm ^ j) := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  have := x.discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  have := x.isZLattice_latticeOver D.lagrangian_le_dualTorsion
  have hϑ₀ := x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ
  have hθ := thetaCoord_mem_thetaSpace hϑ₀ c
  -- the `θ_t` span the ball of `θ_c`
  have h_span : Submodule.span v.valuationSubring (Set.range (x.thetaCoord ϑ)) =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaBall v
        (x.thetaCoord ϑ c) := by
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t ↦
      AppellHumbertData.mem_thetaBall.mpr ⟨thetaCoord_mem_thetaSpace hϑ₀ t, by simp⟩)) fun f hf ↦ ?_
    obtain ⟨N, hN, hNL⟩ := hG.exists_val_eq_one_nsmul_mem
    refine hG.toIsAmpleType.mem_of_mem_thetaBall hN hNL le_rfl rfl hθ hθ
      (AppellHumbertData.mem_thetaBall.mp hf).1 (fun a ha ↦ ?_) hf
    -- the translate of `θ_c` by `a = Q y ∈ Λ_T` is a multiple of `θ_{[y]_g + c}` by a root of unity
    rw [riemannForm_appellHumbertData, x.dualSubmodule_periodLattice] at ha
    obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp ha
    rw [twistedTranslate_thetaCoord hϑ₀ (s := ⟨_, hy⟩) rfl c]
    have hv (z : Circle) (k : ℕ) (hk : k ≠ 0) (hz : z ^ k = 1) : v (z : ℂ) = 1 :=
      v.map_eq_one_of_pow_eq_one hk (by rw [← Circle.coe_pow, hz, Circle.coe_one])
    have hcoef := hv _ _ (mul_pos two_pos Nat.card_pos).ne'
      (x.circleExp_pi_mul_riemannForm_pow_eq_one (periodPoint_mem_latticeOver.mpr hy))
    have hchar := hv _ _ Nat.card_pos.ne' (x.bicharacter_apply_pow_natCard_eq_one
      ⟨x.periodPoint y, periodPoint_mem_latticeOver.mpr hy⟩ c)
    have hmem := Submodule.smul_mem _
      (⟨_, (map_mul v _ _).trans_le (mul_le_one' hcoef.le hchar.le)⟩ :
        v.valuationSubring)
      (Submodule.subset_span ⟨⟨_, hy⟩ + c, rfl⟩ :
        x.thetaCoord ϑ (⟨_, hy⟩ + c) ∈ Submodule.span v.valuationSubring
          (Set.range (x.thetaCoord ϑ)))
    rwa [Subring.smul_def] at hmem
  -- `θ_c` is a theta function for `Λ_Λ ⊇ r⁻¹ Λ_0`, with the character twisted by `a_c`
  have hθΛ : x.thetaCoord ϑ c ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl +
      AppellHumbertData.ofAddChar ((x.appellHumbertData (x.latticeOver D.lagrangian)
        le_rfl).riemannChar (x.liftPoint c))).thetaSpace := by
    rw [thetaCoord_def, x.normalizedTranslate_appellHumbertData_of_le le_rfl
      (x.latticeOver_mono bot_le), AppellHumbertData.normalizedTranslate_apply]
    exact Submodule.smul_mem _ _ (AppellHumbertData.twistedTranslate_mem_thetaSpace hϑ _)
  rw [h_span]
  exact hG.thetaBall_pow_pow (fun u hu ↦ x.mem_latticeOver_lagrangian_of_nsmul_mem hu)
    (by simp) hθ hθΛ j

/-- **The forms of degree `r ^ j` fill the ball.** Under the hypotheses of
`TauCeti.PolarizedPeriodMap.span_thetaCoord_pow_eq_thetaBall`, the values `F (θ_t)_t` of the forms
`F` of degree `r ^ j` with coefficients in the valuation ring `O` of `v`, in variables indexed by
`T`, are the ball of `θ_c ^ r ^ j` for `r ^ j • (B, χ_D)`. -/
theorem map_homogeneousSubmodule_aeval_thetaCoord_eq_thetaBall {v : Valuation ℂ ℝ≥0}
    (hG : (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    (c : D.dualTorsion) (j : ℕ) :
    (MvPolynomial.homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)).map
        (MvPolynomial.aeval (x.thetaCoord ϑ)).toLinearMap =
      (D.paddedNorm ^ j • x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaBall
        v (x.thetaCoord ϑ c ^ D.paddedNorm ^ j) := by
  rw [map_homogeneousSubmodule_aeval_eq_span_range_pow, span_thetaCoord_pow_eq_thetaBall hG hϑ c j]

/-- **The theta coordinates have no common zero**: if `ϑ ≠ 0` is a theta function of `(B, χ_D)`
for `Λ_0`, then for every `z ∈ V` some `θ_t (z)` is nonzero. -/
theorem exists_thetaCoord_apply_ne_zero
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    (hϑ0 : ϑ ≠ 0) (z : V) : ∃ t, x.thetaCoord ϑ t z ≠ 0 := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  -- the `θ_t` span the theta functions for `Λ_0`, among them the theta coordinates `θ'_t` of a
  -- nonzero theta function `ϑ'` for `Λ_Λ`, so it suffices that some `θ'_t (z)` is nonzero
  obtain ⟨⟨ϑ', hϑ'⟩, hϑ'0, -⟩ :=
    finrank_eq_one_iff'.mp x.finrank_thetaSpace_appellHumbertData_lagrangian
  replace hϑ'0 : ϑ' ≠ 0 := by simpa using hϑ'0
  have hϑ'₀ := x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ'
  suffices h' : ∃ t, x.thetaCoord ϑ' t z ≠ 0 by
    obtain ⟨t, ht⟩ := h'
    by_contra! h
    have hle : Submodule.span ℂ (Set.range (x.thetaCoord ϑ)) ≤
        LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : V ↦ ℂ) z) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s ↦ LinearMap.mem_ker.mpr (h s))
    rw [span_thetaCoord_eq_thetaSpace hϑ hϑ0] at hle
    exact ht (LinearMap.mem_ker.mp (hle (thetaCoord_mem_thetaSpace hϑ'₀ t)))
  by_contra! h
  -- some theta function `f` of `r • (B, χ_D)` for `Λ_0` does not vanish at `z`
  have hD := x.isPositive_appellHumbertData (x.latticeOver_mono (bot_le (a := D.lagrangian)))
  obtain ⟨f, hf, hfz⟩ := hD.exists_mem_thetaSpace_nsmul_apply_ne_zero (n := D.paddedNorm)
    D.one_lt_paddedNorm z
  -- at the trivial valuation `f` lies in the ball of `θ'_0 ^ r`, which is spanned by forms of
  -- degree `r` in the `θ'_t`
  have hθ0 : x.thetaCoord ϑ' 0 ^ D.paddedNorm ≠ 0 :=
    pow_ne_zero _ (thetaCoord_ne_zero hϑ'0 0)
  have hθc : Continuous (x.thetaCoord ϑ' 0 ^ D.paddedNorm) :=
    (AppellHumbertData.differentiable_of_mem_thetaSpace (AppellHumbertData.pow_mem_thetaSpace_nsmul
      (thetaCoord_mem_thetaSpace hϑ'₀ 0) _)).continuous
  have hball := (AppellHumbertData.mem_thetaBall_one hθc hθ0).mpr hf
  have hspan := span_thetaCoord_pow_eq_thetaBall x.hasGoodReduction_one hϑ' 0 1
  simp only [pow_one] at hspan
  rw [← hspan] at hball
  -- evaluation at `z` kills the `θ'_t`, hence the forms of positive degree in them
  set ev := (Pi.evalAlgHom (1 : Valuation ℂ ℝ≥0).valuationSubring (fun _ : V ↦ ℂ) z).toLinearMap
  have h_eval : ev f ∈ (Submodule.span (1 : Valuation ℂ ℝ≥0).valuationSubring
      (Set.range (x.thetaCoord ϑ'))).map ev ^ D.paddedNorm := by
    rw [← Submodule.map_pow]
    exact Submodule.mem_map_of_mem hball
  rw [Submodule.map_span, ← Set.range_comp] at h_eval
  simp only [Function.comp_def, ev, AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply, h,
    Set.range_const, Submodule.span_singleton_eq_bot.mpr rfl,
    Submodule.bot_pow D.paddedNorm_ne_zero,
    Submodule.mem_bot] at h_eval
  exact hfz h_eval

end TauCeti.PolarizedPeriodMap
