/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Topology
public import TauCeti.NumberTheory.Padics.Measure.Clopen.Basic
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
public import TauCeti.NumberTheory.Padics.MirabolicPsiModule.ClopenQp
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.QuotientTower

/-!
# Measures on `ℤ_p` as a `(P(ℤ_p), φ, ψ)`-module

The mirabolic group `P(ℤ_p) = ℤ_p ⋊ ℤ_pˣ`, realised as `TauCeti.AffineGroup ℤ_[p]`, acts on
`ℤ_p` by the affine maps `x ↦ b + a x`, hence on measures on `ℤ_p` by pushforward. Together with
the operator `ψ` (restriction to `pℤ_p` followed by `p x ↦ x`), this makes the measures on `ℤ_p`
a `(P(ℤ_p), ψ)`-module: pushing forward along `x ↦ p b + a x` and then applying `ψ` is the same
as applying `ψ` and then pushing forward along `x ↦ b + a x`. This is the basic example of
Colmez's construction `M ⊠ ℚ_p`, which for this module plays the role of the measures on `ℚ_p`:
the Dirac measure at `x ∈ ℚ_p` has coordinates the Dirac measures at `p^n x` (or `0` when
`p^n x ∉ ℤ_p`), and `P(ℚ_p)` acts on these through its affine action on `ℚ_p`.

With `φ` the pushforward along `x ↦ p x`, measures satisfy Colmez's additional laws: `φ` is
twisted-equivariant, `ψ φ = id`, `ψ u(b) φ = 0` for units `b` (a translate of `pℤ_p` by a unit
misses `pℤ_p`), and the restrictions `u(i) φ ψ u(-i)` to the residue classes modulo `p` sum to the
identity. So measures form a `(P(ℤ_p), φ, ψ)`-module, whose abstract restriction
`Res_{a + pⁿℤ_p} = u(a) φⁿ ψⁿ u(-a)` is the restriction of measures to the residue class
`a + pⁿℤ_p`.

## Main definitions

* `AbstractMeasure.affineRep`: the representation of `P(ℤ_p)` on measures by pushforward.
* `AbstractMeasure.mirabolicPsiModule`: measures on `ℤ_p` as a `(P(ℤ_p), ψ)`-module.
* `AbstractMeasure.mirabolicPhiPsiModule`: measures on `ℤ_p` as a `(P(ℤ_p), φ, ψ)`-module.
* `AbstractMeasure.diracQp`: the Dirac measure at a point of `ℚ_p`, as an element of
  `D(ℤ_p) ⊠ ℚ_p`.

## Main results

* `AbstractMeasure.psiMeasure_comp_affineRep`: `ψ ∘ (p b, a) = (b, a) ∘ ψ` on measures.
* `AbstractMeasure.phiMeasure_comp_affineRep`: `φ ∘ (b, a) = (p b, a) ∘ φ` on measures.
* `AbstractMeasure.sum_affineRep_comp_phiMeasure_comp_psiMeasure_comp_affineRep`: the residue
  classes modulo `p` partition the identity, `∑_{i < p} u(i) φ ψ u(-i) = id`.
* `AbstractMeasure.resBall_mirabolicPhiPsiModule`: `Res_{a + pⁿℤ_p}` is restriction of measures
  to the residue class of `a` modulo `pⁿ`.
* `TopologicalSpace.Clopens.resClopen_mirabolicPhiPsiModule`: for a clopen subset `U` of `ℤ_p`, the
  abstract `Res_U` is restriction of measures to `U`, extended by zero.
* `TopologicalSpace.Clopens.resQp_diracQp`: for a clopen subset `U` of `ℚ_p`, `Res_U` keeps the
  Dirac measure at `x` if `x ∈ U`, and kills it otherwise.
* `AbstractMeasure.boxtimesRep_diracQp`: `g ∈ P(ℚ_p)` sends the Dirac measure at `x` to the
  Dirac measure at `g • x`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  Introduction §5, §I.3.3 and §I.3.4.
-/

public noncomputable section

open ContinuousMap TauCeti
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

variable (p R) in
/-- The representation of `P(ℤ_p)` on measures on `ℤ_p` by pushforward along the affine maps
`x ↦ b + a x`. -/
def affineRep : Representation R (AffineGroup ℤ_[p]) D(ℤ_[p], R) where
  toFun g := map (g.toContinuousMap)
  map_one' := by
    ext μ f
    simp only [map_apply, one_apply_eq_self]
    congr 1
    ext x
    simp
  map_mul' g h := by
    ext μ f
    simp only [map_apply, mul_apply_eq_comp]
    congr 1
    ext x
    simp [mul_smul]

/-- `(b, a) ∈ P(ℤ_p)` sends `μ` to its pushforward along `x ↦ b + a x`. -/
theorem affineRep_apply (g : AffineGroup ℤ_[p]) (μ : D(ℤ_[p], R)) :
    affineRep p R g μ = map (g.toContinuousMap) μ :=
  (rfl)

/-- `(b, a) ∈ P(ℤ_p)` sends the Dirac measure at `x` to the Dirac measure at `b + a x`. -/
@[simp]
theorem affineRep_dirac (g : AffineGroup ℤ_[p]) (x : ℤ_[p]) :
    affineRep p R g (dirac R x) = dirac R (g • x) := by
  rw [affineRep_apply, map_dirac, AffineGroup.toContinuousMap_apply]

local instance : ContinuousMul C(ℤ_[p], R) :=
  ContinuousMap.instContinuousMulOfLocallyCompactSpace

/-- **`ψ ∘ (p b, a) = (b, a) ∘ ψ` on measures**: restricting the pushforward along
`x ↦ p b + a x` to `pℤ_p` and transporting by `p x ↦ x` is the pushforward along `x ↦ b + a x`
of `ψ μ`. -/
theorem psiMeasure_comp_affineRep (b : ℤ_[p]) (a : ℤ_[p]ˣ) :
    psiMeasure ∘ₗ affineRep p R ⟨.ofAdd ((p : ℤ_[p]) * b), a⟩ =
      affineRep p R ⟨.ofAdd b, a⟩ ∘ₗ psiMeasure := by
  ext μ f
  simp only [LinearMap.comp_apply, psiMeasure_apply, affineRep_apply, map_apply]
  congr 1
  ext x
  simp only [_root_.mul_apply, comp_apply, AffineGroup.toContinuousMap_apply,
    AffineGroup.smul_def, toAdd_ofAdd]
  by_cases hx : (p : ℤ_[p]) ∣ x
  · obtain ⟨y, rfl⟩ := hx
    have hy : (p : ℤ_[p]) * b + a * (p * y) = p * (b + a * y) := by ring
    rw [hy, pMultiplesIndicator_eq_one (dvd_mul_right _ _),
      pMultiplesIndicator_eq_one (dvd_mul_right _ _), PadicInt.divideByP_mul,
      PadicInt.divideByP_mul]
  · have hx' : ¬(p : ℤ_[p]) ∣ (p : ℤ_[p]) * b + a * x := fun h ↦
      hx ((Units.dvd_mul_left (u := a)).mp ((dvd_add_right (dvd_mul_right _ b)).mp h))
    rw [pMultiplesIndicator_eq_zero hx, pMultiplesIndicator_eq_zero hx', zero_mul, zero_mul]

variable (p R) in
/-- Measures on `ℤ_p`, with the affine pushforward action of `P(ℤ_p)` and the operator `ψ`, form
a `(P(ℤ_p), ψ)`-module. -/
@[expose] def mirabolicPsiModule : MirabolicPsiModule p R D(ℤ_[p], R) where
  ρ := affineRep p R
  ψ := psiMeasure
  ψ_comp_ρ := psiMeasure_comp_affineRep

@[simp]
theorem mirabolicPsiModule_ρ : (mirabolicPsiModule p R).ρ = affineRep p R :=
  (rfl)

@[simp]
theorem mirabolicPsiModule_ψ : (mirabolicPsiModule p R).ψ = psiMeasure :=
  (rfl)

/-! ### Measures on `ℤ_p` as a `(P(ℤ_p), φ, ψ)`-module -/

/-- **`φ ∘ (b, a) = (p b, a) ∘ φ` on measures**: `x ↦ p (b + a x)` is `x ↦ p b + a (p x)`. -/
theorem phiMeasure_comp_affineRep (b : ℤ_[p]) (a : ℤ_[p]ˣ) :
    phiMeasure ∘ₗ affineRep p R ⟨.ofAdd b, a⟩ =
      affineRep p R ⟨.ofAdd ((p : ℤ_[p]) * b), a⟩ ∘ₗ phiMeasure := by
  ext μ f
  simp only [LinearMap.comp_apply, phiMeasure_apply, affineRep_apply, map_apply]
  congr 1
  ext x
  simp only [comp_apply, AffineGroup.toContinuousMap_apply, AffineGroup.smul_def, toAdd_ofAdd,
    ContinuousMap.coe_mulLeft]
  ring_nf

/-- **`ψ u(b) φ = 0` on measures for a unit `b`**: the translate by `b` of a measure supported on
`pℤ_p` is supported on `b + pℤ_p`, which does not meet `pℤ_p`. -/
theorem psiMeasure_comp_affineRep_comp_phiMeasure_of_isUnit (b : ℤ_[p]ˣ) :
    psiMeasure ∘ₗ affineRep p R ⟨.ofAdd (b : ℤ_[p]), 1⟩ ∘ₗ phiMeasure = 0 := by
  ext μ : 1
  -- The pullback of the indicator of `pℤ_p` along `x ↦ b + p x` vanishes.
  have hind : (pMultiplesIndicator p R).comp
      ((AffineGroup.toContinuousMap ⟨.ofAdd (b : ℤ_[p]), 1⟩).comp
        (ContinuousMap.mulLeft (p : ℤ_[p]))) = 0 := by
    ext x
    have hx : ¬(p : ℤ_[p]) ∣ (b : ℤ_[p]) + (p : ℤ_[p]) * x := fun h ↦
      PadicInt.not_isUnit_iff_dvd.mpr ((dvd_add_left (dvd_mul_right _ _)).mp h) b.isUnit
    simp [AffineGroup.toContinuousMap_apply, AffineGroup.smul_def, pMultiplesIndicator_eq_zero hx]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    psiMeasure_eq_zero_iff_restrictMultiples_eq_zero, affineRep_apply, phiMeasure_eq_map, map_map,
    restrictMultiples_eq_weight, ← map_weight, hind, weight_zero, map_zero]

/-- The unipotent element `u(a)` acts on measures by pushforward along `x ↦ x + a`. -/
theorem affineRep_ofAdd_one (a : ℤ_[p]) (μ : D(ℤ_[p], R)) :
    affineRep p R ⟨.ofAdd a, 1⟩ μ = map (ContinuousMap.addRight a) μ := by
  have h : (AffineGroup.toContinuousMap ⟨.ofAdd a, 1⟩ : C(ℤ_[p], ℤ_[p])) =
      ContinuousMap.addRight a := by
    ext x
    simp [AffineGroup.toContinuousMap_apply, AffineGroup.smul_def, add_comm]
  rw [affineRep_apply, h]

/-- Conjugating restriction to `pⁿℤ_p` by `u(a)` gives restriction to `a + pⁿℤ_p`. -/
private theorem affineRep_restrictResidue_zero_affineRep (n : ℕ) (a : ℤ_[p]) (μ : D(ℤ_[p], R)) :
    affineRep p R ⟨.ofAdd a, 1⟩ (restrictResidue n 0 (affineRep p R ⟨.ofAdd (-a), 1⟩ μ)) =
      restrictResidue n (PadicInt.toZModPow n a) μ := by
  rw [affineRep_ofAdd_one, ← restrictResidue_map_addRight, zero_add, ← affineRep_ofAdd_one,
    ← mul_apply_eq_comp (affineRep p R ⟨.ofAdd a, 1⟩) (affineRep p R ⟨.ofAdd (-a), 1⟩), ← map_mul,
    show (⟨.ofAdd a, 1⟩ * ⟨.ofAdd (-a), 1⟩ : AffineGroup ℤ_[p]) = 1 by ext <;> simp, map_one,
    one_apply_eq_self]

/-- **The residue classes modulo `p` partition the identity on measures**:
`∑_{i < p} u(i) φ ψ u(-i) = id`. -/
theorem sum_affineRep_comp_phiMeasure_comp_psiMeasure_comp_affineRep :
    ∑ i ∈ Finset.range p, affineRep p R ⟨.ofAdd (i : ℤ_[p]), 1⟩ ∘ₗ phiMeasure ∘ₗ psiMeasure ∘ₗ
      affineRep p R ⟨.ofAdd (-(i : ℤ_[p])), 1⟩ = LinearMap.id := by
  ext μ : 1
  have hterm (i : ℕ) : (affineRep p R ⟨.ofAdd (i : ℤ_[p]), 1⟩ ∘ₗ phiMeasure ∘ₗ psiMeasure ∘ₗ
      affineRep p R ⟨.ofAdd (-(i : ℤ_[p])), 1⟩) μ = restrictResidue 1 (i : ZMod (p ^ 1)) μ := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← pow_one phiMeasure,
      ← pow_one psiMeasure, phiMeasure_pow_psiMeasure_pow,
      affineRep_restrictResidue_zero_affineRep, map_natCast]
  rw [LinearMap.sum_apply, LinearMap.id_apply, Finset.sum_congr rfl fun i _ ↦ hterm i,
    show Finset.range p = Finset.range (p ^ 1) by rw [pow_one],
    ← ZMod.sum_val_eq_sum_range fun i ↦ restrictResidue 1 (i : ZMod (p ^ 1)) μ]
  simp only [ZMod.natCast_zmod_val, sum_restrictResidue]

-- Exposed so that, in importing modules, its parent `(P(ℤ_p), ψ)`-module unfolds to
-- `mirabolicPsiModule p R`, the module whose `M ⊠ ℚ_p` contains `diracQp` (defined below).
variable (p R) in
/-- Measures on `ℤ_p`, with the affine pushforward action of `P(ℤ_p)` and the operators `φ` and
`ψ`, form a `(P(ℤ_p), φ, ψ)`-module. -/
@[expose] def mirabolicPhiPsiModule : MirabolicPhiPsiModule p R D(ℤ_[p], R) where
  toMirabolicPsiModule := mirabolicPsiModule p R
  φ := phiMeasure
  φ_comp_ρ := phiMeasure_comp_affineRep
  ψ_comp_φ := psiMeasure_comp_phiMeasure
  ψ_comp_ρ_comp_φ_of_isUnit := psiMeasure_comp_affineRep_comp_phiMeasure_of_isUnit
  sum_ρ_comp_φ_comp_ψ_comp_ρ := sum_affineRep_comp_phiMeasure_comp_psiMeasure_comp_affineRep

@[simp]
theorem mirabolicPhiPsiModule_toMirabolicPsiModule :
    (mirabolicPhiPsiModule p R).toMirabolicPsiModule = mirabolicPsiModule p R :=
  (rfl)

@[simp]
theorem mirabolicPhiPsiModule_φ : (mirabolicPhiPsiModule p R).φ = phiMeasure :=
  (rfl)

/-- **On measures, `Res_{a + pⁿℤ_p}` is restriction to the residue class of `a` modulo `pⁿ`.** -/
@[simp]
theorem resBall_mirabolicPhiPsiModule (n : ℕ) (a : ℤ_[p]) :
    (mirabolicPhiPsiModule p R).resBall n a = restrictResidue n (PadicInt.toZModPow n a) := by
  ext μ : 1
  rw [MirabolicPhiPsiModule.resBall_apply, mirabolicPhiPsiModule_φ,
    mirabolicPhiPsiModule_toMirabolicPsiModule, mirabolicPsiModule_ψ, mirabolicPsiModule_ρ,
    phiMeasure_pow_psiMeasure_pow, affineRep_restrictResidue_zero_affineRep]

/-- **On measures, `Res_U` is restriction of measures to the clopen subset `U` of `ℤ_p`**,
extended by zero to `ℤ_p`. -/
theorem _root_.TopologicalSpace.Clopens.resClopen_mirabolicPhiPsiModule
    (U : TopologicalSpace.Clopens ℤ_[p]) (μ : D(ℤ_[p], R)) :
    (mirabolicPhiPsiModule p R).resClopen U μ =
      map (subtypeVal (U : Set ℤ_[p])) (restrictClopen U μ) := by
  classical
  obtain ⟨n, hn⟩ := U.exists_forall_mem_of_toZModPow_eq
  have hU := hn n le_rfl
  -- It suffices to compare the two sides on measures supported on a residue class of depth `n`.
  refine LinearMap.congr_fun ((mirabolicPhiPsiModule p R).linearMap_ext_resBall n
    (g := map (subtypeVal (U : Set ℤ_[p])) ∘ₗ restrictClopen U) fun a ν ↦ ?_) μ
  rw [MirabolicPhiPsiModule.resClopen_resBall_apply _ fun b hb ↦ ⟨hU b a hb, hU a b hb.symm⟩,
    resBall_mirabolicPhiPsiModule]
  ext f
  rw [LinearMap.comp_apply, map_subtype_restrictClopen_apply, restrictResidue_apply]
  have hind : fiberIndicator (R := R) ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
        (PadicInt.toZModPow n a) * ((LocallyConstant.charFn R U.isClopen : C(ℤ_[p], R)) * f) =
      if a ∈ U then fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
        (PadicInt.toZModPow n a) * f else 0 := by
    ext x
    have hx (h : PadicInt.toZModPow n x = PadicInt.toZModPow n a) : x ∈ U ↔ a ∈ U :=
      ⟨hU _ _ h, hU _ _ h.symm⟩
    by_cases h : PadicInt.toZModPow n x = PadicInt.toZModPow n a <;> by_cases ha : a ∈ U <;>
      simp [fiberIndicator_apply, LocallyConstant.charFn, h, ha, hx]
  rw [hind]
  split_ifs
  · rw [restrictResidue_apply]
  · rw [map_zero, ← coe_toCLMEquiv, map_zero, _root_.zero_apply]

open scoped Classical in
/-- Restriction to `U` keeps the Dirac measure at `x ∈ ℤ_p` if `x ∈ U`, and kills it otherwise. -/
@[simp]
theorem _root_.TopologicalSpace.Clopens.resClopen_dirac (U : TopologicalSpace.Clopens ℤ_[p])
    (x : ℤ_[p]) :
    (mirabolicPhiPsiModule p R).resClopen U (dirac R x) = if x ∈ U then dirac R x else 0 := by
  rw [U.resClopen_mirabolicPhiPsiModule]
  split_ifs with hx
  · rw [restrictClopen_dirac_mem U hx, map_dirac, subtypeVal_apply]
  · rw [restrictClopen_dirac_not_mem U hx, map_zero]

/-! ### Dirac measures on `ℚ_p` -/

variable (R) in
/-- The coordinates of the Dirac measure at `x ∈ ℚ_p`: the `n`-th is the Dirac measure at
`p^n x` if `p^n x ∈ ℤ_p`, and `0` otherwise. -/
private def diracSeq (x : ℚ_[p]) (n : ℕ) : D(ℤ_[p], R) :=
  if h : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 then dirac R (Padic.lift _ h) else 0

private theorem diracSeq_of_norm_le_one {x : ℚ_[p]} {n : ℕ} (h : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1) :
    diracSeq R x n = dirac R (Padic.lift _ h) := by
  rw [diracSeq, dite_eq_left_of_eq_true (eq_true h)]

private theorem diracSeq_of_not_norm_le_one {x : ℚ_[p]} {n : ℕ} (h : ¬‖(p : ℚ_[p]) ^ n * x‖ ≤ 1) :
    diracSeq R x n = 0 := by
  rw [diracSeq, dite_eq_right_of_eq_false (eq_false h)]

private theorem diracSeq_mem_boxtimesQp (x : ℚ_[p]) :
    diracSeq R x ∈ (mirabolicPsiModule p R).boxtimesQp := by
  refine (MirabolicPsiModule.mem_boxtimesQp _).mpr fun n ↦ ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hnorm : ‖(p : ℚ_[p]) ^ (n + 1) * x‖ = (p : ℝ)⁻¹ * ‖(p : ℚ_[p]) ^ n * x‖ := by
    rw [pow_succ', mul_assoc, norm_mul, Padic.norm_p]
  rw [mirabolicPsiModule_ψ]
  by_cases h0 : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1
  · have h1 : ‖(p : ℚ_[p]) ^ (n + 1) * x‖ ≤ 1 := by
      rw [hnorm]
      calc (p : ℝ)⁻¹ * ‖(p : ℚ_[p]) ^ n * x‖ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
        _ ≤ 1 := by
          rw [mul_one]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
    have hpn : Padic.lift _ h1 = (p : ℤ_[p]) * Padic.lift _ h0 :=
      PadicInt.ext (by simp [pow_succ', mul_assoc])
    rw [diracSeq_of_norm_le_one h1, diracSeq_of_norm_le_one h0, hpn, psiMeasure_dirac_mul]
  · rw [diracSeq_of_not_norm_le_one h0]
    by_cases h1 : ‖(p : ℚ_[p]) ^ (n + 1) * x‖ ≤ 1
    · rw [diracSeq_of_norm_le_one h1, psiMeasure_dirac_of_not_dvd]
      rintro ⟨y, hy⟩
      refine h0 ?_
      have hy' : (p : ℚ_[p]) ^ n * x = y := by
        have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hy
        simp only [PadicInt.coe_lift, PadicInt.coe_mul, PadicInt.coe_natCast, pow_succ',
          mul_assoc] at this
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp) this
      rw [hy']
      exact PadicInt.norm_le_one y
    · rw [diracSeq_of_not_norm_le_one h1, map_zero]

variable (R) in
/-- The Dirac measure at `x ∈ ℚ_p`, as an element of `D(ℤ_p) ⊠ ℚ_p`. -/
def diracQp (x : ℚ_[p]) : (mirabolicPsiModule p R).boxtimesQp :=
  ⟨diracSeq R x, diracSeq_mem_boxtimesQp x⟩

/-- If `p^n x ∈ ℤ_p`, the `n`-th coordinate of the Dirac measure at `x ∈ ℚ_p` is the Dirac
measure at `p^n x ∈ ℤ_p`. -/
theorem coe_diracQp_of_norm_le_one {x : ℚ_[p]} {n : ℕ} (h : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1) :
    (diracQp R x : ℕ → D(ℤ_[p], R)) n = dirac R (Padic.lift _ h) :=
  diracSeq_of_norm_le_one h

/-- If `p^n x ∉ ℤ_p`, the `n`-th coordinate of the Dirac measure at `x ∈ ℚ_p` vanishes. -/
theorem coe_diracQp_of_not_norm_le_one {x : ℚ_[p]} {n : ℕ} (h : ¬‖(p : ℚ_[p]) ^ n * x‖ ≤ 1) :
    (diracQp R x : ℕ → D(ℤ_[p], R)) n = 0 :=
  diracSeq_of_not_norm_le_one h

/-- **`P(ℚ_p)` acts on Dirac measures through its affine action on `ℚ_p`**: `(a b; 0 1)` sends
the Dirac measure at `x` to the Dirac measure at `a x + b`. -/
theorem boxtimesRep_diracQp (g : AffineGroup ℚ_[p]) (x : ℚ_[p]) :
    (mirabolicPsiModule p R).boxtimesRep g (diracQp R x) = diracQp R (g • x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨m, l, h, hnm, hh⟩ := AffineGroup.exists_map_eq_padicPhi_pow_mul_mul_inv_pow g n
  rw [MirabolicPsiModule.boxtimesRep_apply_coe _ _ hnm hh,
    ← MirabolicPsiModule.ψ_pow_sub_boxtimesQp_coe (diracQp R (g • x)) hnm]
  congr 1
  -- `h` sends `p^l x` to `p^m (g x)`.
  have hsmul : AffineGroup.map PadicInt.Coe.ringHom h • ((p : ℚ_[p]) ^ l * x) =
      (p : ℚ_[p]) ^ m * (g • x) := by
    rw [hh, ← AffineGroup.padicPhi_pow_smul, ← AffineGroup.padicPhi_pow_smul, mul_smul,
      mul_smul, inv_smul_smul]
  have hiff := AffineGroup.norm_map_smul_le_one_iff h ((p : ℚ_[p]) ^ l * x)
  rw [hsmul] at hiff
  rw [mirabolicPsiModule_ρ]
  by_cases hl : ‖(p : ℚ_[p]) ^ l * x‖ ≤ 1
  · rw [coe_diracQp_of_norm_le_one hl, coe_diracQp_of_norm_le_one (hiff.mpr hl),
      affineRep_dirac]
    congr 1
    refine PadicInt.ext ?_
    simpa [AffineGroup.smul_def] using hsmul
  · rw [coe_diracQp_of_not_norm_le_one hl,
      coe_diracQp_of_not_norm_le_one (fun h' ↦ hl (hiff.mp h')), map_zero]

open scoped Classical in
/-- **`Res_U` on Dirac measures on `ℚ_p`**: restriction to `U` keeps the Dirac measure at `x` if
`x ∈ U`, and kills it otherwise. -/
@[simp]
theorem _root_.TopologicalSpace.Clopens.resQp_diracQp (U : TopologicalSpace.Clopens ℚ_[p])
    (x : ℚ_[p]) :
    (mirabolicPhiPsiModule p R).resQp U (diracQp R x) = if x ∈ U then diracQp R x else 0 := by
  refine Subtype.ext (funext fun n ↦ ?_)
  have hp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ((mirabolicPhiPsiModule p R).coe_resQp_apply U (diracQp R x) n).trans ?_
  by_cases hn : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1
  · have hx : Padic.lift _ hn ∈ U.padicIntTrace n ↔ x ∈ U := by
      rw [TopologicalSpace.Clopens.mem_padicIntTrace, PadicInt.coe_lift, inv_mul_cancel_left₀ hp]
    rw [coe_diracQp_of_norm_le_one hn, TopologicalSpace.Clopens.resClopen_dirac]
    simp only [hx]
    split_ifs
    · rw [coe_diracQp_of_norm_le_one hn]
    · simp only [Submodule.coe_zero, Pi.zero_apply]
  · rw [coe_diracQp_of_not_norm_le_one hn, map_zero]
    split_ifs
    · rw [coe_diracQp_of_not_norm_le_one hn]
    · simp only [Submodule.coe_zero, Pi.zero_apply]

end AbstractMeasure
