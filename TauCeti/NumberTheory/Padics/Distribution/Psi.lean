/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Dilation
public import TauCeti.NumberTheory.Padics.Distribution.Residue
public import TauCeti.NumberTheory.Padics.Measure.PhiPsi
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# The operator `ψ` on locally analytic distributions on `ℤ_p`

The operator `ψ` restricts a locally analytic distribution `μ` on `ℤ_p` to `pℤ_p` and transports
it back along `p x ↦ x`:

`(ψ μ)(f) = μ(x ↦ if p ∣ x then f (x / p) else 0)`.

It is the transpose of the operator on locally analytic functions sending `f` to the function
`x ↦ f (x / p)` on `pℤ_p`, extended by zero to `ℤ_p`. On the analytic stages this operator is a
relabelling of coefficients: the disc `a + pʰℤ_p` of level `h` is carried by `x ↦ p x` onto the
disc of the class `p a` of level `h + 1`, with the same disc coordinate, since
`p (a.val + pʰ w) = p a.val + p ^ (h + 1) w`. So the coefficient vector of the new function is
`c(p a, n) = c(a, n)` on the discs of the classes divisible by `p`, and zero on the others
(`TauCeti.AnalyticStage.compDivP`). It does not increase norms, and it commutes with
re-expansion, so it induces `TauCeti.LocallyAnalytic.compDivP` on the locally analytic functions.

With the Frobenius operator `φ = p_*` of `TauCeti.NumberTheory.Padics.Distribution.Dilation`,
`ψ` gives the Cartier decomposition of distributions: `ψ φ = 1`, `φ ψ` is the restriction to
`pℤ_p`, and `1 - φ ψ` is the restriction to `ℤ_pˣ`, the sum of the restrictions to the nonzero
residue classes modulo `p`. Thus `ψ μ = 0` exactly when `μ` is supported on `ℤ_pˣ`. On Amice
transforms, `A_{ψ μ}((1 + T) ^ p - 1)` is the Amice transform of the restriction of `μ` to
`pℤ_p`. These identities are proved on coefficient vectors, so no torsion-freeness of the
coefficients is needed. On the distribution of a measure, `ψ` is the operator
`AbstractMeasure.psiMeasure` of `TauCeti.NumberTheory.Padics.Measure.PhiPsi`.

## Main definitions

* `TauCeti.AnalyticStage.compDivP S`: the operator `LA_h(E) →L[S] LA_{h+1}(E)` sending `f` to
  `x ↦ f (x / p)` on `pℤ_p`, extended by zero.
* `TauCeti.LocallyAnalytic.compDivP S`: the same operator on locally analytic functions.
* `TauCeti.LocallyAnalyticDistribution.psi p K`: the operator `ψ` on locally analytic
  distributions.

## Main results

* `TauCeti.LocallyAnalytic.eval_compDivP_mul`, `TauCeti.LocallyAnalytic.eval_compDivP_of_not_dvd`:
  the values of `compDivP f` at `p x` and off `pℤ_p`.
* `TauCeti.LocallyAnalytic.compMulLeft_compDivP`,
  `TauCeti.LocallyAnalytic.compDivP_compMulLeft`: composing with `x ↦ p x` in either order.
* `TauCeti.LocallyAnalyticDistribution.stageSeminorm_psi_le`: `ψ` bounds the stage seminorm of
  level `h` by the stage seminorm of level `h + 1`.
* `TauCeti.LocallyAnalyticDistribution.psi_phi`: `ψ φ = 1`.
* `TauCeti.LocallyAnalyticDistribution.phi_psi`: `φ ψ` is the restriction to `pℤ_p`.
* `TauCeti.LocallyAnalyticDistribution.sub_phi_psi`: `μ - φ ψ μ` is the restriction of `μ` to
  `ℤ_pˣ`.
* `TauCeti.LocallyAnalyticDistribution.psi_eq_zero_iff`: `ψ μ = 0` exactly when the restriction
  of `μ` to `pℤ_p` vanishes.
* `TauCeti.LocallyAnalyticDistribution.subst_amiceTransform_psi`: the Amice transform of `ψ μ`
  composed with `(1 + T) ^ p - 1` is the Amice transform of the restriction of `μ` to `pℤ_p`.
* `TauCeti.LocallyAnalyticDistribution.psi_ofMeasure`: compatibility with `ψ` on measures.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.4.5.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3.5.5.
-/

public section

open ZeroAtInftyContinuousMap

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace AnalyticStage

/-! ### The operator on an analytic stage -/

section Stage

variable {h : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- The class `p a` of level `h + 1` of a class `a` of level `h` has natural representative
`p a.val`. -/
private theorem val_natCast_mul_val (a : ZMod (p ^ h)) :
    ((p * a.val : ℕ) : ZMod (p ^ (h + 1))).val = p * a.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hp.out.pos

/-- The coefficient vector of `x ↦ f (x / p)` on `pℤ_p`, extended by zero, for `f` analytic on the
discs of level `h`. The map `x ↦ p x` carries the disc of `a` of level `h` onto the disc of the
class `b` of level `h + 1` with `b.val = p a.val`, with the same disc coordinate, so the
coefficients on the disc of `b` are those of `f` on the disc of `a`; on the discs of the classes not
divisible by `p` they are zero. -/
noncomputable def compDivP : AnalyticStage p h E →L[S] AnalyticStage p (h + 1) E :=
  indicatorCLM S (Prod.fst ⁻¹' {b : ZMod (p ^ (h + 1)) | p ∣ b.val}) ∘L
    reexpandMap S (fun b ↦ ((b.val / p : ℕ) : ZMod (p ^ h))) (fun _ ↦ 0) fun _ ↦ 1

/-- The coefficients of `compDivP S c` on the disc of `b` are those of `c` on the disc of the class
of `b.val / p` when `p` divides `b.val`, and zero otherwise. -/
theorem compDivP_apply (c : AnalyticStage p h E) (b : ZMod (p ^ (h + 1))) (j : ℕ) :
    compDivP S c (b, j) = if p ∣ b.val then c (((b.val / p : ℕ) : ZMod (p ^ h)), j) else 0 := by
  by_cases hb : p ∣ b.val <;> simp [compDivP, coe_indicatorCLM, hb]

/-- On the disc of the class `p a`, the coefficients of `compDivP S c` are those of `c` on the disc
of `a`. -/
theorem compDivP_apply_natCast_mul_val (c : AnalyticStage p h E) (a : ZMod (p ^ h)) (j : ℕ) :
    compDivP S c (((p * a.val : ℕ) : ZMod (p ^ (h + 1))), j) = c (a, j) := by
  rw [compDivP_apply, val_natCast_mul_val, ite_eq_left (dvd_mul_right p _),
    Nat.mul_div_cancel_left _ hp.out.pos, ZMod.natCast_zmod_val]

/-- `compDivP` does not increase norms. -/
theorem norm_compDivP_le (c : AnalyticStage p h E) : ‖compDivP S c‖ ≤ ‖c‖ :=
  (norm_indicatorCLM_apply_le _ _).trans (norm_reexpandMap_le S _ _ _ c)

/-- `compDivP` has operator norm at most `1`. -/
theorem opNorm_compDivP_le_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℤ_[p] 𝕜 E] : ‖compDivP (p := p) (h := h) (E := E) 𝕜‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    simpa using norm_compDivP_le 𝕜 c

/-- `compDivP S c` takes the value `f x` at `p x`, where `f` is the function of `c`. -/
@[simp]
theorem eval_compDivP_mul (c : AnalyticStage p h E) (x : ℤ_[p]) :
    eval S (compDivP S c) ((p : ℤ_[p]) * x) = eval S c x := by
  obtain ⟨⟨a, w⟩, rfl⟩ := (PadicInt.discHomeomorph p h).surjective x
  have hx : (p : ℤ_[p]) * ((a.val : ℤ_[p]) + (p : ℤ_[p]) ^ h * w) =
      (((p * a.val : ℕ) : ZMod (p ^ (h + 1))).val : ℤ_[p]) + (p : ℤ_[p]) ^ (h + 1) * w := by
    rw [val_natCast_mul_val]
    push_cast
    ring
  rw [PadicInt.discHomeomorph_apply, hx, eval_natCast_val_add_mul, eval_natCast_val_add_mul]
  simp only [compDivP_apply_natCast_mul_val]

/-- `compDivP S c` vanishes off `pℤ_p`. -/
theorem eval_compDivP_of_not_dvd (c : AnalyticStage p h E) {x : ℤ_[p]}
    (hx : ¬(p : ℤ_[p]) ∣ x) : eval S (compDivP S c) x = 0 := by
  obtain ⟨⟨b, w⟩, rfl⟩ := (PadicInt.discHomeomorph p (h + 1)).surjective x
  rw [PadicInt.discHomeomorph_apply] at hx ⊢
  have hb : ¬p ∣ b.val := fun hb ↦ hx <|
    (Nat.cast_dvd_cast hb).add ((dvd_pow_self _ (Nat.succ_ne_zero h)).mul_right w)
  rw [eval_natCast_val_add_mul]
  simp [compDivP_apply, hb]

/-- `compDivP` commutes with re-expansion to the discs of the next level. -/
theorem transition_compDivP (c : AnalyticStage p h E) :
    transition S (compDivP S c) = compDivP S (transition S c) := by
  ext ⟨b, j⟩
  have hq : b.val / p < p ^ (h + 1) := by
    rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]
    exact ZMod.val_lt b
  have hval : (((b.val / p : ℕ) : ZMod (p ^ (h + 1))).val) = b.val / p := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  have hdvd : p ∣ b.val % p ^ (h + 1) ↔ p ∣ b.val :=
    Nat.dvd_mod_iff (dvd_pow_self p (Nat.succ_ne_zero h))
  have hdiv : b.val / p / p ^ h = b.val / p ^ (h + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  have hcls :
      ((b.val % p ^ (h + 1) / p : ℕ) : ZMod (p ^ h)) = ((b.val / p : ℕ) : ZMod (p ^ h)) := by
    have hmod : b.val % (p * p ^ h) / p = b.val / p % p ^ h := Nat.mod_mul_right_div_self _ _ _
    rw [← pow_succ'] at hmod
    rw [hmod, ZMod.natCast_mod]
  rw [transition_apply, compDivP_apply]
  simp only [compDivP_apply, ZMod.val_natCast, hdvd]
  by_cases hpv : p ∣ b.val
  · -- Both sides re-expand `c` on the disc of the class of `b.val / p` of level `h`, along
    -- `⌊b.val / p ^ (h + 1)⌋ + p w`.
    simp only [hpv, ↓reduceIte, transition_apply, hval, hdiv, hcls]
  · simp only [hpv, ↓reduceIte]
    exact reexpand_zero _ _ j

/-- `compDivP` commutes with re-expansion between any two levels. -/
theorem transitionLE_compDivP {k : ℕ} (hhk : h ≤ k) (c : AnalyticStage p h E) :
    transitionLE S (Nat.succ_le_succ hhk) (compDivP S c) = compDivP S (transitionLE S hhk c) := by
  induction k, hhk using Nat.le_induction with
  | base => simp
  | succ k hhk ih =>
    rw [← transition_transitionLE S hhk, ← transition_compDivP, ← ih, transition_transitionLE]

/-- Composing `compDivP S c` with `x ↦ p x` recovers `c`, re-expanded to the next level. -/
theorem compMulLeft_compDivP (c : AnalyticStage p h E) :
    compMulLeft S (p : ℤ_[p]) (compDivP S c) = transition S c := by
  ext ⟨b, j⟩
  -- The point `p b.val` lies in the disc of the class `p a` of level `h + 1`, where `a` is the
  -- class of `b.val` of level `h`, at the disc coordinate `⌊b.val / pʰ⌋`.
  have hy : (PadicInt.discHomeomorph p (h + 1)).symm ((p : ℤ_[p]) * (b.val : ℤ_[p])) =
      (((p * (b.val : ZMod (p ^ h)).val : ℕ) : ZMod (p ^ (h + 1))),
        ((b.val / p ^ h : ℕ) : ℤ_[p])) := by
    rw [← PadicInt.discHomeomorph_symm_natCast_val_add_mul (h + 1), val_natCast_mul_val]
    congr 1
    rw [PadicInt.natCast_eq_natCast_val_add_mul h b.val]
    push_cast
    ring
  rw [compMulLeft_apply, hy, transition_apply]
  simp only [compDivP_apply_natCast_mul_val]

/-- On a stage of level `h ≥ 1`, composing with `x ↦ p x` and then applying `compDivP` projects
onto the discs in `pℤ_p` and re-expands to the next level. -/
private theorem compDivP_compMulLeft (hh : 1 ≤ h) (c : AnalyticStage p h E) :
    compDivP S (compMulLeft S (p : ℤ_[p]) c) =
      transition S
        (indicatorCLM S (Prod.fst ⁻¹' {b : ZMod (p ^ h) | (ZMod.cast b : ZMod (p ^ 1)) = 0})
          c) := by
  ext ⟨b, j⟩
  have hcast (n : ℕ) : (ZMod.cast (n : ZMod (p ^ h)) : ZMod (p ^ 1)) = 0 ↔ p ∣ n := by
    rw [ZMod.cast_natCast (pow_dvd_pow p hh), ZMod.natCast_eq_zero_iff, pow_one]
  rw [compDivP_apply, transition_apply]
  by_cases hpv : p ∣ b.val
  · obtain ⟨m, hm⟩ := hpv
    have hmh : m < p ^ h := by
      rw [← Nat.mul_lt_mul_left hp.out.pos, ← pow_succ', ← hm]
      exact ZMod.val_lt b
    -- The point `p m = b.val` lies in the disc of the class of `p m` of level `h`, at the disc
    -- coordinate `⌊p m / pʰ⌋`.
    have hy : (PadicInt.discHomeomorph p h).symm
        ((p : ℤ_[p]) * (((m : ℕ) : ZMod (p ^ h)).val : ℤ_[p])) =
        (((p * m : ℕ) : ZMod (p ^ h)), ((p * m / p ^ h : ℕ) : ℤ_[p])) := by
      rw [← PadicInt.discHomeomorph_symm_natCast_val_add_mul h, ZMod.val_cast_of_lt hmh,
        ← PadicInt.natCast_eq_natCast_val_add_mul h (p * m), Nat.cast_mul]
    rw [ite_eq_left ⟨m, hm⟩, hm, Nat.mul_div_cancel_left _ hp.out.pos, compMulLeft_apply, hy]
    congr 1
    funext k
    rw [coe_indicatorCLM, Set.indicator_of_mem ((hcast (p * m)).mpr (dvd_mul_right p m))]
  · have h0 (k : ℕ) : indicatorCLM S
        (Prod.fst ⁻¹' {b : ZMod (p ^ h) | (ZMod.cast b : ZMod (p ^ 1)) = 0}) c
          ((b.val : ZMod (p ^ h)), k) = 0 := by
      rw [coe_indicatorCLM]
      exact Set.indicator_of_notMem (mt (hcast b.val).mp hpv) _
    rw [ite_eq_right hpv]
    simp only [h0]
    exact (reexpand_zero _ _ j).symm

end Stage

end AnalyticStage

/-! ### The operator on locally analytic functions -/

namespace LocallyAnalytic

open AnalyticStage

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- The operator sending a locally analytic function `f` to `x ↦ f (x / p)` on `pℤ_p`, extended by
zero to `ℤ_p`, induced by `AnalyticStage.compDivP` on each stage. -/
noncomputable def compDivP : LocallyAnalytic p S E →ₗ[S] LocallyAnalytic p S E :=
  Module.DirectLimit.lift S ℕ _ _
    (fun h ↦ ofStage S (h + 1) ∘ₗ (AnalyticStage.compDivP S).toLinearMap)
    fun h k hhk c ↦ by
      simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply]
      rw [← transitionLE_compDivP S hhk, ofStage_transitionLE]

/-- `compDivP` is computed on any stage, raising the level by one. -/
@[simp]
theorem compDivP_ofStage (h : ℕ) (c : AnalyticStage p h E) :
    compDivP S (ofStage S h c) = ofStage S (h + 1) (AnalyticStage.compDivP S c) :=
  lift_ofStage S _ _ h c

/-- `compDivP f` takes the value `f x` at `p x`. -/
@[simp]
theorem eval_compDivP_mul (f : LocallyAnalytic p S E) (x : ℤ_[p]) :
    eval S (compDivP S f) ((p : ℤ_[p]) * x) = eval S f x := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  rw [compDivP_ofStage, eval_ofStage, eval_ofStage, AnalyticStage.eval_compDivP_mul]

/-- `compDivP f` vanishes off `pℤ_p`. -/
theorem eval_compDivP_of_not_dvd (f : LocallyAnalytic p S E) {x : ℤ_[p]}
    (hx : ¬(p : ℤ_[p]) ∣ x) : eval S (compDivP S f) x = 0 := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  rw [compDivP_ofStage, eval_ofStage, AnalyticStage.eval_compDivP_of_not_dvd S c hx]

/-- Composing `compDivP f` with `x ↦ p x` recovers `f`. -/
@[simp]
theorem compMulLeft_compDivP (f : LocallyAnalytic p S E) :
    compMulLeft S (p : ℤ_[p]) (compDivP S f) = f := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  rw [compDivP_ofStage, compMulLeft_ofStage, AnalyticStage.compMulLeft_compDivP,
    ofStage_transition]

/-- Applying `compDivP` to `x ↦ f (p x)` gives the restriction of `f` to `pℤ_p`. -/
@[simp]
theorem compDivP_compMulLeft (f : LocallyAnalytic p S E) :
    compDivP S (compMulLeft S (p : ℤ_[p]) f) = restrictResidue S 1 0 f := by
  obtain ⟨h, hh, c, rfl⟩ := exists_ofStage_ge S 1 f
  rw [compMulLeft_ofStage, compDivP_ofStage, AnalyticStage.compDivP_compMulLeft S hh,
    ofStage_transition, restrictResidue_ofStage_of_le S 1 0 hh]

/-- `compDivP f` is supported on `pℤ_p`: restricting it to `pℤ_p` does not change it. -/
@[simp]
theorem restrictResidue_compDivP (f : LocallyAnalytic p S E) :
    restrictResidue S 1 0 (compDivP S f) = compDivP S f := by
  rw [← compDivP_compMulLeft, compMulLeft_compDivP]

end LocallyAnalytic

/-! ### The operator `ψ` on distributions -/

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

variable (p K) in
/-- The operator `ψ` on locally analytic distributions on `ℤ_p`: restriction to `pℤ_p` followed by
transport along `p x ↦ x`, so that `(ψ μ)(f) = μ(x ↦ if p ∣ x then f (x / p) else 0)`. -/
noncomputable def psi : LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  dualMap (LocallyAnalytic.compDivP K) (k := fun h ↦ h + 1)
    (fun _ ↦ AnalyticStage.compDivP K) (compDivP_ofStage K)

/-- The distribution `ψ μ` takes the value `μ(x ↦ if p ∣ x then f (x / p) else 0)` on `f`. -/
@[simp]
theorem coe_psi_apply (μ : LocallyAnalyticDistribution p K) (f : LocallyAnalytic p K K) :
    (psi p K μ : Module.Dual K (LocallyAnalytic p K K)) f =
      (μ : Module.Dual K (LocallyAnalytic p K K)) (LocallyAnalytic.compDivP K f) :=
  coe_dualMap_apply μ f

/-- The restriction of `ψ μ` to the stage of level `h` is the restriction of `μ` to the stage of
level `h + 1` composed with `AnalyticStage.compDivP`. -/
@[simp]
theorem stage_psi (h : ℕ) (μ : LocallyAnalyticDistribution p K) :
    stage h (psi p K μ) = stage (h + 1) μ ∘L AnalyticStage.compDivP K :=
  stage_dualMap h μ

/-- `ψ` bounds the stage seminorm of level `h` by the stage seminorm of level `h + 1`. -/
theorem stageSeminorm_psi_le (h : ℕ) (μ : LocallyAnalyticDistribution p K) :
    stageSeminorm h (psi p K μ) ≤ stageSeminorm (h + 1) μ :=
  (stageSeminorm_dualMap_le h μ).trans
    (mul_le_of_le_one_left (apply_nonneg _ _) opNorm_compDivP_le_one)

/-- `ψ` is a left inverse of `φ`. -/
@[simp]
theorem psi_phi (μ : LocallyAnalyticDistribution p K) : psi p K (phi p K μ) = μ :=
  Subtype.ext <| LinearMap.ext fun f ↦ by simp [phi_eq_mapMulLeft]

/-- `φ ψ` is the restriction to `pℤ_p`. -/
@[simp]
theorem phi_psi (μ : LocallyAnalyticDistribution p K) :
    phi p K (psi p K μ) = restrictResidue 1 0 μ :=
  Subtype.ext <| LinearMap.ext fun f ↦ by simp [phi_eq_mapMulLeft]

/-- `ψ` only sees the restriction to `pℤ_p`. -/
@[simp]
theorem psi_restrictResidue (μ : LocallyAnalyticDistribution p K) :
    psi p K (restrictResidue 1 0 μ) = psi p K μ := by
  rw [← phi_psi, psi_phi]

/-- `φ` is injective. -/
theorem phi_injective : Function.Injective (phi p K) :=
  Function.LeftInverse.injective psi_phi

/-- `ψ` is surjective. -/
theorem psi_surjective : Function.Surjective (psi p K) :=
  Function.LeftInverse.surjective psi_phi

/-- `1 - φ ψ` is the restriction to `ℤ_pˣ`: `μ - φ ψ μ` is the sum of the restrictions of `μ` to
the nonzero residue classes modulo `p`. -/
theorem sub_phi_psi (μ : LocallyAnalyticDistribution p K) :
    μ - phi p K (psi p K μ) = ∑ a ∈ Finset.univ.erase 0, restrictResidue 1 a μ := by
  rw [phi_psi, sub_eq_iff_eq_add',
    Finset.add_sum_erase _ (fun a ↦ restrictResidue 1 a μ) (Finset.mem_univ 0),
    sum_restrictResidue]

/-- `ψ μ` vanishes exactly when `μ` is supported on `ℤ_pˣ`, that is, when its restriction to
`pℤ_p` vanishes. -/
theorem psi_eq_zero_iff (μ : LocallyAnalyticDistribution p K) :
    psi p K μ = 0 ↔ restrictResidue 1 0 μ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← phi_psi, h, map_zero]
  · rw [← psi_restrictResidue, h, map_zero]

/-- **The Amice transform of `ψ μ`.** Substituting `(1 + T) ^ p - 1` into the Amice transform of
`ψ μ` gives the Amice transform of the restriction of `μ` to `pℤ_p`. -/
theorem subst_amiceTransform_psi (μ : LocallyAnalyticDistribution p K) :
    (amiceTransform (psi p K μ)).subst ((1 + PowerSeries.X : PowerSeries K) ^ p - 1) =
      amiceTransform (restrictResidue 1 0 μ) := by
  rw [← amiceTransform_phi, phi_psi]

/-- On the distribution of a measure, `ψ` is the operator `ψ` on measures. -/
@[simp]
theorem psi_ofMeasure (μ : AbstractMeasure ℤ_[p] K K) :
    psi p K (ofMeasure μ) = ofMeasure (AbstractMeasure.psiMeasure μ) := by
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  rw [coe_psi_apply, coe_ofMeasure_apply, coe_ofMeasure_apply, AbstractMeasure.psiMeasure_apply]
  congr 1
  ext x
  by_cases hx : (p : ℤ_[p]) ∣ x
  · obtain ⟨y, rfl⟩ := hx
    simp [AbstractMeasure.pMultiplesIndicator_eq_one (dvd_mul_right (p : ℤ_[p]) y)]
  · simp [eval_compDivP_of_not_dvd K f hx, AbstractMeasure.pMultiplesIndicator_eq_zero hx]

/-- `ψ` sends the point mass at `p x` to the point mass at `x`. -/
@[simp]
theorem psi_dirac_mul (x : ℤ_[p]) : psi p K (dirac ((p : ℤ_[p]) * x)) = dirac x := by
  rw [← ofMeasure_dirac, psi_ofMeasure, AbstractMeasure.psiMeasure_dirac_mul, ofMeasure_dirac]

/-- `ψ` kills the point mass at a unit of `ℤ_p`. -/
@[simp]
theorem psi_dirac_of_not_dvd {x : ℤ_[p]} (hx : ¬(p : ℤ_[p]) ∣ x) : psi p K (dirac x) = 0 := by
  rw [← ofMeasure_dirac, psi_ofMeasure, AbstractMeasure.psiMeasure_dirac_of_not_dvd hx, map_zero]

end LocallyAnalyticDistribution

end TauCeti
