/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Isometry
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage
public import TauCeti.NumberTheory.Padics.MahlerBasis.Pi

/-!
# Amice's theorem in several variables

For a finite set of variables `ι`, `h : ℕ` and `α : ι → ℕ`, Amice's polynomial in several
variables is the product `e_{h,α}(z) = ∏ᵢ e_{h,αᵢ}(zᵢ)` of the one-variable polynomials
`e_{h,n}(x) = ⌊n / pʰ⌋! (x choose n)`. On the polydisc `a + pʰℤ_pᶥ`, in the coordinate
`w = (z - a) / pʰ`, it is the product of the expansions `TauCeti.amicePolynomial` of its factors,
so its coefficients lie in `ℤ_p`. For a complete ultrametric normed `ℤ_p`-module `E` with
contractive action this gives Amice's vectors `e_{h,α} • e` in the analytic stage
`LA_h(ℤ_pᶥ, E)` (`TauCeti.MvAnalyticStage.amiceTerm`) and Amice's map

`TauCeti.MvAnalyticStage.amiceMap : C₀(ℕᶥ, E) → LA_h(ℤ_pᶥ, E)`,  `(c_α) ↦ ∑_α e_{h,α} • c_α`.

Followed by evaluation it is the Mahler series with coefficients `(∏ᵢ ⌊αᵢ / pʰ⌋!) • c_α`
(`TauCeti.MvAnalyticStage.eval_amiceMap`).

**Amice's theorem** in several variables says that `amiceMap` is an isometric isomorphism
(`TauCeti.MvAnalyticStage.amiceEquiv`). No torsion-freeness of `E` is needed.

*Isometry.* Index the coordinates of `LA_h(ℤ_pᶥ, E)` by `x : ι → ZMod (pʰ) × ℕ`, the residue
`(xᵢ).1` and the degree `(xᵢ).2` in each variable, and index Amice's vectors by the same type,
writing `αᵢ = (xᵢ).1.val + pʰ (xᵢ).2`. The matrix of `amiceMap` is then the product over `i` of the
one-variable matrices. Order `ZMod (pʰ) × ℕ` by degree and then by *decreasing* residue, as in the
proof of the one-variable theorem `TauCeti.AnalyticStage.amiceEquiv`. Modulo `p`, a one-variable
entry vanishes when its column comes before its row, and is a unit on the diagonal. So a product
entry is divisible by `p` as soon as, in some variable, the column comes before the row; this
holds for every entry below the diagonal for the lexicographic order of the tuples, and the
diagonal entries are units. The triangular criterion `Matrix.norm_toZeroAtInftySMulCLM_apply`,
which needs only a linear order on the index type, shows that `amiceMap` preserves norms.

*Surjectivity.* The range is closed, since `amiceMap` is an isometry, so it suffices that it
contains every coordinate vector `single (a, n) e`. By the one-variable theorem, each factor
`single (aᵢ, nᵢ) 1` of `LA_h(ℤ_p)` is `∑ₖ e_{h,k} • dᵢ(k)` for a null sequence `dᵢ` in `ℤ_p`,
and the series of products `∑_α e_{h,α} • (∏ᵢ dᵢ(αᵢ)) • e` is the product of these series
(`TauCeti.hasSum_prod_of_nonarchimedean`), which is `single (a, n) e`.

## Main definitions

* `TauCeti.MvAnalyticStage.amiceTerm p h α e`: the expansion of `e_{h,α} • e` in `LA_h(ℤ_pᶥ, E)`.
* `TauCeti.MvAnalyticStage.amiceMap p h S`: the map `C₀(ℕᶥ, E) →L[S] LA_h(ℤ_pᶥ, E)`,
  `c ↦ ∑_α e_{h,α} • c_α`.
* `TauCeti.MvAnalyticStage.amiceEquiv p h S`: Amice's map as an `S`-linear isometric equivalence.

## Main results

* `TauCeti.MvAnalyticStage.eval_amiceTerm`, `TauCeti.MvAnalyticStage.eval_amiceMap`: Amice's
  vectors and Amice's map evaluate to multivariable Mahler terms and series.
* `TauCeti.MvAnalyticStage.mvMahlerCoeff_eval_amiceMap`: the Mahler coefficients of
  `∑_α e_{h,α} • c_α` are `(∏ᵢ ⌊αᵢ / pʰ⌋!) • c_α`.
* `TauCeti.MvAnalyticStage.norm_amiceMap`: **Amice's theorem**, isometry.
* `TauCeti.MvAnalyticStage.norm_amiceTerm`: Amice's vectors `e_{h,α} • e` have norm `‖e‖`.
* `TauCeti.MvAnalyticStage.amiceMap_surjective`: **Amice's theorem**, surjectivity.
* `TauCeti.MvAnalyticStage.amiceEquiv_symm_amiceMap`,
  `TauCeti.MvAnalyticStage.amiceMap_amiceEquiv_symm`: `amiceMap` and the inverse of `amiceEquiv`
  cancel.

## Implementation notes

This file adapts the one-variable formalization to several variables. The construction of Amice's
vectors `amiceTerm` and Amice's map `amiceMap`, and the evaluation lemmas, follow
`TauCeti.NumberTheory.Padics.Distribution.Amice.Basis`; the proof of the isometry by a triangular
matrix follows `TauCeti.NumberTheory.Padics.Distribution.Amice.Isometry`.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Ch. III, §1.3.
-/

public section

open Filter Topology Polynomial ZeroAtInftyContinuousMap
open scoped ZeroAtInfty Nat

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti.MvAnalyticStage

variable {ι : Type*} [Fintype ι] {h : ℕ}

/-! ### The order of the coordinates -/

section Order

/-- The position of the coordinate `(r, q)` of a one-variable analytic stage in the order used for
Amice's theorem: by degree `q`, and then by decreasing residue `r`. -/
private def amiceKey (x : ZMod (p ^ h) × ℕ) : ℕ ×ₗ ℕᵒᵈ :=
  toLex (x.2, OrderDual.toDual x.1.val)

private theorem amiceKey_injective : Function.Injective (amiceKey (p := p) (h := h)) := by
  intro x y hxy
  simp only [amiceKey, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at hxy
  exact Prod.ext (ZMod.val_injective _ hxy.2) hxy.1

/-- Modulo `p`, the coefficients of Amice's polynomial `e_{h,n}` vanish at the coordinates that
come after the diagonal coordinate `(n mod pʰ, ⌊n / pʰ⌋)` of `e_{h,n}`. -/
private theorem norm_coeff_amicePolynomial_lt_one_of_amiceKey_lt {n : ℕ}
    {x : ZMod (p ^ h) × ℕ} (hlt : amiceKey (Nat.residueClassesEquiv (p ^ h) n) < amiceKey x) :
    ‖(amicePolynomial p h n (x.1.val : ℤ_[p])).coeff x.2‖ < 1 := by
  rw [amiceKey, amiceKey, Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hq | ⟨-, hr⟩
  · exact norm_coeff_amicePolynomial_lt_one_of_div_lt _ hq
  · refine norm_coeff_amicePolynomial_lt_one_of_mod_lt ?_ _
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    simpa [Nat.residueClassesEquiv, ZMod.val_natCast] using hr

/-- On its diagonal coordinate `(n mod pʰ, ⌊n / pʰ⌋)`, the coefficient of Amice's polynomial
`e_{h,n}` is a unit. -/
private theorem isUnit_coeff_amicePolynomial_symm (x : ZMod (p ^ h) × ℕ) :
    IsUnit ((amicePolynomial p h ((Nat.residueClassesEquiv (p ^ h)).symm x)
      (x.1.val : ℤ_[p])).coeff x.2) := by
  obtain ⟨n, rfl⟩ := (Nat.residueClassesEquiv (p ^ h)).surjective x
  rw [Equiv.symm_apply_apply, PadicInt.isUnit_iff]
  simp [Nat.residueClassesEquiv, ZMod.val_natCast]

end Order

/-! ### Amice's vectors -/

section Term

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E]

/-- The coefficients of `e_{h,α} • e` vanish outside the finitely many indices of degree `≤ α`. -/
private theorem tendsto_amiceCoeff (α : ι → ℕ) (e : E) :
    Tendsto (fun x : (ι → ZMod (p ^ h)) × (ι → ℕ) ↦
      (∏ i, (amicePolynomial p h (α i) ((x.1 i).val : ℤ_[p])).coeff (x.2 i)) • e)
      cofinite (𝓝 0) := by
  have hfin : {x : (ι → ZMod (p ^ h)) × (ι → ℕ) | ∀ i, x.2 i ≤ α i}.Finite :=
    (Set.finite_univ.prod (Set.Finite.pi fun i ↦ Set.finite_Iic (α i))).subset fun x hx ↦ by
      simpa [Pi.le_def] using hx
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  obtain ⟨i, hi⟩ : ∃ i, α i < x.2 i := by simpa using hx
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (coeff_amicePolynomial_eq_zero _ hi), zero_smul]

variable (p h) in
/-- **Amice's vector** `e_{h,α} • e` in `LA_h(ℤ_pᶥ, E)`, where `e_{h,α}(z) = ∏ᵢ e_{h,αᵢ}(zᵢ)`: on
the polydisc of `a` its coefficient of `wⁿ` is the product over `i` of the `nᵢ`-th coefficients of
`amicePolynomial p h αᵢ (aᵢ).val`, times `e`. -/
noncomputable def amiceTerm (α : ι → ℕ) (e : E) : MvAnalyticStage p ι h E :=
  mkOfDiscrete _ (tendsto_amiceCoeff α e)

/-- The coefficients of Amice's vector `e_{h,α} • e`. -/
@[simp]
theorem amiceTerm_apply (α : ι → ℕ) (e : E) (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    amiceTerm p h α e x =
      (∏ i, (amicePolynomial p h (α i) ((x.1 i).val : ℤ_[p])).coeff (x.2 i)) • e :=
  congrFun (coe_mkOfDiscrete _ (tendsto_amiceCoeff α e)) x

/-- Amice's vector of `0` is `0`. -/
@[simp]
theorem amiceTerm_zero (α : ι → ℕ) : amiceTerm p h α (0 : E) = 0 := by
  ext x
  simp

/-- Amice's vector `e_{h,α} • e` is additive in `e`. -/
theorem amiceTerm_add (α : ι → ℕ) (e f : E) :
    amiceTerm p h α (e + f) = amiceTerm p h α e + amiceTerm p h α f := by
  ext x
  simp [smul_add]

/-- Amice's vector `e_{h,α} • e` commutes with scalars acting on `E` compatibly with `ℤ_p`. -/
theorem amiceTerm_smul {S : Type*} [SMulZeroClass S E] [ContinuousConstSMul S E]
    [SMulCommClass ℤ_[p] S E] (α : ι → ℕ) (s : S) (e : E) :
    amiceTerm p h α (s • e) = s • amiceTerm p h α e := by
  ext x
  simp [smul_comm _ s]

variable [IsBoundedSMul ℤ_[p] E]

/-- Amice's vectors preserve norms: `‖e_{h,α} • e‖ = ‖e‖`. Their coefficients are integral
multiples of `e`, and on the diagonal coordinate `(α mod pʰ, ⌊α / pʰ⌋)` a unit multiple. -/
@[simp]
theorem norm_amiceTerm (α : ι → ℕ) (e : E) : ‖amiceTerm p h α e‖ = ‖e‖ := by
  refine le_antisymm ((norm_le (norm_nonneg e)).mpr fun x ↦ ?_) ?_
  · rw [amiceTerm_apply]
    exact PadicInt.norm_smul_le_norm _ e
  let x : (ι → ZMod (p ^ h)) × (ι → ℕ) := (fun i ↦ (Nat.residueClassesEquiv (p ^ h) (α i)).1,
    fun i ↦ (Nat.residueClassesEquiv (p ^ h) (α i)).2)
  have hu : IsUnit (∏ i, (amicePolynomial p h (α i) ((x.1 i).val : ℤ_[p])).coeff (x.2 i)) :=
    IsUnit.prod_univ_iff.2 fun i ↦ by
      simpa only [Equiv.symm_apply_apply] using
        isUnit_coeff_amicePolynomial_symm (Nat.residueClassesEquiv (p ^ h) (α i))
  calc ‖e‖ = ‖amiceTerm p h α e x‖ := by rw [amiceTerm_apply, PadicInt.norm_smul_of_isUnit hu]
    _ ≤ ‖amiceTerm p h α e‖ := norm_coe_le_norm _ x

/-- The Mahler coefficients `(∏ᵢ ⌊αᵢ / pʰ⌋!) • c_α` of Amice's series tend to zero. -/
private theorem tendsto_prod_factorial_smul (c : C₀(ι → ℕ, E)) :
    Tendsto (fun α ↦ (∏ i, (α i / p ^ h)!) • c α) cofinite (𝓝 0) :=
  squeeze_zero_norm (fun α ↦ by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact PadicInt.norm_smul_le_norm _ _) (tendsto_zero_iff_norm_tendsto_zero.mp c.tendsto_cofinite)

variable [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Amice's vector `e_{h,α} • e` evaluates to the Mahler term
`z ↦ (∏ᵢ (zᵢ choose αᵢ)) • (∏ᵢ ⌊αᵢ / pʰ⌋!) • e`. -/
@[simp]
theorem eval_amiceTerm (α : ι → ℕ) (e : E) :
    eval S (amiceTerm p h α e) = PadicInt.mvMahlerTerm ((∏ i, (α i / p ^ h)!) • e) α := by
  ext z
  -- In each variable, this is the one-variable Amice vector `e_{h,αᵢ} • 1`.
  let c : ι → AnalyticStage p h ℤ_[p] := fun i ↦ AnalyticStage.amiceTerm p h (α i) 1
  refine (hasSum_eval_apply S _ z).unique
    (((hasSum_eval_apply ℤ_[p] (prod c) z).smul_const e).congr_fun fun n ↦ ?_) |>.trans ?_
  · simp [c, smul_smul]
  · rw [eval_prod]
    simp only [c, AnalyticStage.eval_amiceTerm, nsmul_eq_mul, mul_one, _root_.prod_apply,
      ContinuousMap.comp_apply, ContinuousMap.eval_apply, Function.eval, PadicInt.mahlerTerm_apply,
      mahler_apply, smul_eq_mul, PadicInt.mvMahlerTerm_apply, PadicInt.mvMahler_apply]
    rw [Finset.prod_mul_distrib, mul_smul, ← Nat.cast_prod, Nat.cast_smul_eq_nsmul]

variable (p h) in
/-- The matrix of Amice's map: its column `α` is the expansion of `e_{h,α}` on the polydiscs. -/
private noncomputable def amiceMatrix :
    Matrix ((ι → ZMod (p ^ h)) × (ι → ℕ)) (ι → ℕ) ℤ_[p] := fun x α ↦
  ∏ i, (amicePolynomial p h (α i) ((x.1 i).val : ℤ_[p])).coeff (x.2 i)

/-- The columns of `amiceMatrix` tend to zero: they are the coefficients of Amice's vectors. -/
private theorem tendsto_amiceMatrix (α : ι → ℕ) :
    Tendsto (fun x ↦ amiceMatrix p h x α) cofinite (𝓝 0) := by
  simpa [amiceMatrix] using tendsto_amiceCoeff (p := p) (h := h) α (1 : ℤ_[p])

/-- The entries of `amiceMatrix` are `p`-adic integers, so they have norm at most `1`. -/
private theorem norm_amiceMatrix_le (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) (α : ι → ℕ) :
    ‖amiceMatrix p h x α‖ ≤ 1 :=
  PadicInt.norm_le_one _

variable (p h) in
/-- **Amice's map** `C₀(ℕᶥ, E) → LA_h(ℤ_pᶥ, E)`, `(c_α) ↦ ∑_α e_{h,α} • c_α`, sending a null family
to the expansion on the polydiscs of level `h` of the series of Amice's polynomials
`e_{h,α}(z) = ∏ᵢ ⌊αᵢ / pʰ⌋! (zᵢ choose αᵢ)` with coefficients `c_α`. -/
noncomputable def amiceMap : C₀(ι → ℕ, E) →L[S] MvAnalyticStage p ι h E :=
  (amiceMatrix p h).toZeroAtInftySMulCLM S tendsto_amiceMatrix ⟨1, norm_amiceMatrix_le⟩

/-- The coordinates of Amice's map: on the polydisc of `a`, the coefficient of `wⁿ` in
`amiceMap c` is the sum over `α` of the products of the `nᵢ`-th coefficients of
`amicePolynomial p h αᵢ (aᵢ).val`, times `c_α`. -/
theorem hasSum_amiceMap_apply (c : C₀(ι → ℕ, E)) (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    HasSum (fun α ↦ (∏ i, (amicePolynomial p h (α i) ((x.1 i).val : ℤ_[p])).coeff (x.2 i)) • c α)
      (amiceMap p h S c x) :=
  (amiceMatrix p h).hasSum_toZeroAtInftySMulCLM_apply S _ _ c x

/-- The coefficient of `wⁿ` on the polydisc of `a` in `amiceMap c`. -/
theorem amiceMap_apply (c : C₀(ι → ℕ, E)) (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    amiceMap p h S c x =
      ∑' α, (∏ i, (amicePolynomial p h (α i) ((x.1 i).val : ℤ_[p])).coeff (x.2 i)) • c α :=
  (hasSum_amiceMap_apply S c x).tsum_eq.symm

/-- Amice's map sends the coordinate vector `single α e` to Amice's vector `e_{h,α} • e`. -/
@[simp]
theorem amiceMap_single (α : ι → ℕ) (e : E) :
    amiceMap p h S (single α e) = amiceTerm p h α e := by
  classical
  ext x
  rw [amiceTerm_apply]
  exact (amiceMatrix p h).toZeroAtInftySMulCLM_single_apply S _ _ α e x

/-- Amice's map is the sum of Amice's vectors `e_{h,α} • c_α`. -/
theorem hasSum_amiceMap (c : C₀(ι → ℕ, E)) :
    HasSum (fun α ↦ amiceTerm p h α (c α)) (amiceMap p h S c) := by
  simpa using (hasSum_single c).mapL (amiceMap p h S)

/-- Amice's map followed by evaluation is the Mahler series
`z ↦ ∑_α (∏ᵢ (zᵢ choose αᵢ)) • (∏ᵢ ⌊αᵢ / pʰ⌋!) • c_α`. -/
theorem eval_amiceMap (c : C₀(ι → ℕ, E)) :
    eval S (amiceMap p h S c) =
      PadicInt.mvMahlerSeries fun α ↦ (∏ i, (α i / p ^ h)!) • c α := by
  refine (((hasSum_amiceMap S c).mapL (eval S)).congr_fun fun α ↦ ?_).unique <|
    PadicInt.hasSum_mvMahlerSeries (tendsto_prod_factorial_smul c)
  simp

/-- The Mahler coefficients of the evaluation of Amice's series `∑_α e_{h,α} • c_α` are
`(∏ᵢ ⌊αᵢ / pʰ⌋!) • c_α`. -/
@[simp]
theorem mvMahlerCoeff_eval_amiceMap [DecidableEq ι] (c : C₀(ι → ℕ, E)) (α : ι → ℕ) :
    PadicInt.mvMahlerCoeff (eval S (amiceMap p h S c)) α = (∏ i, (α i / p ^ h)!) • c α := by
  rw [eval_amiceMap]
  exact PadicInt.mvMahlerCoeff_mvMahlerSeries (tendsto_prod_factorial_smul c) α

end Term

/-! ### Amice's theorem -/

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- **Amice's theorem in several variables: isometry.** Amice's map preserves norms:
`‖∑_α e_{h,α} • c_α‖ = sup_α ‖c_α‖`. -/
@[simp]
theorem norm_amiceMap (c : C₀(ι → ℕ, E)) : ‖amiceMap p h S c‖ = ‖c‖ := by
  classical
  -- Index Amice's vectors and the coordinates of the stage by `ι → ZMod (pʰ) × ℕ`.
  let κ : (ι → ℕ) ≃ (ι → ZMod (p ^ h) × ℕ) :=
    Equiv.piCongrRight fun _ ↦ Nat.residueClassesEquiv (p ^ h)
  let ρ := Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ZMod (p ^ h)) (fun _ ↦ ℕ)
  let M := Matrix.reindex ρ.symm κ (amiceMatrix p h)
  have hcol (y) : Tendsto (fun x ↦ M x y) cofinite (𝓝 0) :=
    (tendsto_amiceMatrix (κ.symm y)).comp ρ.injective.tendsto_cofinite
  have hle (x y) : ‖M x y‖ ≤ 1 := norm_amiceMatrix_le (ρ x) (κ.symm y)
  have hdiag (x) (e : E) : ‖M x x • e‖ = ‖e‖ :=
    PadicInt.norm_smul_of_isUnit (IsUnit.prod_univ_iff.2 fun i ↦
      isUnit_coeff_amicePolynomial_symm (x i)) e
  -- Order the tuples lexicographically along an enumeration of the variables.
  let ord : (ι → ZMod (p ^ h) × ℕ) → Lex (Fin (Fintype.card ι) → ℕ ×ₗ ℕᵒᵈ) := fun x ↦
    toLex fun k ↦ amiceKey (x ((Fintype.equivFin ι).symm k))
  have hord : Function.Injective ord := fun x y hxy ↦ funext fun i ↦ by
    simpa using amiceKey_injective (congrFun (toLex.injective hxy) (Fintype.equivFin ι i))
  let _ : LinearOrder (ι → ZMod (p ^ h) × ℕ) := LinearOrder.lift' ord hord
  have hlow (x y) (hyx : y < x) : ‖M x y‖ < 1 := by
    -- `LinearOrder.lift'` defines `y < x` as `ord y < ord x`.
    have hord_lt : ord y < ord x := hyx
    -- The lexicographic `<` holds when the first differing coordinate `k` is smaller.
    have hlex : ∃ k, (∀ j < k, ofLex (ord y) j = ofLex (ord x) j) ∧
        ofLex (ord y) k < ofLex (ord x) k := hord_lt
    obtain ⟨k, -, hk⟩ := hlex
    set i := (Fintype.equivFin ι).symm k
    have hi : ‖(amicePolynomial p h ((Nat.residueClassesEquiv (p ^ h)).symm (y i))
        ((x i).1.val : ℤ_[p])).coeff (x i).2‖ < 1 :=
      norm_coeff_amicePolynomial_lt_one_of_amiceKey_lt (by simpa [ord] using hk)
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, amiceMatrix]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hi
  set T := M.toZeroAtInftySMulCLM (E := E) S hcol ⟨1, hle⟩
  -- Amice's map is the map defined by `M`, up to reindexing.
  have hT : congrLeft S E ρ.toHomeomorphOfDiscrete
      (T (congrLeft S E κ.toHomeomorphOfDiscrete c)) = amiceMap p h S c := by
    ext x
    rw [congrLeft_apply]
    refine (κ.hasSum_iff.2 (M.hasSum_toZeroAtInftySMulCLM_apply S hcol ⟨1, hle⟩ _ _)).unique ?_
    convert hasSum_amiceMap_apply S c x using 2 with α
    simp [M, κ, ρ, amiceMatrix, Equiv.toHomeomorphOfDiscrete]
  rw [← hT, LinearIsometryEquiv.norm_map, M.norm_toZeroAtInftySMulCLM_apply S hcol hle hdiag hlow,
    LinearIsometryEquiv.norm_map]

/-- Amice's map is an isometry. -/
theorem isometry_amiceMap : Isometry (amiceMap p h S (ι := ι) (E := E)) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_amiceMap S)

/-- Every coordinate vector `single (a, n) e` of `LA_h(ℤ_pᶥ, E)` is the image under Amice's map of
the product of the one-variable Amice coordinates of the vectors `single (aᵢ, nᵢ) 1`, times `e`. -/
private theorem exists_amiceMap_eq_single (a : ι → ZMod (p ^ h)) (n : ι → ℕ) (e : E) :
    ∃ c, amiceMap p h S c = single (a, n) e := by
  classical
  let d : ι → C₀(ℕ, ℤ_[p]) := fun i ↦
    (AnalyticStage.amiceEquiv p h ℤ_[p]).symm (single (a i, n i) (1 : ℤ_[p]))
  refine ⟨mkOfDiscrete (fun α ↦ piProd d α • e)
    (by simpa using (piProd d).tendsto_cofinite.smul_const e), ext fun x ↦ ?_⟩
  -- In each variable, the series of Amice's polynomials with coefficients `dᵢ` is `single`.
  have hd (i : ι) : HasSum (fun k ↦ (amicePolynomial p h k ((x.1 i).val : ℤ_[p])).coeff (x.2 i) *
      d i k) (single (a i, n i) (1 : ℤ_[p]) (x.1 i, x.2 i)) := by
    have := AnalyticStage.hasSum_amiceMap_apply ℤ_[p] (d i) (x.1 i, x.2 i)
    rwa [← AnalyticStage.amiceEquiv_apply, LinearIsometryEquiv.apply_symm_apply] at this
  refine (hasSum_amiceMap_apply S _ x).unique ?_
  convert (hasSum_prod_of_nonarchimedean hd).smul_const e using 1
  · ext α
    simp [piProd_apply, smul_smul, Finset.prod_mul_distrib]
  · have hx : (∀ i, (x.1 i, x.2 i) = (a i, n i)) ↔ x = (a, n) := by
      simp [Prod.ext_iff, funext_iff, forall_and]
    simp only [single_apply, Finset.prod_boole, Finset.mem_univ, true_implies, hx]
    split_ifs <;> simp

variable (p h) in
/-- **Amice's theorem in several variables: surjectivity.** Every coefficient vector of
`LA_h(ℤ_pᶥ, E)` is the expansion of a series `∑_α e_{h,α} • c_α` with `c_α → 0`; the series is
unique since Amice's map is an isometry (`TauCeti.MvAnalyticStage.isometry_amiceMap`). -/
theorem amiceMap_surjective : Function.Surjective (amiceMap p h S (ι := ι) (E := E)) := by
  classical
  let R := LinearMap.range (amiceMap p h S (ι := ι) (E := E)).toLinearMap
  have hclosed : IsClosed (R : Set (MvAnalyticStage p ι h E)) := by
    rw [LinearMap.coe_range]
    exact (isometry_amiceMap S).isClosedEmbedding.isClosed_range
  intro f
  refine (hasSum_single f).mem hclosed fun x ↦ ?_
  obtain ⟨c, hc⟩ := exists_amiceMap_eq_single S x.1 x.2 (f x)
  exact ⟨c, hc⟩

variable (p h) in
/-- **Amice's theorem in several variables.** Amice's map `(c_α) ↦ ∑_α e_{h,α} • c_α`, where
`e_{h,α}(z) = ∏ᵢ ⌊αᵢ / pʰ⌋! (zᵢ choose αᵢ)`, is an isometric isomorphism from the null families in
`E` indexed by `ℕᶥ` onto the analytic stage `LA_h(ℤ_pᶥ, E)`. -/
noncomputable def amiceEquiv : C₀(ι → ℕ, E) ≃ₗᵢ[S] MvAnalyticStage p ι h E :=
  .ofSurjective ⟨(amiceMap p h S).toLinearMap, norm_amiceMap S⟩ (amiceMap_surjective p h S)

/-- The isometric equivalence `amiceEquiv` is Amice's map. -/
@[simp]
theorem amiceEquiv_apply (c : C₀(ι → ℕ, E)) : amiceEquiv p h S c = amiceMap p h S c := by
  simp [amiceEquiv]

/-- The inverse of Amice's isomorphism sends Amice's vector `e_{h,α} • e` to the coordinate vector
`single α e`. -/
@[simp]
theorem amiceEquiv_symm_amiceTerm (α : ι → ℕ) (e : E) :
    (amiceEquiv p h S).symm (amiceTerm p h α e) = single α e := by
  rw [LinearIsometryEquiv.symm_apply_eq, amiceEquiv_apply, amiceMap_single]

/-- The inverse of Amice's isomorphism undoes Amice's map. -/
@[simp]
theorem amiceEquiv_symm_amiceMap (c : C₀(ι → ℕ, E)) :
    (amiceEquiv p h S).symm (amiceMap p h S c) = c := by
  rw [← amiceEquiv_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Amice's map undoes the inverse of Amice's isomorphism. -/
@[simp]
theorem amiceMap_amiceEquiv_symm (v : MvAnalyticStage p ι h E) :
    amiceMap p h S ((amiceEquiv p h S).symm v) = v := by
  rw [← amiceEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

end Isometry

end TauCeti.MvAnalyticStage
