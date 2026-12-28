/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Section.Point
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent

/-!
# The Heisenberg groups of the floors of the split unitary group

Let `R` be a commutative star ring with a fixed element `τ` satisfying `τ + star τ = 1` (for
example `τ = 1 / 2` when `2` is invertible), and let `h(v, w) = star v ⬝ᵥ splitGram ϱ T *ᵥ w` be
the hermitian form defined by `TauCeti.splitGram ϱ T` for a hermitian middle block `T`, on the
basis `e₀, …, e_{ϱ-1}, (middle), e*₀, …, e*_{ϱ-1}`. Write `V_l` for the span of the basis vectors of
floor at least `l`, `w(e*_a)` for the entry of a vector `w` at `e*_a`, and `H_l`, `𝒩_{<l}`, `𝒩_l`,
`Q_l`, `U`, `H` and `S` for the subgroups of the unitary group defined in
`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic` and
`TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic`.

For a floor `a : Fin ϱ`, a vector `v` with `v (e*_a) = 0`, and a skew-adjoint scalar `β`
(`star β = -β`), the choice of `τ` makes `β - τ * h(v, v)` admissible for every skew-adjoint `β`,
so the Siegel transformation `ν_a(v, β) = S(e_a, v, β - τ * h(v, v))`
(`TauCeti.floorHeisenbergElement`) lies in `Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)`. It is
the isometry `w ↦ w + w(e*_a) v + ((β - τ h(v, v)) w(e*_a) - h(v, w)) e_a`. This file shows that
these elements make up the floor group `𝒩_a = TauCeti.floorUnipotent ϱ T a`, and that the floor
groups factor `𝒩_{<j}`, the unipotent Bessel group `U` and the Bessel subgroup `S`:

* `ν_a(v, β) ∈ 𝒩_a` when `v ∈ V_{a+1}`, and every element of `𝒩_a` is some such `ν_a(v, β)`,
  with unique parameters;
* `ν_a(0, 0) = 1`, `ν_a(v, β) ν_a(v', β') = ν_a(v + v', β + β' + τ h(v', v) - star (τ h(v', v)))`
  and the inverse formula;
* `u ↦ u e*_a` is a bijection from `𝒩_a` onto the vectors `y ∈ V_a` with `h(y, y) = 0` and
  `h(e_a, y) = 1`;
* every `u ∈ 𝒩_{<j}` is a product `u₀ u₁ ⋯ u_{j-1}` with `u_l ∈ 𝒩_l` and unique factors; in
  particular `U = 𝒩₀ ⋯ 𝒩_{ϱ-1}` with unique factors;
* `S = U H`.

The split form need not be invertible. Only the parametrisation by `β` needs `τ`: the structural
results use the Siegel transformations `S(e_a, v, c)` with `c + star c + h(v, v) = 0`, which lie in
`𝒩_a` as well. These factorisations are the induction along the floors on which the big cell of
the unitary group and the invariant measures on `U` are built; that `S` normalises `U⁰` is
`TauCeti.besselS_le_normalizer_besselU0`.

## Main definitions

* `TauCeti.floorHeisenbergElement`: the Heisenberg element `ν_a(v, β)`.

## Main results

* `TauCeti.floorHeisenbergElement_mulVec`, `TauCeti.floorHeisenbergElement_mulVec_single_eStar`,
  `TauCeti.floorHeisenbergElement_apply`: the action and the entries of `ν_a(v, β)`.
* `TauCeti.star_dotProduct_splitGram_mulVec_floorHeisenbergElement_mulVec`: the split form
  `h(ζ, ν_a(v, β) w) = h(ζ, w) - ζ(e*_a)* h(v, w)` for `w` with no coordinate at `e*_a`.
* `TauCeti.floorHeisenbergElement_zero`,
  `TauCeti.floorHeisenbergElement_mul_floorHeisenbergElement`,
  `TauCeti.floorHeisenbergElement_inv`, `Matrix.IsHermitian.mul_floorHeisenbergElement`: the group
  law in the parameters and conjugation by an isometry fixing `e_a`;
  `TauCeti.floorHeisenbergElement_inj`: the parameters are unique when `v (e_a) = 0`.
* `TauCeti.siegelTransvection_single_inl_mulVec`,
  `TauCeti.siegelTransvection_single_inl_mulVec_single_eStar`,
  `TauCeti.siegelTransvection_single_inl_apply`,
  `TauCeti.siegelTransvection_single_inl_mem_floorUnipotent`: the action and the entries of the
  Siegel transformation `S(e_a, v, c)`, which lies in `𝒩_a` when `v` vanishes on the floors below
  `a` and at `e*_a`.
* `TauCeti.floorHeisenbergElement_mem_floorUnipotent`,
  `TauCeti.mem_floorUnipotent_iff_exists_eq_floorHeisenbergElement`: `𝒩_a` is the set of the
  `ν_a(v, β)` with `v ∈ V_{a+1}`.
* `TauCeti.apply_besselFrame_castSucc_besselFrame_succ_of_mem_floorUnipotent`,
  `TauCeti.besselSimpleRootSum_of_mem_floorUnipotent`, `TauCeti.conj_mem_floorUnipotent`,
  `TauCeti.besselSimpleRootSum_conj_of_mem_floorUnipotent`: on `𝒩_a` the sum `σ₀` of the entries
  just above the diagonal of the frame block is the entry `(e_a, f_{a+1})`; `H_{a+1}` normalises
  `𝒩_a`, and `σ₀(σ n σ⁻¹)` is the coordinate at `e_a` of `n σ⁻¹ f_{a+1}`.
* `TauCeti.bijOn_mulVec_eStar_floorUnipotent`: `u ↦ u e*_a` maps `𝒩_a` bijectively onto the
  isotropic `y ∈ V_a` with `h(e_a, y) = 1`.
* `TauCeti.bijOn_smul_mulVec_eStar_floorUnipotent`,
  `TauCeti.bijOn_inv_floorWeylElement_mul_inv_mulVec_single_inl`: with the Weyl element `w_a(c)`
  of one floor (`TauCeti.floorWeylElement`), the maps `(c, u) ↦ c (u e*_a)` and
  `(c, n) ↦ (w_a(c)⁻¹ n)⁻¹ e_a` are bijections from `Rˣ × 𝒩_a` onto the isotropic `y ∈ V_a`
  for which `h(e_a, y)` is a unit. This is the change of variables through which the measure of
  a floor, the image of a measure on `Rˣ × 𝒩_a` under `(c, n) ↦ w_a(c)⁻¹ n`, is read on
  the isotropic vectors by `σ ↦ σ⁻¹ e_a`.
* `TauCeti.exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent`,
  `TauCeti.exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow`: an element of `Q_j` is `γ ν`
  with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`, obtained by peeling off one floor at a time.
* `TauCeti.existsUnique_prod_ofFn_of_mem_unipotentBelow`,
  `TauCeti.existsUnique_prod_ofFn_of_mem_besselU`: `𝒩_{<j} = 𝒩₀ ⋯ 𝒩_{j-1}` and
  `U = 𝒩₀ ⋯ 𝒩_{ϱ-1}`, with unique factors.
* `TauCeti.mem_besselS_iff_exists_mul`: `S = U H`.
* `TauCeti.mem_besselCongruenceSubgroup_one_of_mem_floorUnipotent`: over a subring `𝒪` stable
  under the involution such that the split form has entries in `𝒪`, an element of `𝒩_a` whose
  image of `e*_a` has entries in `𝒪` lies in `K_𝒪(1) = TauCeti.besselCongruenceSubgroup ϱ T 𝒪 1`.

## References

The definition of `ν_a(v, β)` and the plan of the proofs follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`
(declarations `New.Floors.TraceOne.heisenbergElem`, `New.Floors.FloorGroups.heisenbergElem_mulVec`,
`New.Floors.FloorGroups.mul_heisenbergElem`,
`New.Floors.FloorGroups.heisenbergElem_mem_floorUnipotent`,
`New.Floors.FloorGroups.exists_heisenbergElem_mulVec_eq`,
`New.Floors.FloorGroups.exists_eq_heisenbergElem_of_mem`,
`New.Floors.FloorGroups.bijOn_mulVec_eStar`,
`New.Floors.FloorGroups.exists_heisenbergElem_mem_floorGroup`,
`New.Floors.FloorGroups.exists_floorGroup_mul_floorUnipotent`,
`New.Floors.FloorGroups.exists_floorGroup_mul_unipotentBelow`,
`New.Floors.FloorGroups.existsUnique_prod_of_mem_unipotentBelow`,
`New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`, `New.mem_besselS`), and file
`src/Lib/DiscreteSeries/Bruhat/BigCell.lean` (declaration `New.Filling.heisenbergElem_mem_intGL`,
for the integrality of the elements of `𝒩_a`). The floor change of variables is written here from
`TauCeti.bijOn_mulVec_eStar_floorUnipotent`.
* M. Eichler, *Quadratische Formen und orthogonale Gruppen*, Grundlehren der mathematischen
  Wissenschaften 63, Springer (1952), for Eichler transformations.
-/

public section

open Matrix

namespace TauCeti

/-! ### The Siegel transformations `S(e_a, v, c)` -/

section SiegelAction

variable {R μ : Type*} [CommRing R] [StarRing R] [Fintype μ] [DecidableEq μ]
  {ϱ : ℕ} {T : Matrix μ μ R} {a : Fin ϱ}

/-- The Siegel transformation `S(e_a, v, c)` of the split form sends `w` to
`w + w(e*_a) v + (c w(e*_a) - h(v, w)) e_a`. -/
theorem siegelTransvection_single_inl_mulVec (v : SplitIndex ϱ μ → R) (c : R)
    (w : SplitIndex ϱ μ → R) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c *ᵥ w =
      w + w (.inr (.inr a)) • v +
        (c * w (.inr (.inr a)) - star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  rw [siegelTransvection_mulVec, starRingEnd_comp_eq_star, starRingEnd_comp_eq_star,
    star_single_inl_dotProduct_splitGram_mulVec]
  module

/-- The Siegel transformation `S(e_a, v, c)` of the split form sends `e*_a` to
`e*_a + v + (c - star v(e_a)) e_a`. -/
theorem siegelTransvection_single_inl_mulVec_single_eStar (v : SplitIndex ϱ μ → R) (c : R) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c *ᵥ
        Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + v + (c - star (v (.inl a))) • Pi.single (.inl a) 1 := by
  rw [siegelTransvection_single_inl_mulVec, Pi.single_eq_same, one_smul, mul_one,
    dotProduct_mulVec, dotProduct_single_one, vecMul_splitGram_apply_eStar, Pi.star_apply]

/-- The entry `(i, j)` of the Siegel transformation `S(e_a, v, c)` of the split form is
`δ_{ij} + δ_{e*_a, j} (v_i + c δ_{i, e_a}) - (star v J)_j δ_{i, e_a}`, where `J` is the Gram
matrix of the split form. -/
theorem siegelTransvection_single_inl_apply (v : SplitIndex ϱ μ → R) (c : R)
    (i j : SplitIndex ϱ μ) :
    (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v c i j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j +
        (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) (.inr (.inr a)) j *
          (v i + c * (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inl a)) -
        (star v ᵥ* splitGram ϱ T) j *
          (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i (.inl a) := by
  have h := congrFun (siegelTransvection_single_inl_mulVec (T := T) (a := a) v c (Pi.single j 1)) i
  rw [mulVec_single_one, col_apply] at h
  rw [h, dotProduct_mulVec (star v) _ (Pi.single j 1), dotProduct_single_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  ring

end SiegelAction

section SplitIndex

variable {R μ : Type*} [CommRing R] [StarRing R] [Fintype μ] [DecidableEq μ]
  {ϱ : ℕ} {T : Matrix μ μ R}

/-- **The Heisenberg element of floor `a`**: the Siegel transformation `S(e_a, v, β - τ * h(v, v))`
in `Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)`. -/
def floorHeisenbergElement (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    unitaryGroupOf (splitGram ϱ T) :=
  unitaryGroupOf.siegelTransvection (isHermitian_hyperbolicGram hT)
    (by rw [star_single_inl_dotProduct_splitGram_mulVec T a, Pi.single_eq_of_ne (by simp)])
    (by rw [star_single_inl_dotProduct_splitGram_mulVec, hv])
    ((isHermitian_hyperbolicGram hT).sub_mul_norm_add_star_add_norm hτ hβ v)

/-- Equal parameters yield equal floor Heisenberg elements. -/
theorem floorHeisenbergElement_congr (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v v' : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0)
    (hv' : v' (.inr (.inr a)) = 0) {β β' : R} (hβ : star β = -β) (hβ' : star β' = -β')
    (hvv' : v = v') (hββ' : β = β') :
    floorHeisenbergElement hT hτ a hv hβ = floorHeisenbergElement hT hτ a hv' hβ' := by
  subst hvv' hββ'
  rfl

/-- Explicit action of `TauCeti.floorHeisenbergElement` on a vector `w`. -/
theorem floorHeisenbergElement_mulVec (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β)
    (w : SplitIndex ϱ μ → R) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ w =
      w + w (.inr (.inr a)) • v + ((β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) * w (.inr (.inr a)) -
        star v ⬝ᵥ splitGram ϱ T *ᵥ w) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection,
    siegelTransvection_single_inl_mulVec]

/-- Action of `TauCeti.floorHeisenbergElement` on the basis vector `e*_a`. -/
theorem floorHeisenbergElement_mulVec_single_eStar (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0)
    {β : R} (hβ : star β = -β) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ Pi.single (.inr (.inr a)) 1 =
      Pi.single (.inr (.inr a)) 1 + v +
        (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v) - star (v (.inl a))) • Pi.single (.inl a) 1 := by
  rw [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection,
    siegelTransvection_single_inl_mulVec_single_eStar]

/-- For `w` with no coordinate at `e*_a`, the split form `h(ζ, ν_a(v, β) w)` is
`h(ζ, w) - ζ(e*_a)* h(v, w)`: the element `ν_a(v, β)` moves `w` by `-h(v, w) e_a`. -/
theorem star_dotProduct_splitGram_mulVec_floorHeisenbergElement_mulVec (hT : T.IsHermitian)
    {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ) {v : SplitIndex ϱ μ → R}
    (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) (ζ : SplitIndex ϱ μ → R)
    {w : SplitIndex ϱ μ → R} (hw : w (.inr (.inr a)) = 0) :
    star ζ ⬝ᵥ splitGram ϱ T *ᵥ ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ w =
      star ζ ⬝ᵥ splitGram ϱ T *ᵥ w - star (ζ (.inr (.inr a))) * (star v ⬝ᵥ splitGram ϱ T *ᵥ w) := by
  rw [floorHeisenbergElement_mulVec, hw]
  simp only [zero_smul, add_zero, mul_zero, zero_sub, neg_smul, mulVec_add, mulVec_neg,
    mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    star_dotProduct_splitGram_mulVec_single_inl]
  ring

/-- Explicit matrix entries of `TauCeti.floorHeisenbergElement`. -/
theorem floorHeisenbergElement_apply (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β)
    (i j : SplitIndex ϱ μ) :
    ((floorHeisenbergElement hT hτ a hv hβ : GL (SplitIndex ϱ μ) R) :
        Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j =
      (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) i j + (if j = .inr (.inr a) then v i else 0)
        + (if i = .inl a then (if j = .inr (.inr a) then β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)
          else 0) - star v ⬝ᵥ splitGram ϱ T *ᵥ Pi.single j 1 else 0) := by
  simpa only [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    eq_comm (a := (Sum.inr (Sum.inr a) : SplitIndex ϱ μ)),
    eq_comm (a := (Sum.inl a : SplitIndex ϱ μ))] using
    congrFun (floorHeisenbergElement_mulVec hT hτ a hv hβ (Pi.single j 1)) i

/-- The floor Heisenberg element with `v = 0` and `β = 0` is the identity `1`. -/
@[simp]
theorem floorHeisenbergElement_zero (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1)
    (a : Fin ϱ) :
    floorHeisenbergElement hT hτ a (v := 0) rfl (β := 0)
      (by simp only [star_zero, neg_zero]) = 1 := by
  ext i j
  simp [floorHeisenbergElement_apply]

/-- **The Heisenberg group law** on floor `a`:
`ν_a(v, β) * ν_a(v', β') = ν_a(v + v', β + β' + τ * h(v', v) - star (τ * h(v', v)))`. -/
theorem floorHeisenbergElement_mul_floorHeisenbergElement (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v v' : SplitIndex ϱ μ → R}
    (hv : v (.inr (.inr a)) = 0) (hv' : v' (.inr (.inr a)) = 0)
    {β β' : R} (hβ : star β = -β) (hβ' : star β' = -β') :
    floorHeisenbergElement hT hτ a hv hβ * floorHeisenbergElement hT hτ a hv' hβ' =
      floorHeisenbergElement hT hτ a (v := v + v') (by simp only [Pi.add_apply, hv, hv', add_zero])
        (β := β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v))))
        (by simp only [star_add, star_sub, star_star, hβ, hβ']; abel) := by
  have hmul := siegelTransvection_mul_siegelTransvection (Q := splitGram ϱ T) (σ := starRingEnd R)
    (ε := 1) (u := Pi.single (.inl a) 1) (w₁ := v) (w₂ := v')
    (by rw [starRingEnd_comp_eq_star, star_single_inl_dotProduct_splitGram_mulVec,
      Pi.single_eq_of_ne (by simp)])
    (by rw [starRingEnd_comp_eq_star, star_single_inl_dotProduct_splitGram_mulVec, hv'])
    (by rw [starRingEnd_comp_eq_star, ← (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm,
      star_single_inl_dotProduct_splitGram_mulVec, hv, star_zero])
    (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) (β' - τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v'))
  rw [starRingEnd_comp_eq_star] at hmul
  have hc : (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)) +
      (β' - τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v')) - 1 * (star v ⬝ᵥ splitGram ϱ T *ᵥ v') =
      β + β' + (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v) -
        star (τ * (star v' ⬝ᵥ splitGram ϱ T *ᵥ v))) -
        τ * (star (v + v') ⬝ᵥ splitGram ϱ T *ᵥ (v + v')) := by
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, star_mul',
      (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm v' v]
    linear_combination (star v ⬝ᵥ splitGram ϱ T *ᵥ v') * hτ
  ext i j
  simpa only [floorHeisenbergElement, Subgroup.coe_mul, Units.val_mul,
    unitaryGroupOf.val_siegelTransvection, hc] using congrFun₂ hmul i j

/-- The inverse of `ν_a(v, β)` is `ν_a(-v, -β + (τ * h(v, v) - star (τ * h(v, v))))`
(which simplifies to `ν_a(-v, -β)` when `star τ = τ`). -/
theorem floorHeisenbergElement_inv (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    (floorHeisenbergElement hT hτ a hv hβ)⁻¹ =
      floorHeisenbergElement hT hτ a (v := -v) (by simp only [Pi.neg_apply, hv, neg_zero])
        (β := -β + (τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v) -
          star (τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v))))
        (by simp only [star_add, star_neg, star_sub, star_star, hβ]; abel) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [floorHeisenbergElement_mul_floorHeisenbergElement]
  convert floorHeisenbergElement_zero hT hτ a using 2
  · exact add_neg_cancel v
  · simp only [star_neg, neg_dotProduct, mul_neg, star_neg]
    abel

/-- **The parameters of a floor Heisenberg element are unique** when `v` and `v'` vanish at `e_a`:
`ν_a(v, β) = ν_a(v', β')` exactly when `v = v'` and `β = β'`. -/
@[simp]
theorem floorHeisenbergElement_inj (hT : T.IsHermitian) {τ : R} (hτ : τ + star τ = 1) (a : Fin ϱ)
    {v v' : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) (hv' : v' (.inr (.inr a)) = 0)
    (hva : v (.inl a) = 0) (hva' : v' (.inl a) = 0) {β β' : R} (hβ : star β = -β)
    (hβ' : star β' = -β') :
    floorHeisenbergElement hT hτ a hv hβ = floorHeisenbergElement hT hτ a hv' hβ' ↔
      v = v' ∧ β = β' := by
  refine ⟨fun h ↦ ?_, fun ⟨hvv, hββ⟩ ↦ by subst hvv hββ; rfl⟩
  -- Compare the images of `e*_a`: `v` is their part off `e*_a` and `e_a`, and `β - τ h(v, v)`
  -- their entry at `e_a`.
  have he := floorHeisenbergElement_mulVec_single_eStar hT hτ a hv hβ
  rw [h, floorHeisenbergElement_mulVec_single_eStar, hva, hva', star_zero, sub_zero,
    sub_zero] at he
  obtain rfl : v = v' := by
    ext i
    by_cases hi : i = .inl a
    · rw [hi, hva, hva']
    · simpa [Pi.single_apply, hi] using (congrFun he i).symm
  have hea := congrFun he (.inl a)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (.inl a : SplitIndex ϱ μ) ≠ .inr (.inr a) by simp), hva, add_zero,
    zero_add, mul_one, sub_left_inj] at hea
  exact ⟨rfl, hea.symm⟩

/-- Conjugation of a floor Heisenberg element by an isometry `s` fixing `e_a`:
`s * ν_a(v, β) = ν_a(s *ᵥ v, β) * s`. -/
theorem _root_.Matrix.IsHermitian.mul_floorHeisenbergElement (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : ((s : GL (SplitIndex ϱ μ) R) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ
      Pi.single (.inl a) 1 = Pi.single (.inl a) 1)
    {v : SplitIndex ϱ μ → R} (hv : v (.inr (.inr a)) = 0) {β : R} (hβ : star β = -β) :
    s * floorHeisenbergElement hT hτ a hv hβ =
      floorHeisenbergElement hT hτ a
        (v := ((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v)
        (by
          rw [← star_single_inl_dotProduct_splitGram_mulVec (T := T) (a := a)
            (w := ((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v), ← hs,
            mem_unitaryGroupOf_iff_forall_dotProduct.1 s.property,
            star_single_inl_dotProduct_splitGram_mulVec, hv]) hβ * s := by
  have hg : (((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R).map (starRingEnd R))ᵀ *
      splitGram ϱ T * ((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) = splitGram ϱ T := by
    rw [transpose_map_starRingEnd, ← star_eq_conjTranspose]
    exact mem_unitaryGroupOf_iff.1 s.property
  have hnorm : star (((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v) ⬝ᵥ
      splitGram ϱ T *ᵥ (((s : GL (SplitIndex ϱ μ) R) : Matrix _ _ R) *ᵥ v) =
      star v ⬝ᵥ splitGram ϱ T *ᵥ v :=
    mem_unitaryGroupOf_iff_forall_dotProduct.1 s.property v v
  have hmul := mul_siegelTransvection (Q := splitGram ϱ T) (σ := starRingEnd R) (ε := 1)
    (u := Pi.single (.inl a) 1) hg v (β - τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v))
  rw [hs] at hmul
  ext i j
  simpa only [floorHeisenbergElement, Subgroup.coe_mul, Units.val_mul,
    unitaryGroupOf.val_siegelTransvection, hnorm] using congrFun₂ hmul i j

end SplitIndex

/-! ### The Siegel transformations `S(e_a, v, c)` in `𝒩_a` -/

section Siegel

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {a : Fin ϱ}

/-- **The Siegel transformation `S(e_a, v, c)` lies in `𝒩_a`** for a vector `v` vanishing on the
floors below `a` (and at `e*_a`, as `h(e_a, v) = v(e*_a) = 0`). -/
theorem siegelTransvection_single_inl_mem_floorUnipotent (hJ : (splitGram ϱ T).IsHermitian)
    (hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0) {v : BesselIndex ϱ κ → R}
    (hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0) {c : R}
    (hc : c + star c + star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0) (hv : ∀ i, besselFloor i < a → v i = 0) :
    unitaryGroupOf.siegelTransvection hJ hx hxv hc ∈ floorUnipotent ϱ T a := by
  have hva : v (.inr (.inr a)) = 0 := by rwa [star_single_inl_dotProduct_splitGram_mulVec] at hxv
  -- The entries of `v` at the `e*_b`, `b ≤ a`, vanish.
  have hv_le {b : Fin ϱ} (hb : b ≤ a) : v (.inr (.inr b)) = 0 :=
    (eq_or_lt_of_le hb).elim (by rintro rfl; exact hva) fun hb ↦ hv _ (by simpa using hb)
  -- The entries of `star v J` vanish on the floors at most `a`, except at `e*_a`.
  have hvJ {j : BesselIndex ϱ κ} (hj : besselFloor j ≤ a) (hja : j ≠ .inr (.inr a)) :
      (star v ᵥ* splitGram ϱ T) j = 0 := by
    rcases j with b | (k | ⟨⟩) | b
    · rw [vecMul_splitGram_apply_inl, Pi.star_apply, hv_le (by simpa using hj), star_zero]
    · simp at hj; omega
    · simp at hj; omega
    · have hb : b < a := lt_of_le_of_ne (by simpa using hj) fun h ↦ hja (by rw [h])
      rw [vecMul_splitGram_apply_eStar, Pi.star_apply, hv _ (by simpa using hb), star_zero]
  refine mem_floorUnipotent.2 ⟨(mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦ ?_,
    mem_unipotentBelow.2 fun i j hij ↦ ?_⟩
  · have hj' : (.inr (.inr a) : BesselIndex ϱ κ) ≠ j := by rintro rfl; simp at hj
    rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_single_inl_apply,
      one_apply_ne hj', hvJ hj.le hj'.symm]
    ring
  · rw [unitaryGroupOf.val_siegelTransvection, siegelTransvection_single_inl_apply]
    by_cases hj : j = .inr (.inr a)
    · -- The column `e*_a` has level `2ϱ - a`, so the row `i` is some `e*_b` with `b ≤ a`.
      subst hj
      obtain ⟨b, rfl⟩ : ∃ b : Fin ϱ, i = .inr (.inr b) := by
        rcases i with b | (k | ⟨⟩) | b
        on_goal 4 => exact ⟨b, rfl⟩
        all_goals
          simp only [besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
            splitLevel_inl, splitLevel_middle, splitLevel_eStar] at hij
          split_ifs at hij <;> omega
      have hb : b ≤ a := by
        simp only [besselFloor_eStar, splitLevel_eStar] at hij
        rw [Fin.le_iff_val_le_val]
        split_ifs at hij <;> omega
      rw [hv_le hb, one_apply_ne (by simp : (.inr (.inr b) : BesselIndex ϱ κ) ≠ .inl a)]
      ring
    · rw [one_apply_ne (Ne.symm hj)]
      by_cases hi : i = .inl a
      · -- The row `e_a` has level `a`, so the column `j` has floor at most `a`.
        subst hi
        have hj' : besselFloor j ≤ a := by
          rcases j with b | (k | ⟨⟩) | b <;>
            simp only [besselFloor_inl, besselFloor_x, besselFloor_z, besselFloor_eStar,
              splitLevel_inl, splitLevel_middle, splitLevel_eStar] at hij ⊢ <;>
            split_ifs at hij <;> omega
        rw [hvJ hj' hj]
        ring
      · rw [one_apply_ne hi]
        ring

/-- An isotropic vector `y` supported on the floors at least `a` with `h(e_a, y) = 1` is the
image of `e*_a` under the Siegel transformation `S(e_a, v, y(e_a))`, where `v` is the part of `y`
on the floors above `a`, and `y(e_a) + star y(e_a) + h(v, v) = 0`. -/
theorem exists_siegelTransvection_single_inl_mulVec_eStar_eq (hT : T.IsHermitian)
    {y : BesselIndex ϱ κ → R} (h₀ : ∀ j, besselFloor j < a → y j = 0)
    (h₁ : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1)
    (h₂ : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
    ∃ v : BesselIndex ϱ κ → R, (∀ i, besselFloor i ≤ a → v i = 0) ∧
      y (.inl a) + star (y (.inl a)) + star v ⬝ᵥ splitGram ϱ T *ᵥ v = 0 ∧
      (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) v (y (.inl a)) *ᵥ
        Pi.single (.inr (.inr a)) 1 = y := by
  rw [star_single_inl_dotProduct_splitGram_mulVec] at h₁
  -- Write `y = x + v` with `x = e*_a + y(e_a) e_a` on the floor `a` and `v` on the floors above.
  set x : BesselIndex ϱ κ → R :=
    Pi.single (.inr (.inr a)) 1 + y (.inl a) • Pi.single (.inl a) 1 with hx_def
  have hx (i : BesselIndex ϱ κ) (hi : (a : ℕ) < besselFloor i) : x i = 0 := by
    have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
    have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
    simp [x, h₁, h₂]
  have hv (i : BesselIndex ϱ κ) (hi : besselFloor i ≤ a) : (y - x) i = 0 := by
    rcases lt_or_eq_of_le hi with hi | hi
    · have h₁ : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
      have h₂ : i ≠ .inl a := by rintro rfl; simp at hi
      simp [x, h₀ i hi, h₁, h₂]
    · rcases i with b | (k | ⟨⟩) | b
      · obtain rfl : b = a := Fin.ext (by simpa using hi)
        simp [x]
      · simp only [besselFloor_x] at hi
        omega
      · simp only [besselFloor_z] at hi
        omega
      · obtain rfl : b = a := Fin.ext (by simpa using hi)
        simp [x, h₁]
  set v := y - x
  have hy : y = x + v := (add_sub_cancel x y).symm
  clear_value v x
  -- Isotropy of `y` gives `y(e_a) + star y(e_a) + h(v, v) = 0`, as `v` is orthogonal to `x`.
  have hvx : star v ⬝ᵥ splitGram ϱ T *ᵥ x = 0 :=
    star_dotProduct_splitGram_mulVec_eq_zero_of_besselFloor T a.is_lt hv hx
  have hxv : star x ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
    rw [← (isHermitian_hyperbolicGram hT).star_dotProduct_mulVec_comm, hvx, star_zero]
  have hxx : star x ⬝ᵥ splitGram ϱ T *ᵥ x = y (.inl a) + star (y (.inl a)) := by
    simp [hx_def, splitGram_mulVec_apply_inl, splitGram_mulVec_apply_eStar]
  refine ⟨v, hv, ?_, ?_⟩
  · rw [← h₂, ← hxx, hy]
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, hxv, hvx]
    ring
  · rw [siegelTransvection_single_inl_mulVec_single_eStar, hv _ (by simp), star_zero, sub_zero]
    conv_rhs => rw [hy, hx_def]
    module

end Siegel

section FloorUnipotent

variable {R κ : Type*} [CommRing R] [StarRing R] [Fintype κ] [DecidableEq κ]
  {ϱ : ℕ} {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- A floor Heisenberg element of floor `a` lies in `TauCeti.floorUnipotent ϱ T a` when `v`
vanishes on floors `< a` (as well as at `e*_a`). -/
theorem floorHeisenbergElement_mem_floorUnipotent (hT : T.IsHermitian) {τ : R}
    (hτ : τ + star τ = 1) (a : Fin ϱ) {v : BesselIndex ϱ κ → R} (hv : v (.inr (.inr a)) = 0)
    (hv_lt : ∀ i, besselFloor i < a → v i = 0) {β : R} (hβ : star β = -β) :
    floorHeisenbergElement hT hτ a hv hβ ∈ floorUnipotent ϱ T a :=
  siegelTransvection_single_inl_mem_floorUnipotent _ _ _ _ hv_lt

/-- An element of `𝒩_a` has no entry `(f_b, f_{b+1})` just above the diagonal of the frame block
other than the one at `b = a`: the columns `f_c`, `c ≤ a`, are those of `1`, and so are the
entries between basis vectors of floor above `a`. -/
theorem apply_besselFrame_castSucc_besselFrame_succ_of_mem_floorUnipotent {a b : Fin ϱ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorUnipotent ϱ T a) (hba : b ≠ a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
      (besselFrame b.castSucc) (besselFrame b.succ) = 0 := by
  obtain ⟨hH, hU⟩ := mem_floorUnipotent.1 hs
  have h_ne : besselFrame (κ := κ) b.castSucc ≠ besselFrame b.succ :=
    besselFrame_injective.ne (Fin.castSucc_lt_succ (i := b)).ne
  rcases lt_or_gt_of_ne hba with hlt | hgt
  · -- the column `f_{b+1} = e_{b+1}`, `b + 1 ≤ a`, is that of `1`
    have hb : (b : ℕ) + 1 < ϱ := lt_of_le_of_lt (Fin.lt_def.1 hlt) a.isLt
    have h_frame : besselFrame (κ := κ) b.succ = .inl ⟨b + 1, hb⟩ := by
      rw [← besselFrame_castSucc]
      exact congrArg besselFrame (Fin.ext (by simp))
    rcases (Nat.succ_le_of_lt (Fin.lt_def.1 hlt)).lt_or_eq with hlt' | heq
    · rw [(mem_floorFixingSubgroup ϱ T).1 hH _ _ (by simpa [h_frame] using hlt'),
        Matrix.one_apply_ne h_ne]
    · have ha : (⟨b + 1, hb⟩ : Fin ϱ) = a := Fin.ext heq
      rw [h_frame, ha, apply_inl_of_mem_floorUnipotent hs, ← ha, ← h_frame,
        Matrix.one_apply_ne h_ne]
  · -- both basis vectors have floor above `a`, where `𝒩_{<a+1}` agrees with `1`
    refine (mem_unipotentBelow.1 hU _ _ ?_).trans (Matrix.one_apply_ne h_ne)
    have h₁ : ¬besselFloor (besselFrame (κ := κ) b.succ) < a + 1 := by
      rw [besselFloor_besselFrame]
      simp only [Fin.val_succ]
      omega
    have h₂ : ¬besselFloor (besselFrame (κ := κ) b.castSucc) < a + 1 := by
      rw [besselFloor_besselFrame]
      simp only [Fin.val_castSucc]
      omega
    simp only [h₁, h₂, ite_false, le_refl]

/-- On `𝒩_a` the sum `σ₀` of the entries just above the diagonal of the frame block is its entry
`(e_a, f_{a+1})`. -/
theorem besselSimpleRootSum_of_mem_floorUnipotent {a : Fin ϱ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ floorUnipotent ϱ T a) :
    besselSimpleRootSum s =
      ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inl a)
        (besselFrame a.succ) := by
  rw [besselSimpleRootSum_def, Finset.sum_eq_single a
    (fun b _ hba ↦ apply_besselFrame_castSucc_besselFrame_succ_of_mem_floorUnipotent hs hba)
    (by simp), besselFrame_castSucc]

/-- `H_{l+1}` normalises `𝒩_l`. -/
theorem conj_mem_floorUnipotent {l : ℕ} {σ n : unitaryGroupOf (splitGram ϱ T)}
    (hσ : σ ∈ floorFixingSubgroup ϱ T (l + 1)) (hn : n ∈ floorUnipotent ϱ T l) :
    σ * n * σ⁻¹ ∈ floorUnipotent ϱ T l := by
  obtain ⟨hH, hU⟩ := mem_floorUnipotent.1 hn
  have hσ' : σ ∈ floorFixingSubgroup ϱ T l := floorFixingSubgroup_antitone (Nat.le_succ _) hσ
  exact mem_floorUnipotent.2 ⟨mul_mem (mul_mem hσ' hH) (inv_mem hσ'),
    conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hσ hU⟩

/-- Let `σ ∈ H_{a+1}` and `n ∈ 𝒩_a`. The sum `σ₀` of the entries just above the diagonal of the
frame block of `σ n σ⁻¹` is the coordinate at `e_a` of `n σ⁻¹ f_{a+1}`. -/
theorem besselSimpleRootSum_conj_of_mem_floorUnipotent {a : Fin ϱ}
    {σ n : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T (a + 1))
    (hn : n ∈ floorUnipotent ϱ T a) :
    besselSimpleRootSum (σ * n * σ⁻¹) =
      (((n : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        frameOrbitPoint a.succ σ) (.inl a) := by
  have h_conj : σ * n * σ⁻¹ ∈ floorUnipotent ϱ T a := conj_mem_floorUnipotent hσ hn
  have h_entry (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (i j : BesselIndex ϱ κ) :
      M i j = (M *ᵥ Pi.single j 1) i := by
    simp
  rw [besselSimpleRootSum_of_mem_floorUnipotent h_conj, frameOrbitPoint_def,
    h_entry ((σ * n * σ⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R).val,
    Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_apply_inl_of_mem_floorFixingSubgroup hσ (Nat.lt_succ_self _)]

end FloorUnipotent

/-! ### `𝒩_a` is the group of the Heisenberg elements -/

section Parametrisation

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {τ : R} (hT : T.IsHermitian) (hτ : τ + star τ = 1)
  {a : Fin ϱ}

/-- An isotropic vector `y` supported on the floors at least `a` with `h(e_a, y) = 1` is the
image of `e*_a` under a Heisenberg element `ν_a(v, β)`: `v` is the part of `y` on the floors above
`a`, and `β = y(e_a) + τ h(v, v)`. -/
theorem exists_floorHeisenbergElement_mulVec_single_eStar_eq {y : BesselIndex ϱ κ → R}
    (h₀ : ∀ j, besselFloor j < a → y j = 0)
    (h₁ : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1)
    (h₂ : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
    ∃ (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0) (β : R)
      (hβ : star β = -β),
      ((floorHeisenbergElement hT hτ a (hv _ (besselFloor_eStar a).le) hβ :
          GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
        Pi.single (.inr (.inr a)) 1 = y := by
  obtain ⟨v, hv, hiso, hy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
  have hvv := (isHermitian_hyperbolicGram (κ := Fin ϱ) hT).star_dotProduct_mulVec_comm v v
  refine ⟨v, hv, y (.inl a) + τ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v), ?_, ?_⟩
  · rw [star_add, star_mul', hvv]
    linear_combination hiso + (star v ⬝ᵥ splitGram ϱ T *ᵥ v) * hτ
  · rwa [floorHeisenbergElement, unitaryGroupOf.val_siegelTransvection, add_sub_cancel_right]

include hT in
/-- **`𝒩_a` is parametrised by the image of `e*_a`.** Let `T` be hermitian. For `a < ϱ`, the map
`u ↦ u e*_a` is a bijection from `𝒩_a` onto the isotropic vectors `y` supported on the floors at
least `a` with `h(e_a, y) = 1`. -/
theorem bijOn_mulVec_eStar_floorUnipotent (a : Fin ϱ) :
    Set.BijOn (fun u : unitaryGroupOf (splitGram ϱ T) ↦
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
          Pi.single (.inr (.inr a)) 1)
      (floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y = 1} := by
  refine ⟨fun u hu ↦ ?_, fun u hu u' hu' huu' ↦ ?_, fun y ⟨h₀, h₂, h₁⟩ ↦ ?_⟩
  · obtain ⟨hH, hN⟩ := mem_floorUnipotent.1 hu
    exact mulVec_single_eStar_mem_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup
      (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN) hH
  · -- `u⁻¹ u'` lies in `H_{a+1} ∩ 𝒩_{<a+1}`, which is trivial.
    dsimp only at huu'
    obtain ⟨hH', hN'⟩ := mem_floorUnipotent.1 hu'
    refine inv_mul_eq_one.1 (Subgroup.disjoint_def.1
      (disjoint_floorFixingSubgroup_unipotentBelow (a + 1))
      (inv_mul_mem_floorFixingSubgroup_succ
        (unipotentBelow_le_partialUnitriangularSubgroup _ _ hN') hH' hu huu')
      (mul_mem (inv_mem (mem_floorUnipotent.1 hu).2) hN'))
  · obtain ⟨v, hv, hc, hy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
    have hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
        splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0 := by
      rw [star_single_inl_dotProduct_splitGram_mulVec]; simp
    have hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
      rw [star_single_inl_dotProduct_splitGram_mulVec]; exact hv _ (besselFloor_eStar a).le
    exact ⟨_, siegelTransvection_single_inl_mem_floorUnipotent
      (isHermitian_hyperbolicGram hT) hx hxv hc fun i hi ↦ hv i hi.le,
      by dsimp only; rwa [unitaryGroupOf.val_siegelTransvection]⟩

/-- **`𝒩_a` is the group of the Heisenberg elements of the floor `a`.** Let `T` be hermitian and
`τ + star τ = 1`. For `a < ϱ`, an isometry lies in `𝒩_a` exactly when it is `ν_a(v, β)` for a
vector `v` supported on the floors above `a` and some `β` with `star β = -β`. -/
theorem mem_floorUnipotent_iff_exists_eq_floorHeisenbergElement
    {u : unitaryGroupOf (splitGram ϱ T)} :
    u ∈ floorUnipotent ϱ T a ↔ ∃ (v : BesselIndex ϱ κ → R) (hv : ∀ i, besselFloor i ≤ a → v i = 0)
      (β : R) (hβ : star β = -β),
        u = floorHeisenbergElement hT hτ a (hv _ (besselFloor_eStar a).le) hβ := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨h₀, h₂, h₁⟩ := (bijOn_mulVec_eStar_floorUnipotent hT a).mapsTo hu
    obtain ⟨v, hv, β, hβ, hy⟩ := exists_floorHeisenbergElement_mulVec_single_eStar_eq hT hτ h₀ h₁ h₂
    exact ⟨v, hv, β, hβ, (bijOn_mulVec_eStar_floorUnipotent hT a).injOn hu
      (floorHeisenbergElement_mem_floorUnipotent hT hτ a _ (fun i hi ↦ hv i hi.le) hβ) hy.symm⟩
  · rintro ⟨v, hv, β, hβ, rfl⟩
    exact floorHeisenbergElement_mem_floorUnipotent hT hτ a _ (fun i hi ↦ hv i hi.le) hβ

end Parametrisation

/-! ### The Weyl element of one floor and the change of variables `(c, n) ↦ (w_a(c)⁻¹ n)⁻¹ e_a` -/

section FloorWeyl

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- **Floor coordinates of the isotropic vectors.** Let `T` be hermitian and `a < ϱ`. The map
`(c, u) ↦ c (u e*_a)` is a bijection from `Rˣ × 𝒩_a` onto the isotropic vectors `y` supported on
the floors at least `a` for which `h(e_a, y)` is a unit; `c` is recovered as `h(e_a, y)`. -/
theorem bijOn_smul_mulVec_eStar_floorUnipotent (hT : T.IsHermitian) (a : Fin ϱ) :
    Set.BijOn (fun x : Rˣ × unitaryGroupOf (splitGram ϱ T) ↦ (x.1 : R) •
        (((x.2 : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
          Pi.single (.inr (.inr a)) 1))
      (Set.univ ×ˢ floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        IsUnit (star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y)} := by
  have hB := bijOn_mulVec_eStar_floorUnipotent (T := T) hT a
  -- Scaling by a unit `c` multiplies `h(e_a, ·)` by `c` and keeps the other two conditions.
  have hpair (c : R) (y : BesselIndex ϱ κ → R) :
      star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ (c • y) =
        c * (star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y) := by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hiso (c : R) {y : BesselIndex ϱ κ → R} (hy : star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0) :
      star (c • y) ⬝ᵥ splitGram ϱ T *ᵥ (c • y) = 0 := by
    rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, hy, smul_zero, smul_zero]
  refine ⟨fun x hx ↦ ?_, fun x hx x' hx' hxx' ↦ ?_, fun y ⟨h₀, h₂, h₁⟩ ↦ ?_⟩
  · obtain ⟨h₀, h₂, h₁⟩ := hB.mapsTo hx.2
    exact ⟨fun j hj ↦ by dsimp only at h₀ ⊢; rw [Pi.smul_apply, h₀ j hj, smul_zero], hiso _ h₂,
      by rw [hpair, h₁, mul_one]; exact x.1.isUnit⟩
  · -- `h(e_a, ·)` recovers `c`, and then `u e*_a`, which determines `u`.
    dsimp only at hxx'
    have h := congrArg (fun y ↦
      star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y) hxx'
    rw [hpair, hpair, (hB.mapsTo hx.2).2.2, (hB.mapsTo hx'.2).2.2, mul_one, mul_one] at h
    have hc : x.1 = x'.1 := Units.ext h
    rw [hc] at hxx'
    exact Prod.ext hc (hB.injOn hx.2 hx'.2 (x'.1.isUnit.smul_left_cancel.1 hxx'))
  · -- Divide `y` by `c = h(e_a, y)` and parametrise the quotient by `𝒩_a`.
    set c := h₁.unit
    obtain ⟨u, hu, hyu⟩ := hB.surjOn (show ((c⁻¹ : Rˣ) : R) • y ∈ _ from
      ⟨fun j hj ↦ by rw [Pi.smul_apply, h₀ j hj, smul_zero], hiso _ h₂,
        by rw [hpair]; exact c.inv_mul⟩)
    refine ⟨(c, u), ⟨Set.mem_univ _, hu⟩, ?_⟩
    dsimp only at hyu ⊢
    rw [hyu, smul_smul, c.mul_inv, one_smul]

/-- **The floor change of variables.** Let `T` be hermitian and `a < ϱ`. The map
`(c, n) ↦ (w_a(c)⁻¹ n)⁻¹ e_a = c (n⁻¹ e*_a)` is a bijection from `Rˣ × 𝒩_a` onto the isotropic
vectors `y` supported on the floors at least `a` for which `h(e_a, y)` is a unit. -/
theorem bijOn_inv_floorWeylElement_mul_inv_mulVec_single_inl (hT : T.IsHermitian) (a : Fin ϱ) :
    Set.BijOn (fun x : Rˣ × unitaryGroupOf (splitGram ϱ T) ↦
        ((((floorWeylElement T a x.1)⁻¹ * x.2)⁻¹ : unitaryGroupOf (splitGram ϱ T)) :
          GL (BesselIndex ϱ κ) R) *ᵥ (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R))
      (Set.univ ×ˢ floorUnipotent ϱ T a)
      {y | (∀ j, besselFloor j < a → y j = 0) ∧ star y ⬝ᵥ splitGram ϱ T *ᵥ y = 0 ∧
        IsUnit (star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ y)} := by
  -- `(c, n) ↦ (c, n⁻¹)` is a bijection of `Rˣ × 𝒩_a` onto itself.
  have hinv : Set.BijOn (fun x : Rˣ × unitaryGroupOf (splitGram ϱ T) ↦ (x.1, x.2⁻¹))
      (Set.univ ×ˢ floorUnipotent ϱ T a) (Set.univ ×ˢ floorUnipotent ϱ T a) :=
    ⟨fun x hx ↦ ⟨hx.1, inv_mem hx.2⟩, fun x _ x' _ h ↦ by simpa [Prod.ext_iff] using h,
      fun x hx ↦ ⟨(x.1, x.2⁻¹), ⟨hx.1, inv_mem hx.2⟩, by simp⟩⟩
  refine ((bijOn_smul_mulVec_eStar_floorUnipotent hT a).comp hinv).congr fun x _ ↦ ?_
  -- `(w⁻¹ n)⁻¹ e_a = c n⁻¹ e*_a`
  symm
  dsimp only [Function.comp_apply]
  rw [← floorSectionPoint_def, ← frameOrbitPoint_floorWeylElement_inv_mul, frameOrbitPoint_def,
    besselFrame_castSucc]

end FloorWeyl

/-! ### Integrality of the elements of `𝒩_a` -/

section Integrality

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {𝒪 : Subring R}

/-- Let `𝒪` be a subring stable under `star` such that the Gram matrix `J` of the split form has
entries in `𝒪`, and let `T` be hermitian. An element `ν` of `𝒩_a` whose image `ν e*_a` of `e*_a`
has entries in `𝒪` lies in `K_𝒪(1)`. -/
theorem mem_besselCongruenceSubgroup_one_of_mem_floorUnipotent (hT : T.IsHermitian)
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ𝒪 : splitGram ϱ T ∈ 𝒪.matrix) {a : Fin ϱ}
    {ν : unitaryGroupOf (splitGram ϱ T)}
    (hν : ν ∈ floorUnipotent ϱ T a)
    (hy : ∀ i, (((ν : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      Pi.single (.inr (.inr a)) 1) i ∈ 𝒪) :
    ν ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  set y := ((ν : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
    Pi.single (.inr (.inr a)) 1
  have h_single (k i : BesselIndex ϱ κ) : (Pi.single k 1 : BesselIndex ϱ κ → R) i ∈ 𝒪 := by
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_one (i k : BesselIndex ϱ κ) : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) i k ∈ 𝒪 :=
    by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  -- `ν` is the Siegel transformation `S(e_a, v, y(e_a))` that sends `e*_a` to `y`
  have hmem : y ∈ _ := (bijOn_mulVec_eStar_floorUnipotent hT a).mapsTo hν
  obtain ⟨h₀, h₂, h₁⟩ := hmem
  obtain ⟨v, hv, hc, hSy⟩ := exists_siegelTransvection_single_inl_mulVec_eStar_eq hT h₀ h₁ h₂
  have hx : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) 1 = 0 := by
    rw [star_single_inl_dotProduct_splitGram_mulVec]; simp
  have hxv : star (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) ⬝ᵥ splitGram ϱ T *ᵥ v = 0 := by
    rw [star_single_inl_dotProduct_splitGram_mulVec]; exact hv _ (besselFloor_eStar a).le
  have hνS : ν = unitaryGroupOf.siegelTransvection (isHermitian_hyperbolicGram hT) hx hxv hc :=
    (bijOn_mulVec_eStar_floorUnipotent hT a).injOn hν
      (siegelTransvection_single_inl_mem_floorUnipotent (isHermitian_hyperbolicGram hT) hx hxv hc
        fun i hi ↦ hv i hi.le)
      (by rw [unitaryGroupOf.val_siegelTransvection, hSy])
  -- `v = y - e*_a - y(e_a) e_a` has entries in `𝒪`
  have hv𝒪 (i : BesselIndex ϱ κ) : v i ∈ 𝒪 := by
    have h := congrFun hSy i
    rw [siegelTransvection_single_inl_mulVec_single_eStar, hv _ (by simp), star_zero,
      sub_zero] at h
    have h' : v i = y i - (Pi.single (.inr (.inr a)) 1 : BesselIndex ϱ κ → R) i -
        y (.inl a) * (Pi.single (.inl a) 1 : BesselIndex ϱ κ → R) i := by
      rw [← h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h']
    exact sub_mem (sub_mem (hy i) (h_single _ _)) (mul_mem (hy _) (h_single _ _))
  -- `S(e_a, w, c)` is integral for integral `w`, `c`; so are `ν` and `ν⁻¹ = S(e_a, -v, star c)`
  have hS (w : BesselIndex ϱ κ → R) (hw : ∀ i, w i ∈ 𝒪) {c : R} (hc : c ∈ 𝒪) :
      (splitGram ϱ T).siegelTransvection (starRingEnd R) 1 (Pi.single (.inl a) 1) w c ∈
        𝒪.matrix := by
    refine Subring.mem_matrix.2 fun i k ↦ ?_
    rw [siegelTransvection_single_inl_apply]
    have hwJ : (star w ᵥ* splitGram ϱ T) k ∈ 𝒪 :=
      sum_mem fun m _ ↦ mul_mem (h𝒪 _ (hw m)) (Subring.mem_matrix.1 hJ𝒪 m k)
    exact sub_mem (add_mem (h_one _ _)
      (mul_mem (h_one _ _) (add_mem (hw i) (mul_mem hc (h_one _ _))))) (mul_mem hwJ (h_one _ _))
  refine mem_besselCongruenceSubgroup_one.2 ⟨?_, ?_⟩
  · rw [hνS, unitaryGroupOf.val_siegelTransvection]
    exact hS v hv𝒪 (hy _)
  · rw [hνS, unitaryGroupOf.val_inv_siegelTransvection]
    exact hS (-v) (fun i ↦ neg_mem (hv𝒪 i)) (h𝒪 _ (hy _))

end Integrality

/-! ### The factorisation of `𝒩_{<j}`, and the Bessel subgroup -/

section Factorisation

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (hT : T.IsHermitian)

include hT in
/-- **Peeling off the floor `l`.** An element of `Q_{l+1} ∩ H_l` is `γ ν` with `γ ∈ H_{l+1}` and
`ν ∈ 𝒩_l`. -/
theorem exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hQ : s ∈ partialUnitriangularSubgroup ϱ T (l + 1))
    (hH : s ∈ floorFixingSubgroup ϱ T l) :
    ∃ γ ∈ floorFixingSubgroup ϱ T (l + 1), ∃ ν ∈ floorUnipotent ϱ T l, s = γ * ν := by
  by_cases hl : l < ϱ
  swap
  · -- The floor `l` has no hyperbolic pair.
    exact ⟨s, mem_floorFixingSubgroup_succ hQ hH fun b hb ↦ absurd (hb ▸ b.is_lt) hl, 1,
      one_mem _, (mul_one s).symm⟩
  obtain ⟨a, rfl⟩ : ∃ a : Fin ϱ, (a : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
  have hQ' := inv_mem hQ
  have hH' := inv_mem hH
  -- The vector `s⁻¹ e*_a` is `ν e*_a` for some `ν ∈ 𝒩_a`; then `ν⁻¹ s⁻¹ ∈ H_{a+1}`.
  obtain ⟨ν, hν, hνs⟩ := (bijOn_mulVec_eStar_floorUnipotent hT a).surjOn
    (mulVec_single_eStar_mem_of_mem_partialUnitriangularSubgroup_of_mem_floorFixingSubgroup hQ' hH')
  refine ⟨s * ν, ?_, ν⁻¹, inv_mem hν, (mul_inv_cancel_right s ν).symm⟩
  rw [← Subgroup.inv_mem_iff, _root_.mul_inv_rev]
  exact inv_mul_mem_floorFixingSubgroup_succ hQ' hH' hν hνs

include hT in
/-- Every element of `Q_j` is `γ ν` with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`. -/
theorem exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow {j : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T j) :
    ∃ γ ∈ floorFixingSubgroup ϱ T j, ∃ ν ∈ unipotentBelow ϱ T j, s = γ * ν := by
  induction j generalizing s with
  | zero => exact ⟨s, by simp, 1, one_mem _, (mul_one s).symm⟩
  | succ j ih =>
    obtain ⟨γ, hγ, ν, hν, rfl⟩ := ih (partialUnitriangularSubgroup_antitone j.le_succ hs)
    have hν' : ν ∈ unipotentBelow ϱ T (j + 1) := unipotentBelow_monotone j.le_succ hν
    have hγQ : γ ∈ partialUnitriangularSubgroup ϱ T (j + 1) :=
      (Subgroup.mul_mem_cancel_right _ (unipotentBelow_le_partialUnitriangularSubgroup _ _ hν)).1 hs
    obtain ⟨γ', hγ', μ, hμ, rfl⟩ :=
      exists_mem_floorFixingSubgroup_mul_mem_floorUnipotent hT hγQ hγ
    exact ⟨γ', hγ', μ * ν, mul_mem (mem_floorUnipotent.1 hμ).2 hν', mul_assoc _ _ _⟩

include hT in
/-- **`𝒩_{<j} = 𝒩_0 ⋯ 𝒩_{j-1}` with unique factors.** Let `T` be hermitian. Every element `u` of
`𝒩_{<j}` is a product `u₀ u₁ ⋯ u_{j-1}` with `u_l ∈ 𝒩_l`, and the factors are unique. -/
theorem existsUnique_prod_ofFn_of_mem_unipotentBelow {j : ℕ} {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ unipotentBelow ϱ T j) :
    ∃! x : Fin j → unitaryGroupOf (splitGram ϱ T),
      (∀ l : Fin j, x l ∈ floorUnipotent ϱ T l) ∧ u = (List.ofFn x).prod := by
  induction j generalizing u with
  | zero =>
    have h₁ : u = 1 := Subgroup.disjoint_def.1
      (disjoint_floorFixingSubgroup_unipotentBelow 0) (by simp) hu
    exact ⟨Fin.elim0, ⟨fun l ↦ l.elim0, by simp [h₁]⟩, fun x _ ↦ funext fun l ↦ l.elim0⟩
  | succ j ih =>
    -- Write `u⁻¹ = γ ν` with `γ ∈ H_j` and `ν ∈ 𝒩_{<j}`. As `H_j ∩ 𝒩_{<j}` is trivial, the last
    -- factor of `u = ν⁻¹ γ⁻¹` is `γ⁻¹` and the others are the factors of `ν⁻¹`.
    obtain ⟨γ, hγ, ν, hν, h_inv⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT
      (unipotentBelow_le_partialUnitriangularSubgroup _ _ (inv_mem hu))
    have h_eq : u = ν⁻¹ * γ⁻¹ := by rw [← _root_.mul_inv_rev, ← h_inv, inv_inv]
    have hγN : γ⁻¹ ∈ unipotentBelow ϱ T (j + 1) :=
      (Subgroup.mul_mem_cancel_left _ (inv_mem (unipotentBelow_monotone j.le_succ hν))).1
        (h_eq ▸ hu)
    obtain ⟨y, ⟨hy_mem, hy_prod⟩, hy_unique⟩ := ih (inv_mem hν)
    refine ⟨Fin.snoc y γ⁻¹, ⟨fun l ↦ ?_, ?_⟩, fun x ⟨hx_mem, hx_prod⟩ ↦ ?_⟩
    · cases l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact mem_floorUnipotent.2 ⟨inv_mem hγ, hγN⟩
      | cast l =>
        rw [Fin.snoc_castSucc]
        exact hy_mem l
    · rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h_eq, hy_prod]
    · rw [List.ofFn_succ', List.prod_concat] at hx_prod
      -- Both factorisations of `u` are through `𝒩_{<j}` and `H_j`, which intersect trivially.
      have h := ((Subgroup.mul_injective_of_disjoint
        (disjoint_floorFixingSubgroup_unipotentBelow j).symm).eq_iff
          (a := (⟨_, prod_ofFn_mem_unipotentBelow fun l : Fin j ↦ hx_mem l.castSucc⟩,
            ⟨_, (mem_floorUnipotent.1 (hx_mem (Fin.last j))).1⟩))
          (b := (⟨_, inv_mem hν⟩, ⟨_, inv_mem hγ⟩))).1 (hx_prod.symm.trans h_eq)
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      -- `Fin.init x l` is `x l.castSucc` by definition.
      have h_init : Fin.init x = y := hy_unique _ ⟨fun l ↦ hx_mem l.castSucc, h.1.symm⟩
      rw [← h_init, ← h.2, Fin.snoc_init_self]

include hT in
/-- **`U = 𝒩_0 ⋯ 𝒩_{ϱ-1}` with unique factors.** -/
theorem existsUnique_prod_ofFn_of_mem_besselU {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) :
    ∃! x : Fin ϱ → unitaryGroupOf (splitGram ϱ T),
      (∀ l : Fin ϱ, x l ∈ floorUnipotent ϱ T l) ∧ u = (List.ofFn x).prod :=
  existsUnique_prod_ofFn_of_mem_unipotentBelow hT ((unipotentBelow_eq_besselU le_rfl).ge hu)

include hT in
/-- **`S = U H`.** Let `T` be hermitian. The Bessel subgroup `S` consists of the products `u h`
with `u ∈ U` and `h ∈ H`. -/
theorem mem_besselS_iff_exists_mul {s : unitaryGroupOf (splitGram ϱ T)} :
    s ∈ besselS ϱ T ↔ ∃ u ∈ besselU ϱ T, ∃ h ∈ besselH ϱ T, s = u * h := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · -- `s = h ν = (h ν h⁻¹) h`, and `H ⊆ S` normalises `U`.
    obtain ⟨h, hh, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hs
    have hνU : ν ∈ besselU ϱ T := unipotentBelow_le_besselU _ hν
    exact ⟨h * ν * h⁻¹, conj_mem_besselU_of_mem_besselS (besselH_le_besselS hh) hνU, h, hh,
      (inv_mul_cancel_right (h * ν) h).symm⟩
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact mul_mem (besselU_le_partialUnitriangularSubgroup _ hu) (besselH_le_besselS hh)

end Factorisation

end TauCeti
